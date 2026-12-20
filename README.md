# spectral-thm-lean

**Work in progress** toward a Lean 4 / Mathlib formalization of the spectral theorem for bounded and unbounded linear operators on complex Hilbert spaces.

This is an early-stage project: the spectral theorem itself is **not** formalized yet. What exists today is groundwork on the Hilbert adjoint of a densely defined operator.

## Current status

Everything lives in [`spectral/Main.lean`](spectral/Main.lean) (about 50 lines). For complex Hilbert spaces `H₁`, `H₂`, a submodule `D ⊆ H₁` and a linear map `T : D → H₂`, it defines:

| Definition | Meaning |
|---|---|
| `hilbertAdjointDomain D T` | The domain `D(T*)`: all `y ∈ H₂` such that `x ↦ ⟨y, Tx⟩` is bounded on `D`. |
| `adjointFunctional D hD T y hy` | For `y ∈ D(T*)`, the bounded functional `x ↦ ⟨y, Tx⟩`, extended from the dense subspace `D` to all of `H₁` (via `ContinuousLinearMap.extend`). |
| `hilbertAdjoint D hD T y hy` | The adjoint `T* y ∈ H₁`, obtained from that functional via the Riesz representation (`InnerProductSpace.toDual`). |
| `operatorU` | The linear map `U : H₁ × H₂ → H₂ × H₁`, `(x, y) ↦ (y, −x)`. |
| `adjointGraph D T` | A submodule of `H₂ × H₁` intended to describe the graph of `T*` as an orthogonal complement (Lemma 2.3). |

The unique extension of bounded densely defined operators (Lemma 1.2) is not redone here, because Mathlib already provides it as `ContinuousLinearMap.extend`.

[`spectral/Spectral/Basic.lean`](spectral/Spectral/Basic.lean) is still a placeholder stub.

## Not done yet

- A proof that `adjointGraph` equals the graph of `T*`, and that it is the orthogonal complement of `U(graph T)`.
- `T*` as a linear operator on the submodule `D(T*)`, with basic properties: well-definedness, closedness, `T ⊆ T**` for closable `T`.
- Closed, symmetric and self-adjoint unbounded operators.
- Spectrum and resolvent of unbounded operators.
- Projection-valued measures and the functional calculus.
- The spectral theorem for bounded self-adjoint (and normal) operators.
- The spectral theorem for unbounded self-adjoint operators.

## Layout

The Lean project is in the `spectral/` directory and uses Lean `v4.29.0` (see `spectral/lean-toolchain`) with Mathlib.
