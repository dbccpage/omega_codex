import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.PointwiseBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerFactorisationNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem diagonalGL_one_units {R : Type} [CommRing R] {n : ℕ} (M : MatApi R n) : (dg (1 : Fin n → Rˣ) : GL (Fin n) R) = 1 := by
  have h := M.dg.1 1 1
  rw [mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem inv_diagonalGL_eq_diagonalGL_inv {R : Type} [CommRing R] {n : ℕ} (M : MatApi R n) (t : Fin n → Rˣ) :
    (dg t : GL (Fin n) R)⁻¹ = dg t⁻¹ := by
  refine (inv_eq_of_mul_eq_one_right ?_)
  rw [← M.dg.1, mul_inv_cancel, diagonalGL_one_units M]

theorem uni_one {R : Type} [CommRing R] {n : ℕ} : Uni (1 : GL (Fin n) R) := fun a b _ => by
  rw [Units.val_one, Matrix.one_apply]

theorem uni_rat (Mk : MatApi k m) (MA : MatApi (Ad k) m) {γ : GL (Fin m) k} (hγ : IsUnipotentFromRow 0 γ) :
    IsUnipotentTrivialColumns₂ 0 (rat γ : G k m) :=
  ((MA.z0 _).2.1).1 (((MA.z0 _).1).2 (((Mk.map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.1 0 hγ))

theorem inv_rat {α : Type} (Mk : MatApi k m) (MA : MatApi (Ad k) m) (t : Fin m → (Ad k)ˣ) {H : G k m → α}
    (hH : IsInvariantUnipotentTrivialColumns 0 H) {γ : GL (Fin m) k} (hγ : IsUnipotentFromRow 0 γ) (g : G k m) : H (dg t * (rat γ * g)) = H (dg t * g) := by
  have e : dg t * (rat γ * g) = (dg t * rat γ * (dg t)⁻¹) * (dg t * g) := by group
  rw [e]
  apply hH
  have := MA.dg.2.2.2 0 t⁻¹ _ (uni_rat Mk MA hγ)
  rwa [← inv_diagonalGL_eq_diagonalGL_inv MA, inv_inv] at this

theorem unipotent_mul_compact_rational_mul_iff (Mk : MatApi k m) (MA : MatApi (Ad k) m) (Mv : ∀ v : Pl k, MatApi (v.adicCompletion k) m)
    (S : Finset (Pl k)) {γ : GL (Fin m) k} (hγ : IsUnipotentFromRow 0 γ) (g : G k m) :
    (∀ v ∉ S, NK v (rat γ * g)) ↔ (∀ v ∉ S, NK v g) := by
  have hq : IsUnipotentFromRow 0 (rat γ : G k m) := ((MA.z0 _).1).1 ((MA.z0 _).2.1.2 (uni_rat Mk MA hγ))
  have hu : ∀ v : Pl k, IsUnipotentFromRow 0 (gv v (rat γ : G k m)) := fun v => ((MA.map _ (pv v)).2.2.2 (rat γ)).2.2.1 0 hq
  constructor
  · intro h v hv
    obtain ⟨y, hy, hk⟩ := h v hv
    refine ⟨y * gv v (rat γ), ((Mv v).z0 _).1.2 (((Mv v).qs 0).2.1 _ _ (((Mv v).z0 _).1.1 hy) (hu v)), ?_⟩
    rw [mul_assoc, ← map_mul]; exact hk
  · intro h v hv
    obtain ⟨y, hy, hk⟩ := h v hv
    refine ⟨y * (gv v (rat γ))⁻¹, ((Mv v).z0 _).1.2 (((Mv v).qs 0).2.1 _ _ (((Mv v).z0 _).1.1 hy)
      (((Mv v).qs 0).2.2 _ (hu v))), ?_⟩
    rw [map_mul, mul_assoc, inv_mul_cancel_left]; exact hk

end GeneralLinearForms.Proofs₂.EulerFactorisationNonvanishing
