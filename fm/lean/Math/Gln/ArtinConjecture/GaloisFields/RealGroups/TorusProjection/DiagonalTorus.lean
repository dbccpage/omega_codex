import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.TorusCharacters
import Gln.ArtinConjecture.GaloisFields.RealGroups.TorusProjection.IsotypicProjection
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.IsotypicProjection
variable {N : ℕ}
def circleDiagonalMatrix : (Fin N → Circle) →* Matrix (Fin N) (Fin N) ℂ where
  toFun u := Matrix.diagonal fun a => (u a : ℂ)
  map_one' := by simp
  map_mul' u v := by simp [Matrix.diagonal_mul_diagonal]
def dT : (Fin N → Circle) →* GL (Fin N) ℂ := circleDiagonalMatrix.toHomUnits
theorem diagonalTorusElement_val (u : Fin N → Circle) : (dT u).val = Matrix.diagonal fun a => (u a : ℂ) := rfl
theorem continuous_dT : Continuous (dT (N := N)) := by
  have h : Continuous (circleDiagonalMatrix (N := N)) := Continuous.matrix_diagonal (by fun_prop)
  exact Units.continuous_iff.2 ⟨h, h.comp continuous_inv⟩
theorem conjTranspose_mul_self_of_mem_unitary {t : GL (Fin N) ℂ} (h : t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) : t.val.conjTranspose * t.val = 1 := by
  induction h using Subgroup.closure_induction with
  | mem k hk => exact hk
  | one => simp
  | mul a b _ _ ha hb =>
    rw [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.val.conjTranspose, ha,
      Matrix.one_mul, hb]
  | inv a _ ha =>
    have e : a⁻¹.val = a.val.conjTranspose := by
      rw [← mul_one a.val.conjTranspose, ← a.mul_inv, ← Matrix.mul_assoc, ha, Matrix.one_mul]
    rw [e, Matrix.conjTranspose_conjTranspose, ← e, a.mul_inv]
theorem diagonalTorusElement_mem_torus (u : Fin N → Circle) : ArtinGalois.HarmonicFormComparison.IsInDiagonalUnitaryTorus (dT u) := by
  refine ⟨Subgroup.subset_closure ?_, fun a b h => ?_⟩
  · show (dT u).val.conjTranspose * (dT u).val = 1
    rw [diagonalTorusElement_val, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    simpa [mul_comm, Circle.norm_coe] using Complex.mul_conj' (u a : ℂ)
  · rw [diagonalTorusElement_val, Matrix.diagonal_apply_ne _ h]
theorem exists_dT_eq_of_torD {t : GL (Fin N) ℂ} (h : ArtinGalois.HarmonicFormComparison.IsInDiagonalUnitaryTorus t) : ∃ u, dT u = t := by
  have e : ∀ a, t.val a a ∈ Submonoid.unitSphere ℂ := fun a => by
    have h1 : (t.val.conjTranspose * t.val) a a = 1 := by rw [conjTranspose_mul_self_of_mem_unitary h.1, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single a (fun b _ hb => by simp [h.2 b a hb]) (by simp),
      Matrix.conjTranspose_apply] at h1
    have h2 := congrArg norm h1
    rw [norm_mul, norm_star, norm_one] at h2
    show t.val a a ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (t.val a a)]
  refine ⟨fun a => ⟨t.val a a, e a⟩, Units.ext ?_⟩
  show Matrix.diagonal (fun a => t.val a a) = t.val
  ext a b
  rcases eq_or_ne a b with rfl | hab
  · rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hab, h.2 a b hab]
def chi (k : Fin N → ℤ) : (Fin N → Circle) →* ℂ where
  toFun u := ∏ a, (u a : ℂ) ^ (k a)
  map_one' := by simp
  map_mul' u v := by simp [mul_zpow, Finset.prod_mul_distrib]
theorem chi_eq (k : Fin N → ℤ) (u : Fin N → Circle) : ArtinGalois.HarmonicFormComparison.chT k (dT u) = chi k u := by
  simp [ArtinGalois.HarmonicFormComparison.chT, diagonalTorusElement_val, chi]
theorem chi_cont (k : Fin N → ℤ) : Continuous (chi k) :=
  show Continuous fun u : Fin N → Circle => ∏ a, (u a : ℂ) ^ (k a) from continuous_finsetProd _ fun a _ =>
    Continuous.zpow₀ (f := fun u : Fin N → Circle => (u a : ℂ)) (by fun_prop) _ fun u => Or.inl (Circle.coe_ne_zero (u a))
theorem exists_orb (K : Type) [Field K] [NumberField K] (N : ℕ) (w0 : AutomorphicRepresentationsGL.CP K) (k : Fin N → ℤ) :
    ∃ P : (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ),
    ∀ M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ), FiniteDimensional ℂ M →
      (∀ F ∈ M, ∀ g, Continuous fun u : Fin N → Circle => F (g * AutomorphicRepresentationsGL.jC w0 (dT u))) →
      (∀ t, ArtinGalois.HarmonicFormComparison.IsInDiagonalUnitaryTorus t → ∀ F ∈ M, SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F ∈ M) →
      (∀ F ∈ M, P F ∈ M) ∧
      (∀ F ∈ M, ∀ t, ArtinGalois.HarmonicFormComparison.IsInDiagonalUnitaryTorus t → P (SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F) = ArtinGalois.HarmonicFormComparison.chT k t • P F) ∧
      (∀ F ∈ M, (∀ t, ArtinGalois.HarmonicFormComparison.IsInDiagonalUnitaryTorus t → SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F = ArtinGalois.HarmonicFormComparison.chT k t • F) → P F = F) ∧
      ∀ F ∈ M, ∀ g : AutomorphicRepresentationsGL.GA K (Fin N), (∀ t, ArtinGalois.HarmonicFormComparison.IsInDiagonalUnitaryTorus t → g * AutomorphicRepresentationsGL.jC w0 t = AutomorphicRepresentationsGL.jC w0 t * g) → SymplecticTransfer.rt g F ∈ M →
        P (SymplecticTransfer.rt g F) = SymplecticTransfer.rt g (P F) := by
  obtain ⟨P, hP⟩ := exists_proj ((AutomorphicRepresentationsGL.jC w0).comp (dT (N := N))) (chi k) (chi_cont k)
  refine ⟨P, fun M hfd hc hM => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hP M hfd hc (fun u F hF => hM _ (diagonalTorusElement_mem_torus u) F hF)
  refine ⟨h1, fun F hF t ht => ?_, fun F hF he => ?_, fun F hF g hg hgM => ?_⟩
  · obtain ⟨u, rfl⟩ := exists_dT_eq_of_torD ht
    rw [chi_eq]
    exact h2 F hF u
  · refine h3 F hF fun u => ?_
    rw [← chi_eq]
    exact he _ (diagonalTorusElement_mem_torus u)
  · exact h4 F hF g (fun u => hg _ (diagonalTorusElement_mem_torus u)) hgM
open scoped Classical in
theorem continuous_complexPlaceInclusion₄ (K : Type) [Field K] [NumberField K] (N : ℕ) (w0 : AutomorphicRepresentationsGL.CP K) :
    Continuous (AutomorphicRepresentationsGL.jC (K := K) (ι := Fin N) w0) := by
  refine ((continuous_const.prodMk ?_).prodMk continuous_const)
  exact (continuous_const (y := (1 : AutomorphicRepresentationsGL.CP K → GL (Fin N) ℂ))).update w0 continuous_id
theorem exists_cont (K : Type) [Field K] [NumberField K] (N : ℕ) (w0 : AutomorphicRepresentationsGL.CP K) (k : Fin N → ℤ) :
    ∃ P : (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ),
    ∀ M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ), FiniteDimensional ℂ M → (∀ F ∈ M, Continuous F) →
      (∀ t, ArtinGalois.HarmonicFormComparison.IsInDiagonalUnitaryTorus t → ∀ F ∈ M, SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F ∈ M) →
      (∀ F ∈ M, P F ∈ M) ∧
      (∀ F ∈ M, ∀ t, ArtinGalois.HarmonicFormComparison.IsInDiagonalUnitaryTorus t → P (SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F) = ArtinGalois.HarmonicFormComparison.chT k t • P F) ∧
      (∀ F ∈ M, (∀ t, ArtinGalois.HarmonicFormComparison.IsInDiagonalUnitaryTorus t → SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F = ArtinGalois.HarmonicFormComparison.chT k t • F) → P F = F) ∧
      ∀ F ∈ M, ∀ g : AutomorphicRepresentationsGL.GA K (Fin N), (∀ t, ArtinGalois.HarmonicFormComparison.IsInDiagonalUnitaryTorus t → g * AutomorphicRepresentationsGL.jC w0 t = AutomorphicRepresentationsGL.jC w0 t * g) → SymplecticTransfer.rt g F ∈ M →
        P (SymplecticTransfer.rt g F) = SymplecticTransfer.rt g (P F) := by
  obtain ⟨P, hP⟩ := exists_orb K N w0 k
  exact ⟨P, fun M hfd hc => hP M hfd fun F hF g =>
    (hc F hF).comp (continuous_const.mul ((continuous_complexPlaceInclusion₄ K N w0).comp continuous_dT))⟩
end ArtinGaloisProofs.IsotypicProjection
