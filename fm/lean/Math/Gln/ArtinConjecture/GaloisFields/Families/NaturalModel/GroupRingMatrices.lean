import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.FreeResolution
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.TruncatedResolution.BarCochains
set_option autoImplicit false
open CategoryTheory Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.NaturalModelCochainIso
open IntegralDuality IntegralDuality.IntegralCochainIdentification IntegralDuality.GroupRingExtSplitting ArtinGaloisProofs.HomComplexMatrixModel

section alg
variable {Γ A : Type} [Group Γ] [CommRing A] {d : ℕ} (ρA : Γ →* Matrix (Fin d) (Fin d) A)

def ell : MonoidAlgebra ℤ Γ →ₐ[ℤ] Matrix (Fin d) (Fin d) A :=
  MonoidAlgebra.lift ℤ (Matrix (Fin d) (Fin d) A) Γ ρA

def blk {a b : ℕ} (D : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)) : Matrix (Fin a × Fin d) (Fin b × Fin d) A :=
  Matrix.of fun p q => ell ρA (D p.1 q.1) p.2 q.2

theorem blk_mul {a b c : ℕ} (D : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ))
    (E : Matrix (Fin b) (Fin c) (MonoidAlgebra ℤ Γ)) : blk ρA (D * E) = blk ρA D * blk ρA E := by
  ext p q
  simp only [blk, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply, Fintype.sum_prod_type]

theorem blk_zero {a b : ℕ} : blk ρA (0 : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)) = 0 := by
  ext p q
  simp [blk]

theorem actM_matRep {R : Type} [CommRing R] (φ : A →+* R) (r : MonoidAlgebra ℤ Γ) (v : Fin d → R) :
    groupRingAction₂ (ArtinGalois.Fam.matRep ρA φ) r v = (ell ρA r).map φ *ᵥ v := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp [groupRingAction_zero_left]
  | add a b ha hb => rw [groupRingAction_add_left, ha, hb, map_add, Matrix.map_add _ (map_add φ), Matrix.add_mulVec]
  | single g c =>
    have hc : (c • ρA g).map φ = c • (ρA g).map φ := by
      ext i j; rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, map_zsmul]
    rw [groupRingAction_single, ell, MonoidAlgebra.lift_single, hc, Matrix.smul_mulVec]
    simp [ArtinGalois.Fam.matRep]

theorem hom_single_eq_actM {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R Γ M) {b : ℕ}
    (φ : Rep.free ℤ Γ (Fin b) ⟶ intRep₂ ρ) (l : Fin b) (r : MonoidAlgebra ℤ Γ) :
    φ.hom (Finsupp.single l r) = groupRingAction₂ ρ r (φ.hom (Finsupp.single l (MonoidAlgebra.single 1 1))) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => rw [groupRingAction_zero_left, Finsupp.single_zero, map_zero]
  | add a b ha hb => rw [Finsupp.single_add, map_add, ha, hb, groupRingAction_add_left]
  | single g c =>
    rw [groupRingAction_single]
    have e : (Finsupp.single l (MonoidAlgebra.single g c) : Fin b →₀ MonoidAlgebra ℤ Γ) =
        c • (Rep.free ℤ Γ (Fin b)).ρ g (Finsupp.single l (MonoidAlgebra.single 1 1)) := by
      simp [Finsupp.smul_single]
    rw [e, map_zsmul, Rep.hom_comm_apply]; rfl

theorem eqvF_mF_comp {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R Γ M) {a b : ℕ}
    (D : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)) (h : Rep.free ℤ Γ (Fin b) ⟶ intRep₂ ρ) :
    freeHomLinearEquiv ρ (Fin a) (mF D ≫ h) = fun i => ∑ l, groupRingAction₂ ρ (D i l) (freeHomLinearEquiv ρ (Fin b) h l) := by
  funext i
  change h.hom ((mF D).hom (Finsupp.single i (MonoidAlgebra.single 1 1))) =
    ∑ l, groupRingAction₂ ρ (D i l) (h.hom (Finsupp.single l (MonoidAlgebra.single 1 1)))
  rw [mF, IntegralDuality.TensorResolutionHomotopyEquiv.freeLift_one, map_sum]
  exact Finset.sum_congr rfl fun l _ => hom_single_eq_actM ρ h l _

theorem uncurry_eqvF_mF_comp_eq_blk_mulVec {R : Type} [CommRing R] (φ : A →+* R) {a b : ℕ} (D : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ))
    (h : Rep.free ℤ Γ (Fin b) ⟶ intRep₂ (ArtinGalois.Fam.matRep ρA φ)) :
    Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin a) (mF D ≫ h)) =
      (blk ρA D).map φ *ᵥ Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin b) h) := by
  rw [eqvF_mF_comp]
  funext p
  simp only [Function.uncurry, actM_matRep, Matrix.mulVec, dotProduct, blk, Matrix.map_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_apply]

end alg

section loc
variable {A : Type} [CommRing A]

theorem idem_split {ι : Type} [Fintype ι] [DecidableEq ι] [IsLocalRing A] (e : Matrix ι ι A) (he : e * e = e) :
    ∃ (r : ℕ) (U : Matrix ι (Fin r) A) (V : Matrix (Fin r) ι A), V * U = 1 ∧ U * V = e := by
  let P := LinearMap.range e.mulVecLin
  let s : (ι → A) →ₗ[A] P := e.mulVecLin.rangeRestrict
  have hs : s ∘ₗ P.subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, w, rfl⟩
    apply Subtype.ext
    show e *ᵥ (e *ᵥ w) = e *ᵥ w
    rw [Matrix.mulVec_mulVec, he]
  have : Module.Projective A P := Module.Projective.of_split P.subtype s hs
  have : Module.Finite A P := Module.Finite.of_surjective s (LinearMap.surjective_rangeRestrict _)
  have : Module.Free A P := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis A P
  refine ⟨Module.finrank A P, LinearMap.toMatrix' (P.subtype ∘ₗ b.equivFun.symm.toLinearMap),
    LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ s), ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : (b.equivFun.toLinearMap ∘ₗ s) ∘ₗ (P.subtype ∘ₗ b.equivFun.symm.toLinearMap) = LinearMap.id := by
      apply LinearMap.ext
      intro x
      have h1 : s (P.subtype (b.equivFun.symm x)) = b.equivFun.symm x := LinearMap.congr_fun hs _
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1, LinearEquiv.apply_symm_apply,
        LinearMap.id_apply]
    rw [this, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp]
    have : (P.subtype ∘ₗ b.equivFun.symm.toLinearMap) ∘ₗ (b.equivFun.toLinearMap ∘ₗ s) = Matrix.toLin' e := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        Matrix.toLin'_apply]
      rfl
    rw [this, LinearMap.toMatrix'_toLin']

theorem rank_zero_of {ι : Type} [Fintype ι] [Nontrivial A] {r : ℕ} (U : Matrix ι (Fin r) A)
    (V : Matrix (Fin r) ι A) (h1 : V * U = 1) (h2 : U * V = 0) : r = 0 := by
  by_contra hr
  have hU : U = 0 := by
    calc U = U * (V * U) := by rw [h1, Matrix.mul_one]
      _ = (U * V) * U := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [h2, Matrix.zero_mul]
  have := congrFun (congrFun h1 ⟨0, Nat.pos_of_ne_zero hr⟩) ⟨0, Nat.pos_of_ne_zero hr⟩
  simp [hU] at this

end loc
end ArtinGaloisProofs.NaturalModelCochainIso
