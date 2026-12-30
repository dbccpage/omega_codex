import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineDuality.InverseTranspose

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.CrystallineDefinitionComparison
variable {p : ℕ} [Fact p.Prime]

theorem crys_std (S : NewtonLiftingData p) {ρc : Rep p S.B.R} (hstd : Std S.δ S.F₀ S.F S.V S.ρl (RingHom.id _) ρc)
    (hcr : ∀ P ∈ S.V, IsCrystallineArtinianQuotients S.E S.B.R (kF S.δ S.F₀) P (S.ρl P))
    {A : Type} [CommRing A] [Algebra S.E A] [FiniteDimensional S.E A] (f : S.B.R →+* A)
    (hf : ∀ o : OE S.E, f (algebraMap _ S.B.R o) = algebraMap S.E A ⟨o, o.2.1⟩)
    [FiniteDimensional ℚ S.F] {P₀ : Ideal Zb} (hP₀ : P₀ ∈ S.V) {τ : G} (hτ : τ ∈ Gal (kF S.δ S.F₀)) :
    CrysAAt S.E A S.F (τ • P₀) (push f ρc) := by
  have h0 := hcr P₀ hP₀ A f hf
  obtain ⟨X, hX⟩ := hstd P₀ hP₀ τ hτ
  have hτ' := ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.mp hτ
  have hfix := ArtinGaloisProofs.LiftingIterationStep.fixes_generator_of_mem_loc_smul S hP₀ hτ'.1
  have h1 : CrysAAt S.E A S.F (τ • P₀) (fun h => push f (S.ρl P₀) (τ⁻¹ * h * τ)) := by
    refine crysAAt_move τ (fun g hg => ?_) (fun g _ => rfl) h0
    have hgk : g ∈ Gal (kF S.δ S.F₀) := ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.mpr ⟨gal_anti S.le hg.2, hfix g hg⟩
    exact Subgroup.mem_inf.mpr ⟨ArtinGaloisProofs.LiftingIterationStep.mem_dec_smul.mp hg.1, (Gal _).mul_mem ((Gal _).mul_mem ((Gal _).inv_mem hτ) hgk) hτ⟩
  refine crysAAt_conj (Matrix.GeneralLinearGroup.map f X) (fun g hg => ?_) h1
  have hg' : g ∈ loc (kF S.δ S.F) (τ • P₀) := ⟨hg.1, ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.mpr ⟨hg.2, hfix g hg⟩⟩
  simp only [push]
  rw [hX g hg', map_mul, map_mul, map_inv]
  rfl

theorem crys_bar {δ : Qb} {F : Fld} [FiniteDimensional ℚ F] {E : Cf p} {B : Type} [CommRing B] {ρc : Rep p B}
    (hom : ∀ a ∈ Gal F, ∀ b ∈ Gal F, ρc (a * b) = ρc a * th (chi δ a) (ρc b))
    {A : Type} [CommRing A] [Algebra E A] [FiniteDimensional E A] (f : B →+* A)
    {P' : Ideal Zb} (h : CrysAAt E A F P' (push f ρc)) (hfix : ∀ x ∈ loc F P', x δ = δ)
    {c : G} (hc : c ∈ Gal F) (hcδ : c δ ≠ δ) : CrysAAt E A F (c • P') (push f ρc) := by
  have h1 : CrysAAt E A F (c • P') (fun h => inverseTranspose₆ (push f ρc (c⁻¹ * h * c))) := by
    refine crysAAt_move c (fun g hg => ?_) (fun g _ => rfl) (crysAAt_dual h)
    exact Subgroup.mem_inf.mpr ⟨ArtinGaloisProofs.LiftingIterationStep.mem_dec_smul.mp hg.1, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hc) hg.2) hc⟩
  have h1' : ρc 1 = 1 := by
    have e := hom 1 (one_mem _) 1 (one_mem _)
    have : chi δ (1 : G) = 1 := by simp [chi]
    rw [mul_one, this] at e
    exact (mul_eq_left.1 (e.trans (by rfl)).symm)
  have hcc : inverseTranspose₆ (ρc c⁻¹) = (ρc c)⁻¹ := by
    have e := hom c hc c⁻¹ (inv_mem hc)
    rw [mul_inv_cancel, h1'] at e
    have : chi δ c = -1 := if_neg hcδ
    rw [this] at e
    have e2 : th (-1) (ρc c⁻¹) = inverseTranspose₆ (ρc c⁻¹) := if_neg (by decide)
    rw [e2] at e
    exact (eq_inv_of_mul_eq_one_right e.symm)
  refine crysAAt_conj (Matrix.GeneralLinearGroup.map f (ρc c)) (fun g hg => ?_) h1
  have hy : c⁻¹ * g * c ∈ loc F P' :=
    Subgroup.mem_inf.mpr ⟨ArtinGaloisProofs.LiftingIterationStep.mem_dec_smul.mp hg.1, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hc) hg.2) hc⟩
  have hchi : chi δ (c⁻¹ * g * c) = 1 := if_pos (hfix _ hy)
  have hyc : c⁻¹ * g * c * c⁻¹ ∈ Gal F := (Gal F).mul_mem hy.2 ((Gal F).inv_mem hc)
  have key : ρc g = ρc c * inverseTranspose₆ (ρc (c⁻¹ * g * c)) * (ρc c)⁻¹ := by
    have eg : g = c * (c⁻¹ * g * c * c⁻¹) := by group
    rw [eg, hom c hc _ hyc, hom _ hy.2 _ (inv_mem hc), hchi]
    have : chi δ c = -1 := if_neg hcδ
    rw [this]
    have e2 : ∀ Z : GL (Fin p) B, th (-1) Z = inverseTranspose₆ Z := fun Z => if_neg (by decide)
    have e3 : ∀ Z : GL (Fin p) B, th 1 Z = Z := fun Z => if_pos rfl
    rw [e2, e3, invTranspose_mul₈, hcc, ← mul_assoc]
    congr 3
    group
  simp only [push]
  rw [key, map_mul, map_mul, map_inv, map_invTranspose₂]

end ArtinGaloisProofs.CrystallineDefinitionComparison
