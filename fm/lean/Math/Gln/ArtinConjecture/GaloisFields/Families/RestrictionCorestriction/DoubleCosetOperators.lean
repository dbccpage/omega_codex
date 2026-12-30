import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.CommutationCriterion
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalElements
import Gln.ArtinConjecture.GaloisFields.Families.LocalModels.Specification
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorCochainOperators
open ArtinGalois.Fam ArtinGaloisProofs.OperatorSupportExpansion
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

lemma isReps_levelSubgroup_zero (hcc : 1 ≤ cc) {t : FiniteAdelicGL₁₁ D} (htS : IsSupportedOnPlaces (fun w => ¬ IsAuxiliaryLevelPlace D n w) t) {Rs : Finset (FiniteAdelicGL₁₁ D)}
    (hR : IsReps D (LevelSubgroup D n cc) t Rs) (hT : ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc)
    (hS : ∀ x ∈ Rs, IsSupportedOnPlaces (fun w => ¬ IsAuxiliaryLevelPlace D n w) x) : IsReps D (LevelSubgroup D 0 cc) t Rs := by
  have hd : Disj (IsAuxiliaryLevelPlace D n) (fun w => ¬ IsAuxiliaryLevelPlace D n w) := fun w h h' => h' h
  refine ⟨fun x hx => ?_, fun y ⟨u, hu, u', hu', hy⟩ => ?_⟩
  · obtain ⟨a, ha, b, hb, e⟩ := hR.1 x hx
    exact ⟨a, levelSubgroup_le₂ ha, b, levelSubgroup_le₂ hb, e⟩
  · set a := ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (IsAuxiliaryLevelPlace D n) u
    have ha : a ∈ LevelSubgroup D 0 cc := levelSubgroup_mask hcc _ u hu
    have hvS : IsSupportedOnPlaces (fun w => ¬ IsAuxiliaryLevelPlace D n w) (a⁻¹ * u) := isSupportedOnPlaces_compl_restrict_inv_mul (IsAuxiliaryLevelPlace D n) u
    have hv0 : a⁻¹ * u ∈ LevelSubgroup D 0 cc := (LevelSubgroup D 0 cc).mul_mem ((LevelSubgroup D 0 cc).inv_mem ha) hu
    have hvn : a⁻¹ * u ∈ LevelSubgroup D n cc := by rw [← adelicRestrictToPlaces_eq_self hvS]; exact mask_out hcc hv0
    have haS : IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) a := isSupportedOnPlaces_adelicRestrictToPlaces _ u
    have c1 : a * (a⁻¹ * u * t) = (a⁻¹ * u * t) * a :=
      mul_comm_of_isSupportedOnPlaces_disjoint hd haS (isSupportedOnPlaces_mul hvS htS)
    have ey : y = (a⁻¹ * u * t) * (a * u') := by
      rw [hy, ← mul_assoc, ← c1]; group
    obtain ⟨x, ⟨hx, hxv⟩, -⟩ := hR.2 (a⁻¹ * u * t) ⟨_, hvn, 1, (LevelSubgroup D n cc).one_mem, by rw [mul_one]⟩
    refine ⟨x, ⟨hx, ?_⟩, fun z ⟨hz, hzy⟩ => ?_⟩
    · rw [ey, ← mul_assoc]
      exact (LevelSubgroup D 0 cc).mul_mem (levelSubgroup_le₂ hxv) ((LevelSubgroup D 0 cc).mul_mem ha hu')
    · have hxy : x⁻¹ * y ∈ LevelSubgroup D 0 cc := by
        rw [ey, ← mul_assoc]
        exact (LevelSubgroup D 0 cc).mul_mem (levelSubgroup_le₂ hxv) ((LevelSubgroup D 0 cc).mul_mem ha hu')
      have hz0 : z⁻¹ * x ∈ LevelSubgroup D 0 cc := by
        have : z⁻¹ * x = (z⁻¹ * y) * (x⁻¹ * y)⁻¹ := by group
        rw [this]; exact (LevelSubgroup D 0 cc).mul_mem hzy ((LevelSubgroup D 0 cc).inv_mem hxy)
      have hzS : IsSupportedOnPlaces (fun w => ¬ IsAuxiliaryLevelPlace D n w) (z⁻¹ * x) := isSupportedOnPlaces_mul (isSupportedOnPlaces_inv (hS z hz)) (hS x hx)
      have hzn : z⁻¹ * x ∈ LevelSubgroup D n cc := by rw [← adelicRestrictToPlaces_eq_self hzS]; exact mask_out hcc hz0
      have hxd : ∃ u ∈ LevelSubgroup D n cc, ∃ u' ∈ LevelSubgroup D n cc, x = u * t * u' :=
        ⟨x * t⁻¹, hT x hx, 1, (LevelSubgroup D n cc).one_mem, by group⟩
      exact (hR.2 x hxd).unique ⟨hz, hzn⟩ ⟨hx, by rw [inv_mul_cancel]; exact (LevelSubgroup D n cc).one_mem⟩

lemma unif_ne' {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K} (h : IsUnif (D := D) π) : π ≠ 0 := by
  rintro rfl
  simp [IsUnif] at h
  exact WithZero.exp_ne_zero h.symm

lemma ex_t (w : RamanujanSelberg.Pl D.K) (e : Fin D.N → w.adicCompletion D.K) (he : ∀ j, e j ≠ 0) :
    ∃ t : FiniteAdelicGL₁₁ D, IsLocAt D w (Matrix.diagonal e) t := by
  let a : GL (Fin D.N) (w.adicCompletion D.K) :=
    ⟨Matrix.diagonal e, Matrix.diagonal e⁻¹, by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext j; simp [he j],
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext j; simp [he j]⟩
  exact ArtinGalois.Fam.locEx_holds B D w a

lemma supported_of_isLocAt {w : RamanujanSelberg.Pl D.K} {a : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)} {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w a t) : IsSupportedOnPlaces (· = w) t := fun w' h => ht.2 w' h

lemma supported_compl_of_supported_single {w : RamanujanSelberg.Pl D.K} (hw : ¬ IsAuxiliaryLevelPlace D n w) {x : FiniteAdelicGL₁₁ D} (hx : IsSupportedOnPlaces (· = w) x) :
    IsSupportedOnPlaces (fun w' => ¬ IsAuxiliaryLevelPlace D n w') x := fun w' h => hx w' fun e => h (e ▸ hw)

section dc
variable (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
  (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
    (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1))
  (Y : Finset (FiniteAdelicGL₁₁ D)) (hY : IsLeftCosetRepresentatives (LevelSubgroup D 0 cc) (LevelSubgroup D n cc) Y)

include H0 in
lemma resCorHomotopyCommute_doubleCoset (hcc : 1 ≤ cc) (hY2 : ∀ y ∈ Y, IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) y) {w : RamanujanSelberg.Pl D.K} (hw : ¬ IsAuxiliaryLevelPlace D n w) {t : FiniteAdelicGL₁₁ D}
    (ht : IsSupportedOnPlaces (· = w) t)
    (An : LatticeCoefficientModule D c W0 n (bI D c n 𝔞) →ₗ[LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞] LatticeCoefficientModule D c W0 n (bI D c n 𝔞))
    (A0 : LatticeCoefficientModule D c W0 0 𝔞 →ₗ[LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞] LatticeCoefficientModule D c W0 0 𝔞)
    (hA : ∀ m, eM D c W0 n 𝔞 (An m) = A0 (eM D c W0 n 𝔞 m))
    (ψn : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc))
    (ψ0 : FuR D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) ⟶ FuR D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc))
    (hn : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) t An ψn)
    (h0 : IsDoubleCosetOperatorOnReps D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) t A0 ψ0) :
    ResCorHomotopyCommute (chU (restrictionSemilinear H0 Hn)) (chD (corestrictionSemilinear H0 Hn Y hY)) ((rsF D c n 𝔞).map (cochainMapOfHom D ψ0)) (cochainMapOfHom D ψn) := by
  obtain ⟨Rs, hR, hT, hS⟩ := loc_reps (n := n) hcc (· = w) ht
  have hS' : ∀ x ∈ Rs, IsSupportedOnPlaces (fun w' => ¬ IsAuxiliaryLevelPlace D n w') x := fun x hx => supported_compl_of_supported_single hw (hS x hx)
  have hR0 := isReps_levelSubgroup_zero hcc (supported_compl_of_supported_single hw ht) hR hT hS'
  have hT0 : ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D 0 cc := fun x hx => levelSubgroup_le₂ (hT x hx)
  have hc : ∀ x ∈ Rs, ∀ m, eM D c W0 n 𝔞 ((if h : x * t⁻¹ ∈ LevelSubgroup D n cc then
      coefficientModuleRep D c W0 n (bI D c n 𝔞) cc ⟨_, h⟩ ∘ₗ An else 0) m) =
      (if h : x * t⁻¹ ∈ LevelSubgroup D 0 cc then coefficientModuleRep D c W0 0 𝔞 cc ⟨_, h⟩ ∘ₗ A0 else 0) (eM D c W0 n 𝔞 m) := by
    intro x hx m
    rw [dif_pos (hT x hx), dif_pos (hT0 x hx), LinearMap.comp_apply, LinearMap.comp_apply, act_c H0 Hn, hA]
  have hcm : ∀ x ∈ Rs, ∀ y ∈ Y, x * y = y * x := fun x hx y hy =>
    mul_comm_of_isSupportedOnPlaces_disjoint (C := (· = w)) (C' := IsAuxiliaryLevelPlace D n) (fun w' (h : w' = w) h' => hw (h ▸ h')) (hS x hx) (hY2 y hy)
  exact rc_of H0 Hn Y hY ψn ψ0 (rel_res H0 Hn ψn ψ0 Rs _ _ hc (hn Rs hR hT) (h0 Rs hR0 hT0))
    (rel_cor H0 Hn Y hY hY2 ψn ψ0 Rs _ _ hc hcm (hn Rs hR hT) (h0 Rs hR0 hT0))

end dc

end ArtinGaloisProofs.ResCorCochainOperators
