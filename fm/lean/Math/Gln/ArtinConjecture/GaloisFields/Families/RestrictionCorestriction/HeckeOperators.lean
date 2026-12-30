import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.DoubleCosetOperators
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorCochainOperators
open ArtinGalois.Fam ArtinGaloisProofs.OperatorSupportExpansion
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

lemma scAct_c (r : Ql B.p) (g : PadicGeneralLinearProduct D) (m : LatticeCoefficientModule D c W0 n (bI D c n 𝔞)) :
    eM D c W0 n 𝔞 (scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) r g m) =
      scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) r g (eM D c W0 n 𝔞 m) := by
  unfold scAct
  split_ifs with h
  · exact coefficientComparison_baseChange _ _
  · simp

lemma zMa_c (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (m : LatticeCoefficientModule D c W0 n (bI D c n 𝔞)) :
    eM D c W0 n 𝔞 (normalizedActionOnCoefficients D c W0 n (bI D c n 𝔞) w π m) = normalizedActionOnCoefficients D c W0 0 𝔞 w π (eM D c W0 n 𝔞 m) := by
  unfold normalizedActionOnCoefficients
  split_ifs with h
  · exact scAct_c _ _ _
  · simp

lemma exists_finset_support_tameLevel_reps (hcc : 1 ≤ cc) (hh : RamifiedHeckeFunction D c W0) : ∃ Rs : Finset (FiniteAdelicGL₁₁ D), (∀ x ∈ Rs, hh.h x ≠ 0) ∧
    ∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D := by
  have h6 := ArtinGalois.Fam.levelSubgroupOpenCompact_holds D 0 cc hcc
  obtain ⟨Rs0, hRs0⟩ := hh.cpt
  have hrep := fun x0 : FiniteAdelicGL₁₁ D => ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D 0 cc) h6.2.1 h6.2.2 x0
  let Cs : Finset (FiniteAdelicGL₁₁ D) := (Rs0.biUnion fun x0 => (hrep x0).choose.image (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D))).filter
    fun x => hh.h x ≠ 0
  have hC : ∀ y, hh.h y ≠ 0 → ∃ x ∈ Cs, x⁻¹ * y ∈ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D := by
    intro y hy
    obtain ⟨x0, hx0, u, hu, u', hu', hyx⟩ := hRs0 y hy
    have hR := ((hrep x0).choose_spec).1
    have hyU : ∃ u ∈ LevelSubgroup D 0 cc, ∃ u' ∈ LevelSubgroup D 0 cc, y = u * x0 * u' :=
      ⟨u, ArtinGaloisProofs.LocalLevelHeckeOperator.mem_levelSubgroup_of_mem_tameLevelSet (D := D) hu, u', ArtinGaloisProofs.LocalLevelHeckeOperator.mem_levelSubgroup_of_mem_tameLevelSet (D := D) hu', hyx⟩
    obtain ⟨z, ⟨hz, hzy⟩, -⟩ := hR.2 y hyU
    have hySup : IsSupportedOnPlaces (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) y := hh.supp y hy
    have hs : (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) z)⁻¹ * y ∈ LocalLevelProductSet D := by
      rw [← adelicRestrictToPlaces_inv, ← adelicRestrictToPlaces_eq_self hySup, ← adelicRestrictToPlaces_mul]
      exact ArtinGaloisProofs.LocalLevelHeckeOperator.maskG_mem_tameLevelSet (D := D) hzy
    have hne : hh.h (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) z) ≠ 0 := by
      have e := hh.binv (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) z) 1 _ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).one_mem hs
      rw [one_mul, mul_inv_cancel_left] at e
      rw [← e]
      exact hy
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨x0, hx0, Finset.mem_image.2 ⟨z, hz, rfl⟩⟩, hne⟩, hs⟩
  have hCP : ∀ x ∈ Cs, hh.h x ≠ 0 := fun x hx => (Finset.mem_filter.1 hx).2
  exact canon (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D) (fun x => hh.h x ≠ 0) Cs hC hCP

section cl
variable (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
  (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
    (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1))
  (Y : Finset (FiniteAdelicGL₁₁ D)) (hY : IsLeftCosetRepresentatives (LevelSubgroup D 0 cc) (LevelSubgroup D n cc) Y) (hcc : 1 ≤ cc) (hY2 : ∀ y ∈ Y, IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) y)
include H0 hcc hY2

omit H0 hcc hY2 in
lemma not_isAuxiliaryLevelPlace_of_not_mem {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) : ¬ IsAuxiliaryLevelPlace D n w :=
  fun ⟨v, hv, hov⟩ => hw ⟨v, Or.inr hv, hov⟩

lemma cl_T (w : RamanujanSelberg.Pl D.K) (i : ℕ) ψn ψ0 (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (hi : 1 ≤ i) (hiN : i ≤ D.N)
    (hn : IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w i ψn)
    (h0 : IsTop D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) w i ψ0) :
    ResCorHomotopyCommute (chU (restrictionSemilinear H0 Hn)) (chD (corestrictionSemilinear H0 Hn Y hY)) ((rsF D c n 𝔞).map (cochainMapOfHom D ψ0)) (cochainMapOfHom D ψn) := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.SpecificationUniformizer.exists_isUnif (D := D) w
  obtain ⟨t, ht⟩ := ex_t w (fun j => if j.val < i then π else 1) fun j => by
    split_ifs
    · exact unif_ne' hπ
    · exact one_ne_zero
  exact resCorHomotopyCommute_doubleCoset H0 Hn Y hY hcc hY2 (not_isAuxiliaryLevelPlace_of_not_mem hw) (supported_of_isLocAt ht) LinearMap.id LinearMap.id (fun _ => rfl) ψn ψ0
    (hn π hπ t ht) (h0 π hπ t ht)

lemma resCorHomotopyCommute_inverse_hecke (w : RamanujanSelberg.Pl D.K) ψn ψ0 (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w)
    (hn : IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w ψn)
    (h0 : IsInverseCentralHeckeOperator D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) w ψ0) :
    ResCorHomotopyCommute (chU (restrictionSemilinear H0 Hn)) (chD (corestrictionSemilinear H0 Hn Y hY)) ((rsF D c n 𝔞).map (cochainMapOfHom D ψ0)) (cochainMapOfHom D ψn) := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.SpecificationUniformizer.exists_isUnif (D := D) w
  obtain ⟨t, ht⟩ := ex_t w (fun _ => π⁻¹) fun _ => inv_ne_zero (unif_ne' hπ)
  exact resCorHomotopyCommute_doubleCoset H0 Hn Y hY hcc hY2 (not_isAuxiliaryLevelPlace_of_not_mem hw) (supported_of_isLocAt ht) LinearMap.id LinearMap.id (fun _ => rfl) ψn ψ0
    (hn π hπ t ht) (h0 π hπ t ht)

lemma cl_U (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) ψn ψ0 (hw : D.LiesAbovePlaceSet₂ D.P w)
    (hn : IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w π (normalizedActionOnCoefficients D c W0 n (bI D c n 𝔞) w π) ψn)
    (h0 : IsUpOperator D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 0 𝔞 w π) ψ0) :
    ResCorHomotopyCommute (chU (restrictionSemilinear H0 Hn)) (chD (corestrictionSemilinear H0 Hn Y hY)) ((rsF D c n 𝔞).map (cochainMapOfHom D ψ0)) (cochainMapOfHom D ψn) := by
  obtain ⟨t, ht⟩ := ex_t w (fun j => if j = lastIndex₂ D then 1 else if Str D w then π else π⁻¹) fun j => by
    split_ifs
    · exact one_ne_zero
    · exact unif_ne' hn.1
    · exact inv_ne_zero (unif_ne' hn.1)
  exact resCorHomotopyCommute_doubleCoset H0 Hn Y hY hcc hY2 (fun h => p_not_rn hw h) (supported_of_isLocAt ht) _ _ (zMa_c w π) ψn ψ0
    (hn.2 t ht) (h0.2 t ht)

lemma cl_H (hh : RamifiedHeckeFunction D c W0) ψn ψ0 (hn : IsHeckeAlgebraOperator D c W0 n (bI D c n 𝔞) cc hh ψn) (h0 : IsHeckeAlgebraOperator D c W0 0 𝔞 cc hh ψ0) :
    ResCorHomotopyCommute (chU (restrictionSemilinear H0 Hn)) (chD (corestrictionSemilinear H0 Hn Y hY)) ((rsF D c n 𝔞).map (cochainMapOfHom D ψ0)) (cochainMapOfHom D ψn) := by
  obtain ⟨Rs, h1, h2⟩ := exists_finset_support_tameLevel_reps hcc hh
  have hc : ∀ x ∈ Rs, ∀ m, eM D c W0 n 𝔞 (scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) ((hh.h x : c.O) : Ql B.p) (pPart D x) m) =
      scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) ((hh.h x : c.O) : Ql B.p) (pPart D x) (eM D c W0 n 𝔞 m) :=
    fun x _ m => scAct_c _ _ _
  have hcm : ∀ x ∈ Rs, ∀ y ∈ Y, x * y = y * x := fun x hx y hy =>
    mul_comm_of_isSupportedOnPlaces_disjoint (C := ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) (C' := IsAuxiliaryLevelPlace D n) (fun w h h' => ArtinGaloisProofs.LocalLevelHeckeOperator.not_in_auxiliary_of_isPlaceOutsideP D h h')
      (hh.supp x (h1 x hx)) (hY2 y hy)
  exact rc_of H0 Hn Y hY ψn ψ0 (rel_res H0 Hn ψn ψ0 Rs _ _ hc (hn Rs h1 h2) (h0 Rs h1 h2))
    (rel_cor H0 Hn Y hY hY2 ψn ψ0 Rs _ _ hc hcm (hn Rs h1 h2) (h0 Rs h1 h2))

end cl
end ArtinGaloisProofs.ResCorCochainOperators
