import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerCoversStatement
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.OneSide
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.Main
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.Part01
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.PrincipalImageDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

set_option linter.style.haveILetI false

namespace PadicSections
namespace G

open B PadicSections.O

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem isOntoLayerConstants_self (H : Subgroup (fullTowerGaloisGroup k L A l)) : isOntoLayerConstants H (fullTowerLayerConstants (fixedLayer H)) := by
  intro x
  constructor
  · rintro ⟨c, rfl⟩; exact c.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

theorem fixedField_le_fixedField_stabilizer (H : Subgroup (fullTowerGaloisGroup k L A l)) (y : maximalProLExtension k L A l) :
    fixedLayer H ≤ fixedLayer (stabilizerIn₂ H y) :=
  IntermediateField.fixedField_antitone inf_le_left

theorem mem_fixedField_stabilizer (H : Subgroup (fullTowerGaloisGroup k L A l)) (y : maximalProLExtension k L A l) : y ∈ fixedLayer (stabilizerIn₂ H y) :=
  (IntermediateField.mem_fixedField_iff _ _).2 (fun _ hg => hg.2)

theorem isScalarTower_constants_layers {F E : IntermediateField L (maximalProLExtension k L A l)} (hle : F ≤ E) :
    @IsScalarTower (fullTowerLayerConstants F) F E _ (upperLayerAlgebra hle).toSMul (upperLayerConstantsAlgebra hle).toSMul :=
  @IsScalarTower.of_algebraMap_eq (fullTowerLayerConstants F) F E _ _ _ _ (upperLayerAlgebra hle) (upperLayerConstantsAlgebra hle)
    (fun _ => rfl)

theorem isScalarTower_base_layers {F E : IntermediateField L (maximalProLExtension k L A l)} (hle : F ≤ E) :
    @IsScalarTower L F E _ (upperLayerAlgebra hle).toSMul _ :=
  @IsScalarTower.of_algebraMap_eq L F E _ _ _ _ (upperLayerAlgebra hle) _ (fun _ => rfl)

theorem adjoin_root_eq_top₂ {F E : IntermediateField L (maximalProLExtension k L A l)} (hle : F ≤ E) (y : maximalProLExtension k L A l)
    (hy : y ∈ E) (hE : E = IntermediateField.adjoin L ((F : Set (maximalProLExtension k L A l)) ∪ {y})) :
    @IntermediateField.adjoin F _ E _ (upperLayerAlgebra hle) {(⟨y, hy⟩ : E)} = ⊤ := by
  letI := upperLayerAlgebra hle
  haveI := isScalarTower_base_layers hle
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have hle2 : IntermediateField.adjoin L ((F : Set (maximalProLExtension k L A l)) ∪ {y}) ≤
      ((IntermediateField.adjoin F {(⟨y, hy⟩ : E)}).restrictScalars L).map E.val := by
    rw [IntermediateField.adjoin_le_iff]
    rintro s (hs | hs)
    · refine (IntermediateField.mem_map _).2 ⟨algebraMap F E ⟨s, hs⟩, ?_, rfl⟩
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F {(⟨y, hy⟩ : E)}) (⟨s, hs⟩ : F)
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact (IntermediateField.mem_map _).2 ⟨⟨s, hy⟩, IntermediateField.mem_adjoin_simple_self F _, rfl⟩
  obtain ⟨t, ht, hxt⟩ := (IntermediateField.mem_map _).1 (hle2 (hE ▸ hx))
  have : t = ⟨x, hx⟩ := Subtype.ext hxt
  subst this
  exact ht

def layerKummerCover (H H₁ : Subgroup (fullTowerGaloisGroup k L A l)) (hle : fixedLayer H ≤ fixedLayer H₁) (n : ℕ) (h : fixedLayer H)
    (y : maximalProLExtension k L A l) (hy : y ∈ fixedLayer H₁) (hpow : y ^ n = (h : maximalProLExtension k L A l))
    (hE : fixedLayer H₁ = IntermediateField.adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {y}))
    (hff : @IsFunField (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H₁) _ _ (upperLayerConstantsAlgebra hle)) :
    KummerCover (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) n h where
  E := fixedLayer H₁
  aFE := upperLayerAlgebra hle
  akE := upperLayerConstantsAlgebra hle
  tow := isScalarTower_constants_layers hle
  y := ⟨y, hy⟩
  pow := Subtype.ext (by rw [IntermediateField.coe_pow]; exact hpow)
  gen := adjoin_root_eq_top₂ hle y hy hE
  ff := hff

end

theorem kummerCover_transfer_input {k F k' F' : Type} [Field k] [Field F]
    [Algebra k F] [Field k'] [Field F'] [Algebra k' F'] (p l : ℕ) (h : F) (A B : HDiv k F)
    (m j : ℕ) (hAB : IsPrimeDegreePair l A B m) (hh : IsDivOf k F h (A - B)) (C : KummerCover k F (l ^ j) h)
    (f' : F') (N' : HDiv k' F') (C' : KummerCover k' F' (l ^ j) f') (β : HPlace k F ≃ HPlace k' F')
    (hdiv : IsDivOf k' F' f' (Finsupp.domCongr β A - Finsupp.domCongr β B + ((l : ℤ) ^ j) • N'))
    (g : ℤ) (hR : HasRiemannRochGenus k C.E g) (hR' : HasRiemannRochGenus k' C'.E g) (n₁ : ℕ) (β₁ : HPlace k C.E ≃ HPlace k' C'.E)
    (mp₁ : WGa k C.E n₁ →+ Pic k' C'.E) (hn₁ : ∃ a : ℕ, n₁ = l ^ a) (hpn : p < n₁)
    (hF : SaCoreField p k C.E) (hF' : SaCoreField p k' C'.E) (hT : TIn p l n₁ β₁ mp₁)
    (hkF : IsFunField k F) (hn : ((l ^ j : ℕ) : k) ≠ 0) :
    ∃ (C : KummerCover k F (l ^ j) h) (f' : F') (N' : HDiv k' F') (C' : KummerCover k' F' (l ^ j) f') (g : ℤ),
      IsDivOf k' F' f' (Finsupp.domCongr β A - Finsupp.domCongr β B + ((l : ℤ) ^ j) • N') ∧
      HasRiemannRochGenus k C.E g ∧ HasRiemannRochGenus k' C'.E g ∧
      ∃ (n₁ : ℕ) (β₁ : HPlace k C.E ≃ HPlace k' C'.E) (mp₁ : WGa k C.E n₁ →+ Pic k' C'.E),
        (∃ a : ℕ, n₁ = l ^ a) ∧ p < n₁ ∧ SaCoreField p k C.E ∧ SaCoreField p k' C'.E ∧
        TIn p l n₁ β₁ mp₁ ∧
        ∃ (y : C.E) (Z B₀ : HDiv k C.E), IsDivOf k C.E y (Z - B₀) ∧ 0 ≤ Z ∧
          (∀ V, Z V = 0 ∨ B₀ V = 0) ∧ (∀ V, B₀ V = 0 ∨ B₀ V = 1) ∧ B₀ ≠ 0 ∧
          ∀ c c' : k, c ≠ c' → ∀ D : HDiv k C.E,
            IsDivOf k C.E ((y - algebraMap k C.E c) / (y - algebraMap k C.E c')) D →
            divisorEquivOfPlaceEquiv β₁ D ∈ Prin k' C'.E → ∃ z : C'.E, FunctionFieldElementDegree k' C'.E z = m := by
  haveI : IsAlgClosed k := hF.1
  haveI : IsAlgClosed k' := hF'.1
  obtain ⟨Z, B₀, hy, hZ0, hZB, hB₀, hB₀0, hdeg⟩ := PeCovY_holds k F hkF l j m h A B hAB hh hn C
  have hB₀p : 0 ≤ B₀ := by
    intro V
    rcases hB₀ V with e | e <;> simp [e]
  have hm : 1 ≤ m := hAB.2.2.2.2.2.1.one_lt.le
  exact ⟨C, f', N', C', g, hdiv, hR, hR', n₁, β₁, mp₁, hn₁, hpn, hF, hF', hT, C.y, Z, B₀, hy, hZ0,
    hZB, hB₀, hB₀0, fun c c' hcc D hD hP =>
      mobiusDivisorImageDegree_holds k C.E k' C'.E hF.2.2.2 hF'.2.2.2 β₁ C.y Z B₀ m hy hZ0 hZB hB₀p hdeg hm c c' hcc D hD hP⟩

set_option maxHeartbeats 1000000 in
theorem layer_transfer_both_ways (hLev : LayerFieldHypotheses) (hR : PoweredKummerRelationExists) (hG : GoodTriplesMatched) (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) (hp2 : p ≠ 2) (h : towerPairHypotheses p l k L A k' L' A' al)
    (hK : TowerKummerRelationProps al z z') (hb : matchesPlacesByInertia al be) (hA : TowerPlaceMatchingProps al z z' be)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (hHo : IsOpen (H : Set (fullTowerGaloisGroup k L A l)))
    (k₀ k₀' : Type) [Field k₀] [Field k₀'] [Algebra k₀ (fixedLayer H)]
    [Algebra k₀' (fixedLayer (partnerSubgroup₂ al H))] (hk : isOntoLayerConstants H k₀) (hk' : isOntoLayerConstants (partnerSubgroup₂ al H) k₀')
    (β : HPlace k₀ (fixedLayer H) ≃ HPlace k₀' (fixedLayer (partnerSubgroup₂ al H)))
    (hβ : ∀ (W : fullTowerPlace k L A l) (P : HPlace k₀ (fixedLayer H)), liesOverLayerPlaceOfConstants H W P →
      liesOverLayerPlaceOfConstants (partnerSubgroup₂ al H) (be W) (β P))
    (a : ℕ) (hpa : p < l ^ a) :
    ∃ (mp : WGa k₀ (fixedLayer H) (l ^ a) →+ Pic k₀' (fixedLayer (partnerSubgroup₂ al H)))
      (mp' : WGa k₀' (fixedLayer (partnerSubgroup₂ al H)) (l ^ a) →+ Pic k₀ (fixedLayer H)),
      TIn p l (l ^ a) β mp ∧ TIn p l (l ^ a) β.symm mp' := by
  obtain ⟨hp, hl, hlp, hs, hs', -, -⟩ := id h
  have hHo' := partnerSubgroup_isOpen_of_isOpen al H hHo
  obtain ⟨hc, -, -, hFF⟩ := hLev p l k L A hp hl hlp hs H hHo k₀ hk
  obtain ⟨hc', -, -, hFF'⟩ := hLev p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H) hHo' k₀' hk'
  haveI := hc
  haveI := hc'
  obtain ⟨u, hu, hSP⟩ := hR p l k L A k' L' A' al z z' be hp2 h hK hb hA H hHo k₀ k₀' hk hk' β hβ a
  have hn : 0 < l ^ a := pow_pos hl.pos a
  have hdeg := fun X => placeBijectionPreservesDegree_holds k₀ (fixedLayer H) k₀' (fixedLayer (partnerSubgroup₂ al H)) hFF hFF' β X
  have hGd := hG p l k L A k' L' A' al z z' be hp2 h hK hb hA H hHo k₀ k₀' hk hk' β hβ a u hpa hu hSP
  exact tin_both_ways_of_relation p l (l ^ a) k₀ (fixedLayer H) k₀' (fixedLayer (partnerSubgroup₂ al H)) hFF hFF' hn β
    (poweredKummerRelation al z z' H a u) hSP hdeg hGd

private theorem isDivOf_domCongr_sub_add_smul {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k']
    [Field F'] [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F') (l j : ℕ) (f' : F')
    (A B : HDiv k F) (D' N : HDiv k' F') (hD' : IsDivOf k' F' f' D')
    (hN : D' = divisorEquivOfPlaceEquiv β (A - B) + ((l ^ j : ℕ) : ℤ) • N) :
    IsDivOf _ _ f' (Finsupp.domCongr β A - Finsupp.domCongr β B + ((l : ℤ) ^ j) • N) := by
  have e : Finsupp.domCongr β A - Finsupp.domCongr β B + ((l : ℤ) ^ j) • N = D' := by
    rw [hN, map_sub]; push_cast; rfl
  rw [e]
  exact hD'

private theorem isDivOf_domCongr_symm_sub_add_smul {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k']
    [Field F'] [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F') (l j : ℕ) (f : F)
    (A B : HDiv k' F') (D : HDiv k F) (N : HDiv k' F') (hD : IsDivOf k F f D)
    (hN : A - B = divisorEquivOfPlaceEquiv β D + ((l ^ j : ℕ) : ℤ) • N) :
    IsDivOf _ _ f (Finsupp.domCongr β.symm A - Finsupp.domCongr β.symm B +
      ((l : ℤ) ^ j) • -(Finsupp.domCongr β.symm N)) := by
  have e : Finsupp.domCongr β.symm A - Finsupp.domCongr β.symm B +
      ((l : ℤ) ^ j) • -(Finsupp.domCongr β.symm N) = D := by
    ext V
    have hV := congrArg (fun X => X (β V)) hN
    simp only [divisorEquivOfPlaceEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.sub_apply,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, smul_eq_mul, Equiv.symm_symm,
      Equiv.symm_apply_apply] at hV ⊢
    push_cast at hV ⊢
    linarith
  rw [e]
  exact hD

set_option maxHeartbeats 1000000 in
theorem layer_cover_data_forward (hLev : LayerFieldHypotheses) (hCst : LayerConstantsSurjective) (hDv : TowerHasPrimePowerRoots) (hSt : KummerStepLayer)
    (hPt : LayerKummerStepPartner) (hBK : LayerPlaceBijectionOverConstants) (hGn : PartnerLayerGenusEq) (hR : PoweredKummerRelationExists) (hG : GoodTriplesMatched)
    (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) (hp2 : p ≠ 2) (h : towerPairHypotheses p l k L A k' L' A' al)
    (hK : TowerKummerRelationProps al z z') (hb : matchesPlacesByInertia al be) (hA : TowerPlaceMatchingProps al z z' be)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (hHo : IsOpen (H : Set (fullTowerGaloisGroup k L A l)))
    (β : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H))
    (hβ : ∀ (W : fullTowerPlace k L A l) (V : layerPlace H), liesOverLayerPlace H W V → liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (β V)) :
    PartnerCoverData p l β := by
  obtain ⟨hp, hl, hlp, hs, hs', -, -⟩ := id h
  have hHo' := partnerSubgroup_isOpen_of_isOpen al H hHo
  have hk := isOntoLayerConstants_self H
  have hk' := isOntoLayerConstants_self (partnerSubgroup₂ al H)
  obtain ⟨hkc, hkr, -, hFk⟩ := hLev p l k L A hp hl hlp hs H hHo _ hk
  obtain ⟨hkc', hkr', -, hFk'⟩ := hLev p l k' L' A' hp hl hlp hs' _ hHo' _ hk'
  haveI := hkc
  haveI := hkc'
  haveI := hkr
  haveI := hkr'
  haveI : CharP k p := hs.2.1
  haveI : CharP k' p := hs'.2.1
  have hl1 : (l : k) ≠ 0 := fun e =>
    hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 ((CharP.cast_eq_zero_iff k p l).1 e)).symm
  have hl1' : (l : k') ≠ 0 := fun e =>
    hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 ((CharP.cast_eq_zero_iff k' p l).1 e)).symm
  intro h₀ A₀ B₀ m j hAB hh hml
  obtain ⟨u, hu, hSP⟩ := hR p l k L A k' L' A' al z z' be hp2 h hK hb hA H hHo _ _ hk hk' β hβ j
  have h0 : h₀ ≠ 0 := ne_zero_of_isDivOf hFk hh
  obtain ⟨f', hf⟩ := hSP.tot h₀ h0
  have hne := (hSP.ne h₀ f' hf).2
  choose D' hD' using (PadicSections.V.CBaseT_base _ _ hFk').2.2.1 f' hne
  choose N hN using hSP.div h₀ f' (A₀ - B₀) D' hf hh hD'
  have hdiv := isDivOf_domCongr_sub_add_smul β l j f' A₀ B₀ D' N hD' hN
  choose y hy using hDv p l k L A hp hl hlp hs (h₀ : maximalProLExtension k L A l) j
  obtain ⟨hH₁, hE⟩ := hSt p l k L A hp hl hlp hs H hHo j y h₀ hy
  have hle := fixedField_le_fixedField_stabilizer H y
  choose y' hy' hEq using hPt p l k L A k' L' A' al z z' h hK.1 hK.2.1 H hHo j u hu h₀ f' hf y hy
  have hH₁' := partnerSubgroup_isOpen_of_isOpen al _ hH₁
  obtain ⟨-, hE'0⟩ := hSt p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H) hHo' j y' f' hy'
  have hle' : fixedLayer (partnerSubgroup₂ al H) ≤ fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H y)) :=
    hEq ▸ fixedField_le_fixedField_stabilizer (partnerSubgroup₂ al H) y'
  have hy'E : y' ∈ fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H y)) := hEq ▸ mem_fixedField_stabilizer (partnerSubgroup₂ al H) y'
  have hE' : fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H y)) =
      IntermediateField.adjoin L' ((fixedLayer (partnerSubgroup₂ al H) : Set (maximalProLExtension k' L' A' l)) ∪ {y'}) :=
    hEq.trans hE'0
  letI := upperLayerConstantsAlgebra hle
  letI := upperLayerConstantsAlgebra hle'
  have hc := hCst p l k L A hs H (stabilizerIn₂ H y) hle
  have hc' := hCst p l k' L' A' hs' (partnerSubgroup₂ al H) (partnerSubgroup₂ al (stabilizerIn₂ H y)) hle'
  obtain ⟨hkc1, hkr1, hkP1, hff⟩ := hLev p l k L A hp hl hlp hs (stabilizerIn₂ H y) hH₁ _ hc
  obtain ⟨hkc1', hkr1', hkP1', hff'⟩ := hLev p l k' L' A' hp hl hlp hs' _ hH₁' _ hc'
  choose β₁ hβ₁ using hBK p l k L A k' L' A' al z z' be h hb hA (stabilizerIn₂ H y) hH₁ _ _ hc hc'
  have hlp' : p < l ^ p := Nat.lt_pow_self hl.one_lt
  choose mp mp' hT hT' using layer_transfer_both_ways hLev hR hG p l k L A k' L' A' al z z' be hp2 h hK hb hA
    (stabilizerIn₂ H y) hH₁ _ _ hc hc' β₁ hβ₁ p hlp'
  choose g hg hg' using hGn p l k L A k' L' A' al z z' be h hA (stabilizerIn₂ H y) hH₁ _ _ hc hc'
  exact kummerCover_transfer_input p l h₀ A₀ B₀ m j hAB hh
    (layerKummerCover H (stabilizerIn₂ H y) hle (l ^ j) h₀ y (mem_fixedField_stabilizer H y) hy hE hff) f' N
    (layerKummerCover (partnerSubgroup₂ al H) (partnerSubgroup₂ al (stabilizerIn₂ H y)) hle' (l ^ j) f' y' hy'E hy' hE' hff') β hdiv
    g hg hg' (l ^ p) β₁ mp ⟨p, rfl⟩ hlp' ⟨hkc1, hkr1, hkP1, hff⟩
    ⟨hkc1', hkr1', hkP1', hff'⟩ hT hFk (natCast_pow_ne_zero_of_charP (ka := k) p l j hl1)

set_option maxHeartbeats 1000000 in
theorem layer_cover_data_backward (hLev : LayerFieldHypotheses) (hCst : LayerConstantsSurjective) (hDv : TowerHasPrimePowerRoots) (hSt : KummerStepLayer)
    (hPt : LayerKummerStepPartner) (hBK : LayerPlaceBijectionOverConstants) (hGn : PartnerLayerGenusEq) (hR : PoweredKummerRelationExists) (hG : GoodTriplesMatched)
    (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) (hp2 : p ≠ 2) (h : towerPairHypotheses p l k L A k' L' A' al)
    (hK : TowerKummerRelationProps al z z') (hb : matchesPlacesByInertia al be) (hA : TowerPlaceMatchingProps al z z' be)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (hHo : IsOpen (H : Set (fullTowerGaloisGroup k L A l)))
    (β : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H))
    (hβ : ∀ (W : fullTowerPlace k L A l) (V : layerPlace H), liesOverLayerPlace H W V → liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (β V)) :
    PartnerCoverData p l β.symm := by
  obtain ⟨hp, hl, hlp, hs, hs', -, -⟩ := id h
  have hHo' := partnerSubgroup_isOpen_of_isOpen al H hHo
  have hk := isOntoLayerConstants_self H
  have hk' := isOntoLayerConstants_self (partnerSubgroup₂ al H)
  obtain ⟨hkc, hkr, -, hFk⟩ := hLev p l k L A hp hl hlp hs H hHo _ hk
  obtain ⟨hkc', hkr', -, hFk'⟩ := hLev p l k' L' A' hp hl hlp hs' _ hHo' _ hk'
  haveI := hkc
  haveI := hkc'
  haveI := hkr
  haveI := hkr'
  haveI : CharP k p := hs.2.1
  haveI : CharP k' p := hs'.2.1
  have hl1 : (l : k) ≠ 0 := fun e =>
    hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 ((CharP.cast_eq_zero_iff k p l).1 e)).symm
  have hl1' : (l : k') ≠ 0 := fun e =>
    hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 ((CharP.cast_eq_zero_iff k' p l).1 e)).symm
  intro h' A₀ B₀ m j hAB hh hml
  obtain ⟨u, hu, hSP⟩ := hR p l k L A k' L' A' al z z' be hp2 h hK hb hA H hHo _ _ hk hk' β hβ j
  have h0 : h' ≠ 0 := ne_zero_of_isDivOf hFk' hh
  obtain ⟨f, hf⟩ := hSP.tot' h' h0
  have hne := (hSP.ne f h' hf).1
  choose D hD using (PadicSections.V.CBaseT_base _ _ hFk).2.2.1 f hne
  choose N hN using hSP.div f h' D (A₀ - B₀) hf hD hh
  have hdiv := isDivOf_domCongr_symm_sub_add_smul β l j f A₀ B₀ D N hD hN
  choose y hy using hDv p l k L A hp hl hlp hs (f : maximalProLExtension k L A l) j
  obtain ⟨hH₁, hE⟩ := hSt p l k L A hp hl hlp hs H hHo j y f hy
  have hle := fixedField_le_fixedField_stabilizer H y
  choose y' hy' hEq using hPt p l k L A k' L' A' al z z' h hK.1 hK.2.1 H hHo j u hu f h' hf y hy
  have hH₁' := partnerSubgroup_isOpen_of_isOpen al _ hH₁
  obtain ⟨-, hE'0⟩ := hSt p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H) hHo' j y' h' hy'
  have hle' : fixedLayer (partnerSubgroup₂ al H) ≤ fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H y)) :=
    hEq ▸ fixedField_le_fixedField_stabilizer (partnerSubgroup₂ al H) y'
  have hy'E : y' ∈ fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H y)) := hEq ▸ mem_fixedField_stabilizer (partnerSubgroup₂ al H) y'
  have hE' : fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H y)) =
      IntermediateField.adjoin L' ((fixedLayer (partnerSubgroup₂ al H) : Set (maximalProLExtension k' L' A' l)) ∪ {y'}) :=
    hEq.trans hE'0
  letI := upperLayerConstantsAlgebra hle
  letI := upperLayerConstantsAlgebra hle'
  have hc := hCst p l k L A hs H (stabilizerIn₂ H y) hle
  have hc' := hCst p l k' L' A' hs' (partnerSubgroup₂ al H) (partnerSubgroup₂ al (stabilizerIn₂ H y)) hle'
  obtain ⟨hkc1, hkr1, hkP1, hff⟩ := hLev p l k L A hp hl hlp hs (stabilizerIn₂ H y) hH₁ _ hc
  obtain ⟨hkc1', hkr1', hkP1', hff'⟩ := hLev p l k' L' A' hp hl hlp hs' _ hH₁' _ hc'
  choose β₁ hβ₁ using hBK p l k L A k' L' A' al z z' be h hb hA (stabilizerIn₂ H y) hH₁ _ _ hc hc'
  have hlp' : p < l ^ p := Nat.lt_pow_self hl.one_lt
  choose mp mp' hT hT' using layer_transfer_both_ways hLev hR hG p l k L A k' L' A' al z z' be hp2 h hK hb hA
    (stabilizerIn₂ H y) hH₁ _ _ hc hc' β₁ hβ₁ p hlp'
  choose g hg hg' using hGn p l k L A k' L' A' al z z' be h hA (stabilizerIn₂ H y) hH₁ _ _ hc hc'
  exact kummerCover_transfer_input p l h' A₀ B₀ m j hAB hh
    (layerKummerCover (partnerSubgroup₂ al H) (partnerSubgroup₂ al (stabilizerIn₂ H y)) hle' (l ^ j) h' y' hy'E hy' hE' hff') f
    (-(Finsupp.domCongr β.symm N))
    (layerKummerCover H (stabilizerIn₂ H y) hle (l ^ j) f y (mem_fixedField_stabilizer H y) hy hE hff) β.symm hdiv
    g hg' hg (l ^ p) β₁.symm mp' ⟨p, rfl⟩ hlp' ⟨hkc1', hkr1', hkP1', hff'⟩
    ⟨hkc1, hkr1, hkP1, hff⟩ hT' hFk' (natCast_pow_ne_zero_of_charP (ka := k') p l j hl1')

theorem coverDataOnEveryLayer_of (hLev : LayerFieldHypotheses) (hCst : LayerConstantsSurjective) (hDv : TowerHasPrimePowerRoots) (hSt : KummerStepLayer)
    (hPt : LayerKummerStepPartner) (hBK : LayerPlaceBijectionOverConstants) (hGn : PartnerLayerGenusEq) (hR : PoweredKummerRelationExists) (hG : GoodTriplesMatched) : CoverDataOnEveryLayer := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hp2 h hK hb hA H hHo β hβ
  exact ⟨layer_cover_data_forward hLev hCst hDv hSt hPt hBK hGn hR hG p l k L A k' L' A' al z z' be hp2 h hK hb hA
      H hHo β hβ,
    layer_cover_data_backward hLev hCst hDv hSt hPt hBK hGn hR hG p l k L A k' L' A' al z z' be hp2 h hK hb hA
      H hHo β hβ⟩

end G
end PadicSections

end
