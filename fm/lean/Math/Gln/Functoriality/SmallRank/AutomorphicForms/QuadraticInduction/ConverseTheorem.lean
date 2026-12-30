import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ProductRegrouping
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Unitarity
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem unit_cusp {K : Fld} [NumberField K] {χ : Hecke K} (u : UH χ) : AutomorphicTensorProduct.Unit {cf χ.cusp one_pos} := fun π m => by
  rw [Multiset.mem_singleton.1 m]; exact (Hecke.unitary_iff χ).2 u
theorem core (CP2 : CPS2) (P : AutomorphicTensorProduct.Places) (gl : Glob) (T : TateG) (IF : InfFam) (HL : HeckeL) (OF : CentralCharacterFinitePlace)
    (LM : LocMatch) (MS : RamifiedPlaceMonomialFactors₂) (C : CycExt k k' 2 s σ η) (hk : IsTotallyComplex k') {χ : Hecke k'} (u : UH χ)
    (hS : (badPlacesFinset C χ).Nonempty) : ∃ A, IsWeakAutomorphicInduction C.le {cf χ.cusp one_pos} A ∧ ExactInductionAtSplit C.le {cf χ.cusp one_pos} A := by
  obtain ⟨α, WR, WC, γR, γC, c, a0, a1, c0, hR, hC, hi⟩ := IF k k' s σ η C hk χ u
  have uo : UH (inducedCentralCharacter C χ) := isUnitaryHeckeCharacter_mul (fun x => u _) (isUnitaryHeckeCharacter_of_cyclic_prime C Nat.prime_two)
  obtain ⟨A, -, hA⟩ := CP2 k (badPlacesFinset C χ) (inducedConverseDatum C χ P u) (inducedCentralCharacter C χ) α 2 WR WC γR γC hS a0 a1 uo
    (fun v hv => ⟨irr_unit (WeilDeligneTheory.F.psi_good _) (dat_unit P u fun h => hv (mem_badPlacesFinset₂.2 h)),
      (OF k k' s σ η C χ v fun h => hv (mem_badPlacesFinset₂.2 h)).symm⟩) hR hC (nice_inducedConverseDatum P T HL LM MS u hS a0 c0 hi)
  exact ⟨A, isWeakInduction_of_support_eq P gl _ (fun v h => mem_badPlacesFinset₂.2 h) A hA, exactInductionAtSplit_of_support_eq P _ (fun v h => (mem_badPlacesFinset₂.1 h).1) A hA⟩
theorem isUnitaryHeckeCharacter_of_isOfFinOrder {K : Fld} [NumberField K] {θ : Hecke K} (h : IsOfFinOrder θ.χ) : UH θ := fun x => by
  obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have : θ.χ x ^ n = 1 := DFunLike.congr_fun e x
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0.ne').1 (by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, this]; simp)
theorem exactInductionAtSplit_twist {h : k ≤ k'} (χ : Hecke k') (μ : Hecke k) {A : Isob k} (e : ExactInductionAtSplit h {cf χ.cusp one_pos} A) :
    ExactInductionAtSplit h {cf (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ)).cusp one_pos} (twI μ A) := by
  intro v p hp
  rw [CuspFormLocalComponents₂.isobaricSupport_isobaricTwist, e v p hp, ← Multiset.coe_mapAddMonoidHom, map_sum]
  simp only [Multiset.coe_mapAddMonoidHom]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨c, hc, hpw⟩ := hp w hw
  rw [support_isobaric_singleton₂, support_isobaric_singleton₂, show supp (localComponentClass (cf χ.cusp one_pos).f w) = _ from supp_hecke χ w,
    show supp (localComponentClass (cf (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ)).cusp one_pos).f w) = _ from supp_hecke _ w, hpw]
  simp only [Multiset.map_singleton]
  rw [pull_ch_eq_ch_comp, pull_ch_eq_ch_comp, twist_charClass, localCharacter_mul, localCharacter_nmH_eq_characterCompNorm (mem_placesOver₆.1 hw)]
  congr 2
  refine MonoidHom.ext fun b => ?_
  show lch μ v b * lch χ w (Units.map c.toRingHom.toMonoidHom b) =
    lch χ w (Units.map c.toRingHom.toMonoidHom b) * cN h w (lch μ v) (Units.map c.toRingHom.toMonoidHom b)
  rw [characterCompNorm_apply, SplitPlaceTransport.localNorm_map_localIso hc, mul_comm]
theorem quadraticInduction_of_hypotheses (CP2 : CPS2) (P : AutomorphicTensorProduct.Places) (gl : Glob) (T : TateG) (WO : WeakLiftFormalProperties) (UW : WeakLiftUnitarity) (IF : InfFam) (TR : TwRam)
    (HL : HeckeL) (OF : CentralCharacterFinitePlace) (LM : LocMatch) (MS : RamifiedPlaceMonomialFactors₂) : AI2 := by
  rintro k k' _ _ s σ η C hk ⟨⟨n, π⟩, n0⟩ hr ub
  obtain rfl : n = 1 := hr
  obtain ⟨χ, rfl⟩ := exists_hecke π
  have u : UH χ := (Hecke.unitary_iff χ).1 ub
  obtain ⟨θ, fθ, v, hv, hw⟩ := TR k k' s σ η C hk χ
  obtain ⟨w, wm⟩ := placesOver_nonempty C.le v
  have u' : UH (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ)) := isUnitaryHeckeCharacter_mul u fun x => isUnitaryHeckeCharacter_of_isOfFinOrder fθ.1 _
  obtain ⟨A, h1, h2⟩ := core CP2 P gl T IF HL OF LM MS C hk u' ⟨v, mem_badPlacesFinset₂.2 ⟨hv, w, wm, hw w wm⟩⟩
  have e : (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ)).mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (θ.pow (-1))) = χ := Hecke.ext' fun x => by
    letI := (incl C.le).toAlgebra
    show ((χ.χ x * θ.χ (nmI k x) * θ.χ (nmI k x) ^ (-1 : ℤ) : ℂˣ) : ℂ) = _
    rw [zpow_neg_one, mul_inv_cancel_right]
  have w1 := ((WO k k' C.le A 0 _ 0).1 h1).2.2.2.1 (θ.pow (-1))
  have e' : twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (θ.pow (-1))) {cf (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ)).cusp one_pos} = {cf χ.cusp one_pos} := by
    rw [twI, Multiset.map_singleton]
    show ({cf ((χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ)).cusp.tw _) one_pos} : Isob k') = _
    rw [Hecke.cusp_tw]
    exact congrArg (fun ψ : Hecke k' => ({cf ψ.cusp one_pos} : Isob k')) e
  have x1 := exactInductionAtSplit_twist _ (θ.pow (-1)) h2
  rw [e'] at w1
  rw [e] at x1
  exact ⟨_, (UW k k' 2 s σ η C Nat.prime_two _ _).2 (unit_cusp u) w1, w1, x1⟩
end BaseChangeAndInduction.QuadraticCharacterInduction
