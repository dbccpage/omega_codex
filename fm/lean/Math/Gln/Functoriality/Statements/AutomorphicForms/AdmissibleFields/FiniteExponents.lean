import Gln.Functoriality.Statements.Statements.AdmissibleFields.Temperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.TwistParameters
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductBaseCase
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.ArchimedeanSeparation
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.CuspFormStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.TemperednessLemmas
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SplitPlaceIdentity
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.FinitePlaceExponents
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open CyclicBaseChange.InfiniteExponentShift (one_unit finiteExponents_ne_zero finiteExponents_eq_unitaryPart_shift)
variable {k : Fld} [NumberField k]
theorem weilSystem_apply_place_eq (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : SolubleTowers.N.wS A (ptV k v).P = LocalLanglandsCorrespondence.wI (ptV k v) A := by
  rw [SolubleTowers.N.wS, dif_pos (ptV k v).max]
  exact LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point (ptV k v) A
theorem support_tensor_finite_place (H : Prerequisites₂) (T : In.T3A) (ad : SolubleTowers.Adm k) (v : AutomorphicTensorProduct.Pl k) (X Z B : Isob k) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z)
    (W : IsWeakTensorProduct₂ X Z B) : SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k v) B) =
      SymmetricPowerDeduction.Loc.sup (SymmetricPowerDeduction.Loc.tenP (LocalLanglandsCorrespondence.parI (ptV k v) X) (LocalLanglandsCorrespondence.parI (ptV k v) Z)) := by
  have w := congrFun (T k ad X Z B uX uZ W) (ptV k v).P
  have r := H.recS H.Z (ptV k v)
  rw [Pi.mul_apply, weilSystem_apply_place_eq, weilSystem_apply_place_eq, weilSystem_apply_place_eq] at w
  refine ((r.2 _ _).1).1 (w.trans ?_)
  exact ((r.2 _ _).2.1).symm
theorem finiteExponent_weakTensor_eq_add (H : Prerequisites₂) (T : In.T3A) (ad : SolubleTowers.Adm k) (v : AutomorphicTensorProduct.Pl k) (π ρ : CF k) (B : Isob k) (uπ : π.f.Unitary)
    (uρ : ρ.f.Unitary) (W : IsWeakTensorProduct₂ {π} {ρ} B) (σ : CF k) (hσ : σ ∈ B) (e : ℝ) (he : e ∈ CyclicBaseChange.exF v σ) :
    ∃ a ∈ CyclicBaseChange.exF v π, ∃ b ∈ CyclicBaseChange.exF v ρ, ∃ m : ℤ, e = a + b + m := by
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 he
  have L := LocalCoefficients.wlf.laws (ptV k v)
  have t := support_tensor_finite_place H T ad v {π} {ρ} B (one_unit uπ) (one_unit uρ) W
  have s1 : LocalLanglandsCorrespondence.parI (ptV k v) {π} = π.f.par (ptV k v) := Multiset.singleton_bind _ _
  have s2 : LocalLanglandsCorrespondence.parI (ptV k v) {ρ} = ρ.f.par (ptV k v) := Multiset.singleton_bind _ _
  rw [L.supTensor, s1, s2] at t
  have e0 := SymmetricPowerDeduction.Loc.sup_bind (l := locOf (ptV k v)) B fun π => π.f.par (ptV k v)
  have m1 : c ∈ SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k v) B) :=
    (show SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k v) B) = _ from e0) ▸ Multiset.mem_bind.2 ⟨σ, hσ, hc⟩
  rw [t] at m1
  obtain ⟨a, ha, m2⟩ := Multiset.mem_bind.1 m1
  obtain ⟨b, hb, m3⟩ := Multiset.mem_bind.1 m2
  obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 m3
  exact ⟨a.2, Multiset.mem_map_of_mem _ ha, b.2, Multiset.mem_map_of_mem _ hb, 0, by simp⟩
theorem gt_of (I : AutomorphicTensorProduct.In) {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (t : SolubleTowers.HasTensorProducts h) : CyclicBaseChange.SymSquareTwistedExteriorOrders.GoodPlacesWithTensor (SolubleTowers.Gd h) where
  sph a := SolubleTowers.Tc.spherical_of_goodPlace h a
  loc a b P hP e := ⟨(a P hP e).1, b _ (SolubleTowers.Tc.inertia_le_and_spherical_of_und_eq h ((SolubleTowers.Tc.placeBelow_primePoint h P hP).trans e) a)⟩
  add a b P hP e := ⟨(a P hP e).1, SolubleTowers.Tc.sph_add.2 ⟨(a P hP e).2, (b P hP e).2⟩⟩
  ev X := SolubleTowers.Tc.eventually_goodPlace₂ I h X
  ten X Z uX uZ := (t X Z uX uZ).imp fun _ hB v a => hB v trivial a
end AdmissibleField.FinitePlaceExponents
namespace AdmissibleField
theorem finiteExponentInvariant_holds (H : Prerequisites₂) (T : In.T3A) : In.FiniteExponentInvariant := fun _ _ ad v =>
  ⟨CyclicBaseChange.InfiniteExponentShift.finiteExponents_ne_zero H.Z v, CyclicBaseChange.InfiniteExponentShift.finiteExponents_eq_unitaryPart_shift H.Z v, fun π ρ B uπ uρ W σ hσ e he =>
    FinitePlaceExponents.finiteExponent_weakTensor_eq_add H T ad v π ρ B uπ uρ W σ hσ e he⟩
theorem hasGoodPlaces_of_prerequisites (H : Prerequisites₂) : In.HasGoodPlaces₂ := fun K _ ad => by
  obtain ⟨F, L, _, tr, h1, h2, st⟩ := ad
  exact ⟨_, FinitePlaceExponents.gt_of H.I h1 (H.second_assembled_auxiliary_statement F K h1 tr ⟨h1, L, h2, st⟩)⟩
end AdmissibleField
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.FinitePlaceExponents
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.Ar ArchimedeanWhittakerTheory.InfinityTypeSeparation UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter
open BaseChangeAndInduction.SupportCharacterSeparation (PairIndex fa fb pairIndex_mem fam pr prod_pairIndex MuS InducedTensorSatakeClass)
open BaseChangeAndInduction (MeromorphicEq Glob UnitaryCuspFormPair)
open CMBaseChange.ArchimedeanSeparation (exists_pair_archimedean_data complexParameter_twAbs₂ gammaQuotient_shift)
open SolubleTowers.In (complexParameter_twist₃ bind_lowerBlockParams ok_shT_of_add_two_le_abs parameters_eq_of_shift_map_eq)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open CyclicBaseChange.InfiniteExponentShift (one_unit)
variable {k : Fld} [NumberField k]
theorem gammaFactor_twist_eq_mul_pairs (In : AutomorphicTensorProduct.In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) [IsTotallyComplex k] (X Z B : Isob k) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z B)
    (μ : Hecke k) (uμ : μ.cusp.Unitary) (hU : BaseChangeAndInduction.UH μ) (a : CP k → ℤ) (t : CP k → ℝ)
    (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y) :
    ∃ D : ℂ, D ≠ 0 ∧ MeromorphicEq (gR (shT a t (complexPlaceParameters B))) fun s => D * gR (shT a t (projectionDatum X Z)) s := by
  have gl := In.glob
  have I : T.LocInf := LocalHarmonicAnalysis.locAll.2.1
  choose r hr using fun π : CF k => haveI : Nonempty (Fin π.rk) := ⟨⟨0, π.2⟩⟩; π.f.exists_unitary
  have u1 : AutomorphicTensorProduct.Unit (oneI k) := fun π h => by
    rw [Multiset.mem_singleton.1 h]; exact (Hecke.unitary_iff _).2 fun _ => norm_one
  let A' : CF k → CF k := fun π => cf (π.f.twAbs (r π)) π.2
  let p : PairIndex B (oneI k) → UnitaryCuspFormPair k := fun i => pr (A' (fa i)) (fb i) (hr _) (u1 _ (pairIndex_mem i).2)
  let q := fam uX uZ
  obtain ⟨c, c0, -, -, c3⟩ := BaseChangeAndInduction.SupportCharacterSeparation.core In.part gl (p := p) (q := q) (z := fun i => -r (fa i)) (z' := 0) (by
    filter_upwards [W, BaseChangeAndInduction.SupportCharacterSeparation.sat_one gl (k := k), eventually_all.2 fun i : PairIndex B (oneI k) =>
      (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl (fa i).f (fa i).2).and (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl ((fa i).f.twAbs (r (fa i))) (fa i).2)] with v e o s
    rw [BaseChangeAndInduction.SupportCharacterSeparation.fam_mu, ← e, show satI B v = tens (satI B v) (satI (oneI k) v) by
      rw [oneI, satI, satI, Multiset.singleton_bind]; exact (BaseChangeAndInduction.SupportCharacterSeparation.tens_one _).symm.trans (congrArg _ o.symm), ← BaseChangeAndInduction.SupportCharacterSeparation.sum_pairIndex_tensor_satake]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [BaseChangeAndInduction.SupportCharacterSeparation.inducedTensorSatakeClass_pair, BaseChangeAndInduction.SupportCharacterSeparation.sat_abs gl _ (fa i).2 _ (s i).1 (s i).2, BaseChangeAndInduction.SupportCharacterSeparation.tens_map, Multiset.map_map]
    refine (Multiset.map_congr rfl fun a _ => ?_).trans (Multiset.map_id' _)
    rw [Function.comp, mul_assoc, ← BaseChangeAndInduction.SupportCharacterSeparation.qPow_neg_add]; simp) In.fe
  choose x y C hC hI hY hE using fun i : PairIndex B (oneI k) => exists_pair_archimedean_data In M (A' (fa i)) (fb i) (hr _) (u1 _ (pairIndex_mem i).2) μ uμ
  choose x' y' C' hC' hI' hY' hE' using fun j : PairIndex X Z => exists_pair_archimedean_data In M (fa j) (fb j) (uX _ (pairIndex_mem j).1) (uZ _ (pairIndex_mem j).2) μ uμ
  have e3 := c3 μ x y x' y' hU hI hI'
  simp only [Pi.zero_apply, add_zero] at e3
  have eL : MeromorphicEq (fun s => ∏ i, x i (s + -r (fa i)) / y i (s + -r (fa i))) fun s => (∏ i, C i) * gR (shT a t (complexPlaceParameters B)) s := by
    refine (MeromorphicEq.prod _ fun i _ => (hE i).shift (-r (fa i))).trans (MeromorphicEq.of_eq fun s => ?_)
    rw [Finset.prod_mul_distrib]
    congr 1
    have e : ∀ π : CF k, (TensorCharacterMultiset ((A' π).f.tw μ) (cf (Hecke.one k).cusp one_pos).f).map (fun x => (x.1, x.2 + -(r π : ℂ))) =
        ∑ w, (π.f.parC w).map fun x => (x.1 + 2 * a w, x.2 + t w * Complex.I) := fun π => by
      rw [show TensorCharacterMultiset ((A' π).f.tw μ) (cf (Hecke.one k).cusp one_pos).f = Xpc ((A' π).f.tw μ) (Hecke.one k).cusp from rfl, Xpc_one I]
      simp only [A', complexParameter_twist₃ I _ μ a t hμ, complexParameter_twAbs₂ I]
      rw [← Multiset.coe_mapAddMonoidHom, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Multiset.coe_mapAddMonoidHom, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ => ?_
      refine Prod.ext rfl ?_
      simp only [Function.comp]
      ring
    simp only [gammaQuotient_shift]
    rw [prod_pairIndex B (oneI k) fun π o => gR ((TensorCharacterMultiset ((A' π).f.tw μ) o.f).map fun x => (x.1, x.2 + -(r π : ℂ))) s]
    simp only [oneI, Multiset.map_singleton, Multiset.prod_singleton, e]
    rw [← gammaQuotient_bind]
    simp only [bind_sum, shT, complexPlaceParameters, Multiset.map_bind]
  have eR : MeromorphicEq (fun s => ∏ j, x' j s / y' j s) fun s => (∏ j, C' j) * gR (shT a t (projectionDatum X Z)) s := by
    refine (MeromorphicEq.prod _ fun j _ => hE' j).trans (MeromorphicEq.of_eq fun s => ?_)
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [prod_pairIndex X Z fun π π' => gR (TensorCharacterMultiset (π.f.tw μ) π'.f) s, ← bind_lowerBlockParams I X Z μ a t hμ, gammaQuotient_bind]
    simp only [gammaQuotient_bind]
  have hK : (∏ᶠ v, c v) ≠ 0 := finprod_induction (p := (· ≠ 0)) one_ne_zero (fun _ _ => mul_ne_zero) c0
  have hP : (∏ i, C i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hC i
  have hP' : (∏ j, C' j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hC' i
  have m1 : BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero fun s => ∏ i, y i (s + -r (fa i)) := (BaseChangeAndInduction.SupportCharacterSeparation.Ent.prod _ fun i _ => (hY i).shift _).mer
  have m2 : BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero fun s => ∏ j, y' j s := (BaseChangeAndInduction.SupportCharacterSeparation.Ent.prod _ fun j _ => hY' j).mer
  refine ⟨(∏ i, C i)⁻¹ * (∏ᶠ v, c v)⁻¹ * ∏ j, C' j, mul_ne_zero (mul_ne_zero (inv_ne_zero hP) (inv_ne_zero hK)) hP', ?_⟩
  filter_upwards [e3, eL, eR, m1.ne, m2.ne] with s h1 h2 h3 n1 n2
  simp only [Finset.prod_div_distrib] at h2 h3
  have h4 : gR (shT a t (complexPlaceParameters B)) s = (∏ i, C i)⁻¹ * ((∏ i, x i (s + -r (fa i))) / ∏ i, y i (s + -r (fa i))) := by
    rw [h2]; field_simp
  have h5 : gR (shT a t (projectionDatum X Z)) s = (∏ j, C' j)⁻¹ * ((∏ j, x' j s) / ∏ j, y' j s) := by
    rw [h3]; field_simp
  rw [h4, h5]
  field_simp
  linear_combination h1
theorem bd_half (I : AutomorphicTensorProduct.In) (ρ : CF k) (u : ρ.f.Unitary) : CyclicBaseChange.ExponentBoundAE {ρ} (1 / 2) := by
  filter_upwards [BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob ρ] with v s α m
  rw [CMBaseChange.satake_singleton₃] at m
  have h := ((I.exp k _ ρ.f v ρ.2 u).1 s).1 α m
  rw [← Real.sqrt_eq_rpow]
  have q1 := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v
  exact (Real.le_sqrt (norm_nonneg _) (by linarith)).2 h.1.le
theorem re_B (H : Prerequisites₂) {X Z B : Isob k} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z B) (bX : CyclicBaseChange.ExponentBoundAE X (1 / 2)) (w : CP k) :
    ∀ x ∈ complexPlaceParameters B w, |x.2.re| < 1 := fun x hx => by
  obtain ⟨σ, mσ, hx⟩ := Multiset.mem_bind.1 hx
  have e1 : σ.f.parC w = ((U σ).f.parC w).map fun x => (x.1, x.2 + (yy σ : ℂ)) :=
    (congrArg (fun f => Cusp.parC f w) (BaseChangeAndInduction.UnitarityOfLifts.f_eq σ)).trans (CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalCoefficients.locInf _ _ w)
  rw [e1] at hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  have a := abs_re_isobaricComplexParam_lt_half LocalHarmonicAnalysis.locAll.2.1 RankinSelbergTheory.H.MS_holds (one_unit (BaseChangeAndInduction.UnitarityOfLifts.unitaryNormalisation_unitary σ)) w y
    (Multiset.mem_bind.2 ⟨U σ, Multiset.mem_singleton_self _, hy⟩)
  have b := H.sh k X Z B (1 / 2) uX uZ W (by norm_num) bX σ mσ
  have a' := abs_lt.1 a
  have b' := abs_le.1 b
  simp only [Complex.add_re, Complex.ofReal_re]
  rw [abs_lt]
  constructor <;> linarith
theorem complexExponents_weakTensor (H : Prerequisites₂) [IsTotallyComplex k] (X Z B : Isob k) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z B)
    (bX : CyclicBaseChange.ExponentBoundAE X (1 / 2)) (w : CP k) :
    pz (complexPlaceParameters B w) = (pz (complexPlaceParameters X w)).bind (fun p => (pz (complexPlaceParameters Z w)).map (p + ·)) ∧
      antiholomorphicExponents (complexPlaceParameters B w) = (antiholomorphicExponents (complexPlaceParameters X w)).bind fun p => (antiholomorphicExponents (complexPlaceParameters Z w)).map (p + ·) := by
  have I : T.LocInf := LocalHarmonicAnalysis.locAll.2.1
  have hB := re_B H uX uZ W bX
  have hY := abs_re_lt_one_of_mem_prs I RankinSelbergTheory.H.MS_holds uX uZ
  have key : ∀ a : CP k → ℤ, (∀ j, ((gammaWeightBound (complexPlaceParameters B) (projectionDatum X Z) : ℕ) : ℤ) + 2 ≤ |a j|) →
      ∃ t, (shT a t (complexPlaceParameters B)).map yv = (shT a t (projectionDatum X Z)).map yv := by
    intro a ha
    obtain ⟨μ, t, hUH, hμ⟩ := exists_unitary_heckeCharacter_even_weight ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds a
    have uμ : μ.cusp.Unitary := (Hecke.unitary_iff _).2 hUH
    refine ⟨t, ?_⟩
    obtain ⟨D, hD, e⟩ := gammaFactor_twist_eq_mul_pairs H.I H.mb X Z B uX uZ W μ uμ hUH a t hμ
    exact core' (ok_shT_of_add_two_le_abs ha fun w x hx => ⟨hB w x hx, natAbs_weight_le_bound (.inl hx)⟩)
      (ok_shT_of_add_two_le_abs ha fun w x hx => ⟨hY w x hx, natAbs_weight_le_bound (.inr hx)⟩) hD e
  have hs := parameters_eq_of_shift_map_eq (complexPlaceParameters B) (projectionDatum X Z) hB hY key w
  rw [hs.1, hs.2, pz_prs_eq_bind, qz_prs_eq_bind]
  exact ⟨rfl, rfl⟩
theorem inf_casesT (H : Prerequisites₂) [IsTotallyComplex k] (φ : k →+* ℂ) : ∃ (w : CP k) (g : ℤ × ℂ → ℂ),
    (∀ {n : ℕ} (f : Cusp k (Fin n)), f.inf φ = (f.parC w).map g) ∧
    (∀ (x : ℤ × ℂ) (y : ℝ), (g (x.1, x.2 + y)).re = (g x).re + y) ∧
    ∀ X Z B : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → CyclicBaseChange.ExponentBoundAE X (1 / 2) →
      (complexPlaceParameters B w).map g = ((complexPlaceParameters X w).map g).bind fun p => ((complexPlaceParameters Z w).map g).map (p + ·) := by
  have hr : ¬ (InfinitePlace.mk φ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  let w : CP k := ⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩
  by_cases e : φ = (InfinitePlace.mk φ).embedding
  · refine ⟨w, fun a => a.2 + (a.1 : ℂ) / 2, fun f => ?_, fun x y => ?_, fun X Z B uX uZ W b => (complexExponents_weakTensor H X Z B uX uZ W b w).1⟩
    · rw [Cusp.inf, dif_neg hr, if_pos e]; rfl
    · simp; ring
  · refine ⟨w, fun a => a.2 - (a.1 : ℂ) / 2, fun f => ?_, fun x y => ?_, fun X Z B uX uZ W b => (complexExponents_weakTensor H X Z B uX uZ W b w).2⟩
    · rw [Cusp.inf, dif_neg hr, if_neg e]; rfl
    · simp; ring
end AdmissibleField.FinitePlaceExponents
namespace AdmissibleField
open CyclicBaseChange.InfiniteExponentShift in
theorem infiniteExponentInvariant_holds (H : Prerequisites₂) : In.ArchimedeanExponentInvariant := fun _ _ _ φ => by
  obtain ⟨w, g, h, hg, t⟩ := FinitePlaceExponents.inf_casesT H φ
  exact ⟨infiniteExponents_ne_zero h, infiniteExponents_eq_unitaryPart_shift h hg, fun π ρ B uπ uρ W σ hσ e he =>
    exI_eq_add_add_int_of_mem h (t _ _ B (one_unit uπ) (one_unit uρ) W (FinitePlaceExponents.bd_half H.I π uπ)) σ hσ e he⟩
end AdmissibleField
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.FinitePlaceExponents
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (ofUnitaryCusp)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open CyclicBaseChange.RamanujanGL6 CyclicBaseChange.RamanujanGL6.CuspFormSystem CyclicBaseChange.RamanujanGL6.TemperedGLSixSeven
theorem sol_cyc {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
    (C : CycExt k k' d s σ η) : SolStep k k' := by
  obtain ⟨ξ, h, -⟩ := C.hom
  have e : (Gal k').subgroupOf (Gal k) = ξ.ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, h]
  refine ⟨C.le, inferInstance, ?_⟩
  rw [e]
  exact ⟨inferInstance, Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective ξ)⟩
theorem isTotallyComplex_of_le₇ {E L : Fld} [NumberField E] [NumberField L] [IsTotallyComplex E] (h : E ≤ L) : IsTotallyComplex L := ⟨fun w => by
  by_contra c
  exact (InfinitePlace.not_isComplex_iff_isReal.2 ((InfinitePlace.not_isComplex_iff_isReal.1 c).comap (incl h)))
    (IsTotallyComplex.isComplex _)⟩
theorem down (I : AutomorphicTensorProduct.In) {K L : Fld} [NumberField K] [NumberField L] (h : K ≤ L) {A : Isob K} {A' : Isob L} (W : WBC h A A')
    (T : ∀ σ ∈ A', CMBaseChange.IsTemperedAlmostEverywhere₃ {σ}) : CMBaseChange.IsTemperedAlmostEverywhere₃ A := by
  have T' : ∀ᶠ w in cofinite, ∀ σ ∈ A'.toFinset, CMBaseChange.Tp {σ} w :=
    (Filter.eventually_all_finset _).2 fun σ m => T σ (Multiset.mem_toFinset.1 m)
  filter_upwards [TensorSquareSelfDual.eventually_forall_places_over h (T'.and W), ev_sph I A] with v a b
  refine ⟨b, fun α m => ?_⟩
  obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty h v
  obtain ⟨t, e⟩ := a w hw
  rw [BaseChangeAndInduction.mem_placesOver₆.1 hw] at e
  have m' : α ^ fd h w ∈ satI A' w := by rw [e]; exact Multiset.mem_map_of_mem _ m
  obtain ⟨σ, mσ, m2⟩ := Multiset.mem_bind.1 m'
  have := (t σ (Multiset.mem_toFinset.2 mσ)).2 _ (by rw [satake_singleton₄]; exact m2)
  rw [norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (BaseChangeAndInduction.fd_pos h w).ne').1 this
theorem exists_totallyComplex_admissible_extension (H : Prerequisites₂) {K : Fld} [NumberField K] (ad : SolubleTowers.Adm K) : ∃ (L : Fld) (_ : NumberField L) (_ : IsTotallyComplex L) (_ : K ≤ L),
    SolubleTowers.Adm L ∧ SolubleTowers.N.HasSolubleGaloisClosure K L := by
  obtain ⟨E, _, s, σ, χ, cm, C, -, -⟩ := H.qe K ∅
  obtain ⟨_, -⟩ := H.twF.2.2.2.2.2.2 E K
  have st := (H.twF.2.2.2.1 Q0 E K inferInstance (rationals_le K) (sol_cyc C)).1
  obtain ⟨n, t⟩ := H.twF.2.1 K (E ⊔ K) inferInstance st
  exact ⟨E ⊔ K, inferInstance, isTotallyComplex_of_le₇ le_sup_left, le_sup_right, (H.twF.1 n K _ t).2.2.2.2.2 inferInstance ad,
    le_sup_right, _, le_rfl, st⟩
end AdmissibleField.FinitePlaceExponents
namespace AdmissibleField
open TotallyRealFunctoriality (ofUnitaryCusp)
open CharactersWithLocalConditions AutomorphicTensorProduct
theorem temperednessClause_of_goodPlaces (H : Prerequisites₂) (C : In.CongruenceClassTemperedness) (G : In.HasGoodPlaces₂) (F : In.FiniteExponentInvariant) (Iv : In.ArchimedeanExponentInvariant) : In.TemperednessClause := fun K _ ad π hyp => by
  rcases hyp with ⟨v, c⟩ | ⟨τ, c⟩
  · obtain ⟨g, t⟩ := G K ad
    exact H.t4A K ad π ((C K g t (CyclicBaseChange.exF v) (F K ad v) (ofUnitaryCusp π) π.2.2).1 c)
  · obtain ⟨L, _, _, h, adL, sc⟩ := FinitePlaceExponents.exists_totallyComplex_admissible_extension H ad
    have u1 : AutomorphicTensorProduct.Unit ({ofUnitaryCusp π} : Isob K) := CyclicBaseChange.InfiniteExponentShift.one_unit π.2.2
    obtain ⟨A', uA, -, eI, b⟩ := (H.ew K L h ad sc).2.2 _ u1
    have W : WBC h {ofUnitaryCusp π} A' := (SolubleTowers.Tc.eventually_placeBelow₂ h (CyclicBaseChange.RamanujanGL6.TemperedGLSixSeven.ev_sph H.I _)).mono fun w s => (b w s).2
    obtain ⟨φ', e⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb h τ
    have sub : ∀ σ ∈ A', ∀ a ∈ CyclicBaseChange.exI φ' σ, a ∈ CyclicBaseChange.exI τ (ofUnitaryCusp π) := fun σ hσ a ha => by
      have E := eI φ'
      rw [e] at E
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ha
      have m : p ∈ BaseChangeAndInduction.isobaricInfinitesimalCharacter A' φ' := Multiset.mem_bind.2 ⟨σ, hσ, hp⟩
      rw [E] at m
      have m' : p ∈ (ofUnitaryCusp π).f.inf τ := by simpa [BaseChangeAndInduction.isobaricInfinitesimalCharacter] using m
      exact Multiset.mem_map_of_mem _ m'
    obtain ⟨g, t⟩ := G L adL
    exact H.t4A K ad π (FinitePlaceExponents.down H.I h W fun σ m =>
      (C L g t (CyclicBaseChange.exI φ') (Iv L φ') σ (uA σ m)).1 fun a ha b hb => c a (sub σ m a ha) b (sub σ m b hb))
end AdmissibleField
end
end
