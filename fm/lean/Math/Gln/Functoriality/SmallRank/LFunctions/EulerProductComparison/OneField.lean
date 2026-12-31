import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FunctionalEquation
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SupportCharacterSeparation
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct Polynomial
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalCoefficients.BaseChangeRankOne (heckeCharCompNorm)
variable {k : Fld} [NumberField k] {n m : ℕ} {v : AutomorphicTensorProduct.Pl k}
abbrev IsobaricPairList (A B : Isob k) : List (CF k × CF k) := (A ×ˢ B).toList
abbrev PairIndex (A B : Isob k) : Type := Fin (IsobaricPairList A B).length
abbrev fa {A B : Isob k} (i : PairIndex A B) : CF k := ((IsobaricPairList A B).get i).1
abbrev fb {A B : Isob k} (i : PairIndex A B) : CF k := ((IsobaricPairList A B).get i).2
theorem pairIndex_mem {A B : Isob k} (i : PairIndex A B) : fa i ∈ A ∧ fb i ∈ B :=
  Multiset.mem_product.1 (Multiset.mem_toList.1 (List.get_mem _ i))
theorem prod_pairIndex {M : Type*} [CommMonoid M] (A B : Isob k) (g : CF k → CF k → M) :
    ∏ i : PairIndex A B, g (fa i) (fb i) = (A.map fun a => (B.map fun b => g a b).prod).prod := by
  simp only [fa, fb, List.get_eq_getElem]
  rw [Fin.prod_univ_fun_getElem (IsobaricPairList A B) fun p => g p.1 p.2, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  simp [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]
theorem sum_pairIndex_tensor_satake (A B : Isob k) (v) : ∑ i : PairIndex A B, tens (sat ((fb i).f.loc v)) (sat ((fa i).f.loc v)) =
    tens (satI A v) (satI B v) := by
  simp only [fa, fb, List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem (IsobaricPairList A B) fun p => tens (sat (p.2.f.loc v)) (sat (p.1.f.loc v)), ← Multiset.sum_coe,
    ← Multiset.map_coe, Multiset.coe_toList]
  show ((A.bind fun a => B.map (Prod.mk a)).bind _) = _
  simp only [tens, satI, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rw [Multiset.bind_bind (sat _)]
  refine Multiset.bind_congr fun b _ => ?_
  rw [Multiset.bind_map_comm]; simp only [mul_comm]
theorem tens_one (s : Multiset ℂ) : tens s {1} = s := by
  simp only [tens, Multiset.map_singleton, mul_one]
  exact (Multiset.bind_singleton _ _).trans (Multiset.map_id' _)
def pr (a b : CF k) (ua : a.f.Unitary) (ub : b.f.Unitary) : UnitaryCuspFormPair k := @UnitaryCuspFormPair.mk k k _ (le_refl k) b a ub ua
theorem inducedTensorSatakeClass_pair (a b : CF k) (ua ub) : InducedTensorSatakeClass (pr a b ua ub) v = tens (sat (b.f.loc v)) (sat (a.f.loc v)) := by
  show ∑ w ∈ ov (le_refl k) v, (tens (sat (b.f.loc w)) (sat (a.f.loc w))).bind (nthRoots (fd (le_refl k) w)) = _
  rw [LocalBaseChange₃.placesOver_refl₄, Finset.sum_singleton, LocalBaseChange₃.fd_refl, show nthRoots (R := ℂ) 1 = fun a => {a} from funext fun a => by rw [nthRoots, pow_one, roots_X_sub_C],
    Multiset.bind_singleton, Multiset.map_id']
theorem gamma_pr_eq_gamma_localComponent (a b : CF k) (ua ub) (χ s) : (pr a b ua ub).gam v χ s = gam (localComponentClass b.f v) (tw χ (localComponentClass a.f v)) (ψv v) s := by
  show ∏ w ∈ ov (le_refl k) v, gam (localComponentClass b.f w) (tw (cN (le_refl k) w χ) (localComponentClass a.f w)) (ψv w) s = _
  rw [LocalBaseChange₃.placesOver_refl₄, Finset.prod_singleton, LocalBaseChange₃.characterCompNorm_refl]
theorem heckeCharCompNorm_refl (χ : Hecke k) : heckeCharCompNorm (le_refl k) χ = χ :=
  LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar (Eventually.of_forall fun v => (localCharacter_nmH_eq_characterCompNorm (LocalBaseChange₃.placeUnder_refl₅ v) χ).trans (LocalBaseChange₃.characterCompNorm_refl _))
def fam {A B : Isob k} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (i : PairIndex A B) : UnitaryCuspFormPair k :=
  pr (fa i) (fb i) (uA _ (pairIndex_mem i).1) (uB _ (pairIndex_mem i).2)
theorem fam_mu {A B : Isob k} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) : MuS (fam uA uB) 0 v = tens (satI A v) (satI B v) := by
  simp [MuS, fam, inducedTensorSatakeClass_pair, ← sum_pairIndex_tensor_satake]
variable (gl : Glob)
include gl
theorem pos (π : CF k) (v) : 0 < dm (localComponentClass π.f v) ∧ IsGenericClass (ψv v) (localComponentClass π.f v) ∧ GoodPsi (ptV k v) (ψv v) := by
  obtain ⟨-, -, g, d, p, -⟩ := gl k _ π.f v π.2
  exact ⟨π.2.trans_eq d.symm, p, g⟩
theorem isobaricGamma_eq_prod_pairIndex (A B : Isob k) {χ : Chr (ptV k v)} (c : Continuous χ) :
    MeromorphicEq (isobaricTwistedLocalGamma A B v χ) fun s => ∏ i : PairIndex A B, gam (localComponentClass (fb i).f v) (tw χ (localComponentClass (fa i).f v)) (ψv v) s := by
  refine MeromorphicEq.trans ?_ (MeromorphicEq.of_eq fun s => (prod_pairIndex A B fun a b => gam (localComponentClass b.f v) (tw χ (localComponentClass a.f v)) (ψv v) s).symm)
  rw [isobaricTwistedLocalGamma, isobaricSupport, isobaricSupport, Multiset.map_bind]
  show MeromorphicEq (multisetGammaFactor (A.map _).sum (B.map _).sum _) _
  rw [multisetGamma_sum_left]
  simp only [multisetGamma_sum_right]
  refine MeromorphicEq.mprod _ fun a _ => MeromorphicEq.mprod _ fun b _ => ?_
  obtain ⟨a1, a2, g⟩ := pos gl a v
  obtain ⟨b1, b2, -⟩ := pos gl b v
  have a3 : 0 < dm (tw χ (localComponentClass a.f v)) := by rwa [rank_class_twist c]
  rw [← supp_tw c a1, multisetGamma_comm g (allCuspidal_support a3) (allCuspidal_support b1)]
  exact (gam_supp g b1 a3 b2 (a2.tw c)).symm
theorem isobaricGamma_eq_familyGamma {A B : Isob k} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) {χ : Chr (ptV k v)} (c : Continuous χ) :
    MeromorphicEq (isobaricTwistedLocalGamma A B v χ) (ShiftedGammaProduct (fam uA uB) 0 v χ) :=
  (isobaricGamma_eq_prod_pairIndex gl A B c).trans (MeromorphicEq.of_eq fun s => by simp only [ShiftedGammaProduct, fam, gamma_pr_eq_gamma_localComponent, Pi.zero_apply, add_zero])
theorem gam_symm {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) {a b} :
    RankinSelbergTheory.Gam π π' a b → RankinSelbergTheory.Gam π' π a b := fun ⟨a1, a2, a3, a4, h⟩ => ⟨a1, a2, a3, a4, fun P Pd ε J => h P Pd ε fun v =>
  (LE_loc_iff_GD_localComponent gl hn hm).2 (((LE_loc_iff_GD_localComponent gl hm hn).1 (J v)).symm (gl _ _ π v hn).2.2.1)⟩
theorem exists_archimedean_factors_family {A B : Isob k} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) {μ g} : IsIsobaricArchimedeanGamma (twI μ A) B g → ∃ x y : PairIndex A B → ℂ → ℂ,
    (∀ i, (fam uA uB i).Inf μ (x i) (y i)) ∧ IsMeromorphicNowhereLocallyZero (fun s => ∏ i, y i s) ∧ ∀ s, g s = (∏ i, x i s) / ∏ i, y i s := by
  rintro ⟨a, b, h, rfl⟩
  have H := fun i : PairIndex A B => h _ (Multiset.mem_map_of_mem _ (pairIndex_mem i).1) _ (pairIndex_mem i).2
  refine ⟨fun i => a (cf ((fa i).f.tw μ) (fa i).2) (fb i), fun i => b (cf ((fa i).f.tw μ) (fa i).2) (fb i), fun i => ?_, (Ent.prod _ fun i _ => ⟨(H i).2.1, (H i).2.2.2.1⟩).mer, fun s => ?_⟩
  · show RankinSelbergTheory.Gam (fb i).f ((fa i).f.tw (heckeCharCompNorm (le_refl k) μ)) (a (cf ((fa i).f.tw μ) (fa i).2) (fb i)) _
    rw [heckeCharCompNorm_refl]
    exact gam_symm gl (fa i).2 (fb i).2 (H i)
  · rw [← Finset.prod_div_distrib]
    exact (congrArg Multiset.prod (Multiset.map_map _ _ A)).trans (prod_pairIndex A B fun π π' => a (cf (π.f.tw μ) π.2) π' s / b (cf (π.f.tw μ) π.2) π' s).symm
theorem sat_abs (π : Cusp k (Fin n)) (hn : 0 < n) (z : ℂ) (s : (π.loc v).Sph) (s' : ((π.twAbs z).loc v).Sph) :
    sat ((π.twAbs z).loc v) = (sat (π.loc v)).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-z)) := by
  refine (sat_tw gl π hn (Hecke.abs k z) s s').trans ?_
  congr 2
  funext a
  congr 1
  rw [Hecke.loc_apply]
  show ((abI (localIdeleEmbedding₂ v _) : ℝ) : ℂ) ^ z = _
  rw [ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, ← zpow_neg_one, AutomorphicRepresentationsGL.Lc.zpow_cpow (SymplecticTransfer.residueCard_pos₃ v)]; simp
theorem sat_one : ∀ᶠ v in cofinite, sat ((Hecke.one k).cusp.loc v) = {1} := by
  obtain ⟨α, h⟩ := exists_heckeMatrix_satake gl (Hecke.one k).cusp one_pos
  filter_upwards [sph_ae gl (Hecke.one k).cusp one_pos] with v s
  have := (((LocalCoefficients.BaseChangeRankOne.one_loc _ v).hecke (Hecke.loc_cont _ v) _).1 (h v s).1).2
  rw [Hecke.loc_apply] at this
  rw [(h v s).2]
  exact Multiset.singleton_inj.2 this
end BaseChangeAndInduction.SupportCharacterSeparation
namespace BaseChangeAndInduction
open SupportCharacterSeparation AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem gammaComparison_oneField_of_functionalEquation (fe : RankinSelbergTheory.GlobalFunctionalEquation₂) (pt : RankinSelbergTheory.Part) (gl : Glob) : GammaComparisonOfEqualSatake := by
  intro k _ A B A' B' a b a' b' E
  obtain ⟨c, c0, c1, c2, c3⟩ := core pt gl (p := fam a b) (q := fam a' b') (z := 0) (z' := 0)
    (E.mono fun v e => by rw [fam_mu, fam_mu, e]) fe
  have fi := eventually_cofinite.1 c1
  have hS : ∀ v ∉ fi.toFinset, c v = 1 := fun v h => by_contra fun e => h (fi.mem_toFinset.2 e)
  refine ⟨c, _, c0, hS, fun v χ cχ => ((isobaricGamma_eq_familyGamma gl a b cχ).trans (c2 v χ cχ)).trans (MeromorphicEq.rfl.mul (isobaricGamma_eq_familyGamma gl a' b' cχ).symm),
    fun μ g g' u G G' => ?_⟩
  obtain ⟨x, y, h1, h2, h3⟩ := exists_archimedean_factors_family gl a b G
  obtain ⟨x', y', k1, k2, k3⟩ := exists_archimedean_factors_family gl a' b' G'
  filter_upwards [c3 μ x y x' y' u h1 k1, h2.ne, k2.ne] with s e n n'
  simp only [Pi.zero_apply, add_zero] at e
  rw [h3, k3, ← mul_div_assoc, div_eq_div_iff n n', ← e,
    finprod_eq_prod_of_mulSupport_subset _ (s := fi.toFinset) fun v hv => fi.mem_toFinset.2 hv]
theorem gammaComparisonNonunitary_of_functionalEquation (fe : RankinSelbergTheory.GlobalFunctionalEquation₂) (pt : RankinSelbergTheory.Part) (gl : Glob) : GammaComparisonNonunitary := by
  intro k _ X Z A uX uZ E
  choose r hr using fun π : CF k => haveI : Nonempty (Fin π.rk) := ⟨⟨0, π.2⟩⟩; π.f.exists_unitary
  have u1 : AutomorphicTensorProduct.Unit (oneI k) := fun π h => by
    rw [Multiset.mem_singleton.1 h]; exact (Hecke.unitary_iff _).2 fun _ => norm_one
  let p : PairIndex A (oneI k) → UnitaryCuspFormPair k := fun i => pr (cf ((fa i).f.twAbs (r (fa i))) (fa i).2) (fb i) (hr _) (u1 _ (pairIndex_mem i).2)
  obtain ⟨c, c0, -, c2, -⟩ := core pt gl (p := p) (q := fam uX uZ) (z := fun i => -r (fa i)) (z' := 0) (by
    filter_upwards [E, sat_one gl (k := k), eventually_all.2 fun i : PairIndex A (oneI k) =>
      (sph_ae gl (fa i).f (fa i).2).and (sph_ae gl ((fa i).f.twAbs (r (fa i))) (fa i).2)] with v e o s
    rw [fam_mu, ← e, show satI A v = tens (satI A v) (satI (oneI k) v) by
      rw [oneI, satI, satI, Multiset.singleton_bind]; exact (tens_one _).symm.trans (congrArg _ o.symm), ← sum_pairIndex_tensor_satake]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inducedTensorSatakeClass_pair, sat_abs gl _ (fa i).2 _ (s i).1 (s i).2, tens_map, Multiset.map_map]
    refine (Multiset.map_congr rfl fun a _ => ?_).trans (Multiset.map_id' _)
    rw [Function.comp, mul_assoc, ← qPow_neg_add]; simp) fe
  refine ⟨c, fun v => ⟨c0 v, fun χ cχ => (((isobaricGamma_eq_prod_pairIndex gl _ _ cχ).trans (MeromorphicEq.of_eq fun s => ?_)).trans (c2 v χ cχ)).trans
    (MeromorphicEq.rfl.mul (isobaricGamma_eq_familyGamma gl uX uZ cχ).symm)⟩⟩
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨a1, a2, g⟩ := pos gl (fa i) v
  obtain ⟨b1, b2, -⟩ := pos gl (fb i) v
  have a3 : 0 < LocalHarmonicAnalysis.LinkedSegments.dm (tw χ (localComponentClass (fa i).f v)) := by rwa [rank_class_twist cχ]
  rw [gamma_pr_eq_gamma_localComponent, (gl _ _ (fa i).f v (fa i).2).2.2.2.2.2.2.1, tw_comm, ← gam_tw_move g (nu_cont _) b1 a3 b2 (a2.tw cχ),
    gam_nu g _ b1 a3 b2 (a2.tw cχ)]
  simp
end BaseChangeAndInduction
