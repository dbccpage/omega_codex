import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.TeichmullerSums
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.NormReciprocity.OnePoleFunctions
import Gln.AnabelianGeometry.Foundations.Curves.ZeroDivisorDegree.Main
import Gln.AnabelianGeometry.Foundations.Curves.ZeroDivisorDegree.FundamentalIdentity
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ExtensionToClosure
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.Reciprocity
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
open FunctionFieldLFunctionRoots₂ FunctionFieldLFunctionRoots
theorem finite_poles₂ {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (f : K) :
    {x : B.HPlace ka K | f ∉ x.1}.Finite := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨D, hD⟩ := (base_holds ka K hK).2.2.2.2.1 f hf
  refine D.support.finite_toSet.subset fun x hx => Finsupp.mem_support_iff.2 fun h0 => hx ?_
  obtain ⟨t, ht⟩ := (base_holds ka K hK).1 x
  rw [← ValuationSubring.valuation_le_one_iff, hD x t ht, h0, zpow_zero]
theorem exists_valuation_lt_one_of_divisor_pos {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (hK : B.IsFunField ka K) {a : K}
    {D : B.HDiv ka K} (hD : B.IsDivOf ka K a D) {x : B.HPlace ka K} (hx : 0 < D x) :
    ∃ s : ClosureValuationSubring K, s.valuation (algebraMap K _ a) < 1 := by
  obtain ⟨s, hs⟩ := liftEx_holds K x.1
  obtain ⟨t, ht⟩ := (base_holds ka K hK).1 x
  refine ⟨s, (valuation_comap_lt_one_iff₅ (algebraMap K (Cl K)) s _).1 ?_⟩
  have e : s.comap (algebraMap K (Cl K)) = x.1 := hs
  rw [e, hD x t ht]
  exact zpow_lt_one₀ (zero_lt_iff.2 (by simpa using ne_zero_of_isUnif₂ x t ht)) ht.1 hx
theorem wittVector_reciprocity_implication_holds : WTOf := by
  intro h2 h3 h4 h5 h6 h7 l p _ ka K _ _ _ hB M
  have hp : Fact p.Prime := ⟨hB.1⟩
  obtain ⟨_, _⟩ := charP_and_charP_closure hB
  have ⟨_, _, _, _, hK⟩ := hB
  have hb := base_holds ka K hK
  refine ⟨fun et j ho hj hI => ?_, fun hM D hD hDM => ?_⟩
  · obtain ⟨w, y, ζ, hW, hw⟩ := h2 l p ka K hB M et j ho hj hI
    let M' := (Finset.range j).biUnion fun i => (finite_poles₂ hK (w.coeff i)).toFinset
    have hM' : ∀ x, x ∉ M' ↔ ∀ i < j, w.coeff i ∈ x.1 := fun x => by simp [M']
    choose N hN using fun i => h5 l p ka K hB (w.coeff i) (p ^ j)
    refine ⟨M', (Finset.range j).sup N, Finset.disjoint_left.2 fun x hx => (hM' x).2 fun i _ => hw x hx i, ?_, ?_⟩
    · rintro g ⟨s, ⟨-, hs2⟩, hg⟩
      refine (h3 l p ka K hB j w y ζ et s hW fun i hi => ?_).1 g hg
      by_cases hs : below s = ⊤
      · exact hs ▸ ValuationSubring.mem_top _
      · exact (hM' ⟨below s, fun c => map_mem_valuationSubring_of_finite _ _ c, hs⟩).1 (fun h => hs2 ⟨_, h, rfl⟩) i hi
    intro a D ha hD hog
    by_cases hD0 : D = 0
    · simp [hD0]
    have hD' : B.IsDivOf ka K a⁻¹ (-D) := fun V t ht => by rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]
    obtain ⟨x1, hx1⟩ : ∃ x, 0 < D x := by
      by_contra h; push Not at h; exact hD0 (principal_divisor_eq_zero_of_nonpos hb a ha D hD h)
    obtain ⟨x2, hx2⟩ : ∃ x, 0 < (-D) x := by
      by_contra h; push Not at h; exact hD0 (principal_divisor_eq_zero_of_nonneg hb a ha D hD fun x => by simpa using h x)
    have hta : Transcendental ka a := fun h => by
      obtain ⟨c, rfl⟩ := hK.2.2 a h
      obtain ⟨t, ht⟩ := hb.1 x1
      exact hx1.ne' (divisor_apply_eq_zero_of_valuation_eq_one x1 t ht _ D hD (valuation_algebraMap_const_eq_one₄ x1 c fun e => ha (by rw [e, map_zero])))
    have := (rationalPlaceBelowZero_of_zerosDegreeEqFinrank zerosDegreeEqFinrank_holds ka K hK a hta 0 D (by rwa [map_zero, sub_zero]) x1 hx1).1
    obtain ⟨s1, hs1⟩ := exists_valuation_lt_one_of_divisor_pos hK hD hx1
    obtain ⟨s2, hs2⟩ := exists_valuation_lt_one_of_divisor_pos hK hD' hx2
    have hsup : ∀ x ∈ D.support, ∀ i < j, w.coeff i ∈ x.1 := fun x hx => (hM' x).1 fun h => by
      obtain ⟨t, ht⟩ := hb.1 x
      exact Finsupp.mem_support_iff.1 hx (divisor_apply_eq_zero_of_valuation_eq_one x t ht a D hD
        (valuation_eq_one_of_og_sub_one x t ht a ((Finset.range j).sup N + 1) (by omega) (by exact_mod_cast hog x h)).2)
    obtain ⟨e, he, hq⟩ := exists_card_eq_prime_pow_of_charP (p := p) (ka := ka)
    choose s hs hF using fun x => exists_frobenius_above_of_isFrobeniusOverPlace hK he hq x _ (isFrobeniusOverPlace_chosenFrobenius hp.out hK x)
    choose! r hr hv using fun i (hi : i < j) x (hx : x ∈ D.support) =>
      exists_constant_valuation_sub_lt_one₃ (p := p) hK x (s x) (hs x) ⟨_, hsup x hx i hi⟩
    let c : B.HPlace ka K → WittVector p (Cl K) := fun x => WittVector.mk p fun i => r i x
    choose! t ht hte using fun x (hx : x ∈ D.support) => (h3 l p ka K hB j w y ζ et (s x) hW
      (fun i hi => by rw [hs x]; exact hsup x hx i hi)).2 _ _ (c x) (hF x) fun i hi => ⟨hr i hi x hx, hv i hi x hx⟩
    have key := pow_dvd_sum_wittVector_frobenius_iterate D.support D (fun x => x.deg) c e j fun i hi => by
      rw [← hq]
      refine (pow_dvd_pow _ (Nat.le_succ j)).trans ?_
      have a0 := sum_teichmuller_vs_eq (p := p) D (r i)
      refine a0 ▸ wittVector_congr_iff_pow_dvd_sub.1 (h4 p _ j _ _ fun m hm => ?_)
      obtain ⟨κ, hκ⟩ := hN i a _ rfl (fun v hv u hu => (hog v (by_contra fun h => hv ((hM' v).1 h i hi)) u hu).trans (by
        rw [← Nat.cast_succ, ← Nat.cast_succ, zpow_natCast, zpow_natCast]
        exact pow_le_pow_right_of_le_one' hu.1.le (Nat.succ_le_succ (Finset.le_sup (f := N) (Finset.mem_range.2 hi))))) m hm
      have hV : ∀ x ∈ D.support, Vr p (w.coeff i) x (r i x) := fun x hx => ⟨hr i hi x hx, s x, hs x, hv i hi x hx⟩
      have a1 := h6 l p ka K hB _ a D (r i) _ s1 rfl hD (fun x hx => hV x (Finsupp.mem_support_iff.2 hx.ne')) hs1 m
      have a2 := h6 l p ka K hB _ a⁻¹ (-D) (r i) _ s2 (adjoin_singleton_inv_eq a).symm hD'
        (fun x hx => hV x (Finsupp.mem_support_iff.2 (by simpa using hx.ne'))) hs2 m
      rw [← hκ] at a1 a2
      have b1 := constant_eq_of_valuation_sub_lt_one₃ (p := p) _ (algebraMap_mem_constantSubfield κ)
        (mul_mem (pow_mem (neg_mem (one_mem _)) m) (esymm_vs_mem_constantSubfield D (r i) (hr i hi) m)) a1
      have b2 := constant_eq_of_valuation_sub_lt_one₃ (p := p) _ (algebraMap_mem_constantSubfield κ) (mul_mem (pow_mem (neg_mem (one_mem _)) m)
        (esymm_vs_mem_constantSubfield (-D) (r i) (by rw [Finsupp.support_neg]; exact hr i hi) m)) a2
      exact mul_left_cancel₀ (pow_ne_zero m (neg_ne_zero.2 one_ne_zero)) (b1.symm.trans b2)
    rw [Finset.prod_congr rfl fun x hx => by rw [hte x hx, ← zpow_natCast, ← zpow_mul], ← asRecCut_zpow_sum]
    apply zpow_eq_one_of_wittVector_pow_dvd (k := Cl K) hW.1
    have := dvd_sub key (Finset.dvd_sum fun x hx => (wittVector_congr_iff_pow_dvd_sub.1 (ht x hx)).mul_left (D x : WittVector p (Cl K)))
    convert this using 1
    rw [← Finset.sum_sub_distrib]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by ring
  · obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 hD
    let j := (D x).natAbs
    have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    obtain ⟨ζ0, h0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ProductFormulaTraceTheory.PadicAlgClosure₃ l) (p ^ j)
    obtain ⟨ζ, rfl⟩ := h0.isUnit (NeZero.ne _)
    have hζ : IsPrimitiveRoot ζ (p ^ j) := IsPrimitiveRoot.coe_units_iff.1 h0
    obtain ⟨et, ho, hj, hI, hF⟩ := h7 l p ka K hB M D.support x j ζ hM hDM hx hζ.pow_eq_one
    refine ⟨et, j, ho, hj, hI, ?_⟩
    rw [Finset.prod_eq_single_of_mem x hx fun z hz hzx => by
      rw [hF z hz _ (isFrobeniusOverPlace_chosenFrobenius hp.out hK z), if_neg hzx, one_zpow], hF x hx _ (isFrobeniusOverPlace_chosenFrobenius hp.out hK x), if_pos rfl,
      Ne, hζ.zpow_eq_one_iff_dvd, Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 (Finsupp.mem_support_iff.1 hx)) (Nat.lt_pow_self hp.out.one_lt)

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
