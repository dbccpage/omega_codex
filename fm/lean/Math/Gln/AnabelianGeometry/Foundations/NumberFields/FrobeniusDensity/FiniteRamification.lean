import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.SplittingRamificationStatement
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.TeichmullerRoots

noncomputable section

namespace PadicSections
namespace G
namespace InertiaFixesOffFinite

open NumberField IsDedekindDomain Polynomial

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem int_mem (w : ValuationSubring K) (a : 𝓞 K) : (a : K) ∈ w := by
  have h1 : IsIntegral ℤ (a : K) := RingOfIntegers.isIntegral_coe a
  have h2 : IsIntegral w (a : K) := h1.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w) (K := K)).mp h2
  rw [← hy]
  exact y.2

private def phi (w : ValuationSubring K) : 𝓞 K →+* w :=
  (algebraMap (𝓞 K) K).codRestrict w (fun a => int_mem w a)

private def pr (w : ValuationSubring K) : Ideal (𝓞 K) :=
  (IsLocalRing.maximalIdeal w).comap (phi w)

omit [NumberField K] in
private theorem mem_centerIdeal_iff (w : ValuationSubring K) (a : 𝓞 K) :
    a ∈ pr w ↔ w.valuation (a : K) < 1 := by
  unfold pr
  rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

omit [NumberField K] in
private theorem val_one (w : ValuationSubring K) (a : 𝓞 K) (ha : a ∉ pr w) :
    w.valuation (a : K) = 1 := by
  rw [mem_centerIdeal_iff] at ha
  exact le_antisymm ((w.valuation_le_one_iff _).mpr (int_mem w a)) (not_lt.mp ha)

private theorem centerIdeal_ne_bot_of_ne_top (w : ValuationSubring K) (hw : w ≠ ⊤) : pr w ≠ ⊥ := by
  intro h
  apply hw
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb' : b ∉ pr w := by
    rw [h, Ideal.mem_bot]
    exact nonZeroDivisors.ne_zero hb
  rw [← w.valuation_le_one_iff, map_div₀]
  have e1 : w.valuation (algebraMap (𝓞 K) K b) = 1 := val_one w b hb'
  rw [e1, div_one, w.valuation_le_one_iff]
  exact int_mem w a

private def hv (w : ValuationSubring K) (hw : w ≠ ⊤) : HeightOneSpectrum (𝓞 K) where
  asIdeal := pr w
  isPrime := by unfold pr; infer_instance
  ne_bot := centerIdeal_ne_bot_of_ne_top w hw

private theorem le_w (w : ValuationSubring K) (hw : w ≠ ⊤) :
    HeightOneSpectrum.valuationSubringAtPrime K (hv w hw) ≤ w := by
  rintro x ⟨a, s, hs, rfl⟩
  have e1 : w.valuation (algebraMap (𝓞 K) K s) = 1 := val_one w s hs
  rw [← w.valuation_le_one_iff, map_mul, map_inv₀, e1, inv_one, mul_one, w.valuation_le_one_iff]
  exact int_mem w a

theorem finite_valuationSubrings_notMem (c : K) : {v : ValuationSubring K | c ∉ v}.Finite := by
  obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) c
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hS : {P : HeightOneSpectrum (𝓞 K) | P.asIdeal ∣ Ideal.span {d}}.Finite :=
    Ideal.finite_factors (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
  refine (hS.image fun P => HeightOneSpectrum.valuationSubringAtPrime K P).subset ?_
  intro v hv'
  have hvt : v ≠ ⊤ := fun h => hv' (h ▸ ValuationSubring.mem_top _)
  have hdp : d ∈ pr v := by
    by_contra hn
    apply hv'
    rw [← v.valuation_le_one_iff, map_div₀, val_one v d hn, div_one, v.valuation_le_one_iff]
    exact int_mem v a
  refine ⟨hv v hvt, ?_, ValuationSubring.eq_of_le_of_ne_top (hle := le_w v hvt) (hTop := hvt)⟩
  show pr v ∣ Ideal.span {d}
  rw [Ideal.dvd_span_singleton]
  exact hdp

omit [NumberField K] in
private theorem coeff_mem' {P : K[X]} {v : ValuationSubring K}
    (hv : v ∉ ⋃ i ∈ P.support, {v : ValuationSubring K | P.coeff i ∉ v}) (i : ℕ) : P.coeff i ∈ v := by
  by_cases hi : i ∈ P.support
  · by_contra h
    exact hv (Set.mem_biUnion hi h)
  · rw [Polynomial.notMem_support_iff.mp hi]; exact v.zero_mem

private theorem finite_valuationSubrings_coeff_notMem₂ (P : K[X]) :
    (⋃ i ∈ P.support, {v : ValuationSubring K | P.coeff i ∉ v}).Finite :=
  P.support.finite_toSet.biUnion fun i _ => finite_valuationSubrings_notMem _

omit [NumberField K] in
private theorem aeval_mem (w : ValuationSubring (HE.Cl K)) {P : K[X]}
    (hP : HE.below w ∉ ⋃ i ∈ P.support, {v : ValuationSubring K | P.coeff i ∉ v})
    {x : HE.Cl K} (hx : x ∈ w) : aeval x P ∈ w := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (ValuationSubring.mem_comap.mp (coeff_mem' hP i)) (pow_mem hx i)

theorem fix_off (x : HE.Cl K) : ∃ T : Set (ValuationSubring K), T.Finite ∧
    ∀ w : ValuationSubring (HE.Cl K), HE.below w ∉ T → ∀ g : HE.GK K, HE.InertAt g w → g x = x := by
  classical
  have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hsep : (minpoly K x).Separable := Algebra.IsSeparable.isSeparable K x
  obtain ⟨a, b, hab⟩ := hsep
  refine ⟨(⋃ i ∈ (minpoly K x).support, {v : ValuationSubring K | (minpoly K x).coeff i ∉ v}) ∪
    (⋃ i ∈ b.support, {v : ValuationSubring K | b.coeff i ∉ v}),
    (finite_valuationSubrings_coeff_notMem₂ _).union (finite_valuationSubrings_coeff_notMem₂ _), fun w hw g hg => ?_⟩
  have hwf := fun h => hw (Or.inl h)
  have hwb := fun h => hw (Or.inr h)
  set F := (minpoly K x).map (algebraMap K (HE.Cl K)) with hF
  have hFm : F.Monic := (minpoly.monic hi).map _
  have hroot : ∀ r, aeval r (minpoly K x) = 0 → r ∈ w := by
    intro r hr
    refine HR.mem_valuationSubring_of_monic_root₄ w F hFm (fun j => ?_) r ?_
    · rw [coeff_map, w.valuation_le_one_iff]; exact ValuationSubring.mem_comap.mp (coeff_mem' hwf j)
    · rw [eval_map, ← aeval_def]; exact hr
  have hx : aeval x (minpoly K x) = 0 := minpoly.aeval K x
  have hy : aeval (g x) (minpoly K x) = 0 := by
    show aeval ((g : HE.Cl K →ₐ[K] HE.Cl K) x) (minpoly K x) = 0
    rw [aeval_algHom_apply, hx, map_zero]
  have hxw : x ∈ w := hroot x hx
  have hisr : ∀ r, r ∈ F.roots ↔ aeval r (minpoly K x) = 0 := by
    intro r
    rw [mem_roots hFm.ne_zero, IsRoot.def, hF, eval_map, ← aeval_def]
  by_contra hne
  have hder := (IsAlgClosed.splits F).eval_root_derivative hFm ((hisr x).mpr hx)
  have hyr : g x ∈ F.roots.erase x := (Multiset.mem_erase_of_ne hne).mpr ((hisr _).mpr hy)
  have hm : x - g x ∈ (F.roots.erase x).map (x - ·) := Multiset.mem_map_of_mem _ hyr
  rw [← Multiset.prod_erase hm] at hder
  have hrest : (((F.roots.erase x).map (x - ·)).erase (x - g x)).prod ∈ w := by
    refine multiset_prod_mem _ fun z hz => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_erase hz)
    exact sub_mem hxw (hroot r ((hisr r).mp (Multiset.mem_of_mem_erase hr)))
  have hlt : w.valuation (x - g x) < 1 := by
    rw [← neg_sub, Valuation.map_neg]; exact hg.2 x hxw
  have hd : w.valuation (eval x (derivative F)) < 1 := by
    rw [hder, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).mpr hrest)) hlt
  have h1 := congrArg (aeval x) hab
  simp only [map_add, map_mul, hx, mul_zero, zero_add, map_one] at h1
  have e : aeval x (derivative (minpoly K x)) = eval x (derivative F) := by
    rw [hF, derivative_map, eval_map, aeval_def]
  rw [e] at h1
  have hb1 : w.valuation (aeval x b) ≤ 1 := (w.valuation_le_one_iff _).mpr (aeval_mem w hwb hxw)
  have := congrArg w.valuation h1
  rw [map_mul, map_one] at this
  have h2 : w.valuation (aeval x b) * w.valuation (eval x (derivative F)) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' hb1) hd
  rw [this] at h2
  exact lt_irrefl _ h2

end InertiaFixesOffFinite

theorem finiteRamification_holds₂ : Nf0Ram := by
  intro K _ _ N hN _
  obtain ⟨E, hE, hEN⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) (N : Set (HE.GK K))).mp
    (hN.mem_nhds N.one_mem)
  let bs := Module.finBasis K E
  choose T hT hTx using fun i => InertiaFixesOffFinite.fix_off (K := K) ((bs i : E) : HE.Cl K)
  refine ⟨⋃ i, T i, Set.finite_iUnion hT, fun w _ hw g hg => hEN ?_⟩
  have hb : ∀ i, g ((bs i : E) : HE.Cl K) = (bs i : E) :=
    fun i => hTx i w (fun h => hw (Set.mem_iUnion.mpr ⟨i, h⟩)) g hg
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have e1 := bs.sum_repr ⟨y, hy⟩
  have e2 : y = ∑ i, (bs.repr ⟨y, hy⟩ i) • ((bs i : E) : HE.Cl K) := by
    have := congrArg (fun z : E => (z : HE.Cl K)) e1
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
    exact this.symm
  rw [e2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, hb i]

end G
end PadicSections
