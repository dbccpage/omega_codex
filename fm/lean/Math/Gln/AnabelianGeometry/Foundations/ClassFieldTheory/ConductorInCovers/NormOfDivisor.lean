import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.RamificationIndex
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.Different
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.TwistingFormula
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.LocalDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.SumOverPlaces
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.NormOfDivisor
open HE HR LocalFrobenius DivisorPushforward₃ ComapCoprimePartFixed FieldOfCover IntegralDerivations FinitelyManyRamifiedPlaces Different₂ RamificationIndexFormula
variable {K : Type} [Field K] {l p : ℕ} [Fact l.Prime] {H U : Subgroup (GK K)} {s : ClosureValuationSubring K} {y z : Cl K} {c c' : ClosureValuationSubring K → ℤ} {Z : ValuationSubringSet K} {χ : GK K → PadicAlgClosureIntegers₅ l}
def IsOrderFunction (H : Subgroup (GK K)) (y : Cl K) (c : ClosureValuationSubring K → ℤ) : Prop := c ⊤ = 0 ∧ ∀ s t, s ≠ ⊤ → IsUniformizerFixedBy H s t → s.valuation y = s.valuation t ^ c s
structure LocalValuationFacts (p : ℕ) (K : Type) [Field K] : Prop where
  L : GaloisDiscreteIntegralDerivations K
  D : DK p K
  E : LocalFrobeniusFacts p K
  P : FinitePolesOfConjugates K
  F : ∀ s : ClosureValuationSubring K, s ≠ ⊤ → Finite (IsLocalRing.ResidueField (below s))
theorem uf_act_of_uf {g : GK K} {t : Cl K} (hg : g ∈ H) (h : IsUniformizerFixedBy H s t) : IsUniformizerFixedBy H (act g s) t :=
  uf_of_uf_act (H.inv_mem hg) (by rwa [act_inv])
theorem cnt [Fintype (H ⧸ U.subgroupOf H)] [U.FiniteIndex] (hl : U ≤ H) {g : GK K} (hg : g ∈ H) :
    (Finset.univ.filter fun q : H ⧸ U.subgroupOf H => mk U (act q.out.1⁻¹ s) = mk U (act g s)).card = U.relIndex (DecompositionInertiaConj.DecompositionSubgroupIn₂ H (act g s)) := by
  have := Fintype.ofFinite (↥(DecompositionInertiaConj.DecompositionSubgroupIn₂ H (act g s)) ⧸ U.subgroupOf (DecompositionInertiaConj.DecompositionSubgroupIn₂ H (act g s)))
  let em := (Subgroup.quotientSubgroupOfEmbeddingOfLE U (fun _ h => h.1 : DecompositionInertiaConj.DecompositionSubgroupIn₂ H (act g s) ≤ H)).trans (MulAction.toPerm (⟨g, hg⟩⁻¹ : H)).toEmbedding
  have hem : ∀ i : DecompositionInertiaConj.DecompositionSubgroupIn₂ H (act g s), em (QuotientGroup.mk i) = QuotientGroup.mk ((⟨g, hg⟩ : H)⁻¹ * ⟨i.1, i.2.1⟩) := fun _ => rfl
  rw [show Finset.univ.filter _ = Finset.univ.map em from ?_, Finset.card_map]
  · simp [Subgroup.relIndex, Subgroup.index]
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, mk_iff]
  constructor
  · rintro ⟨u, hu, e⟩
    refine ⟨QuotientGroup.mk ⟨g * q.out * u⁻¹, (SumOfLocalTerms.mem_decompositionGroup_iff _ _ _).2 ⟨H.mul_mem (H.mul_mem hg q.out.2) (H.inv_mem (hl hu)), ?_⟩⟩, ?_⟩
    · conv_lhs => rw [← e, ← act_mul, ← act_mul]
      congr 1; group
    · refine Eq.trans ?_ (QuotientGroup.out_eq' q)
      rw [hem, QuotientGroup.eq]
      show (g⁻¹ * (g * q.out * u⁻¹))⁻¹ * q.out ∈ U
      convert hu using 1; group
  · rintro ⟨i, rfl⟩
    obtain ⟨i, rfl⟩ := QuotientGroup.mk_surjective i
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf H) (⟨g, hg⟩⁻¹ * ⟨i.1, i.2.1⟩)
    refine ⟨u.1.1, u.2, ?_⟩
    rw [hem, hu, ← act_mul]
    refine Eq.trans ?_ ((SumOfLocalTerms.mem_decompositionGroup_iff _ _ _).1 (inv_mem i.2)).2
    rw [← act_mul]; congr 1; simp
variable (k : LocalValuationFacts p K) (hH : IsOpenGaloisSubgroup₂ H)
include k hH
theorem an (hs : s ≠ ⊤) {t : Cl K} (ht : IsUniformizerFixedBy H s t) : StrictAnti fun n : ℤ => s.valuation t ^ n :=
  zpow_right_strictAnti₀ ((k.L H hH).2 s hs t ht).1 ht.2.1
theorem exists_isOrderFunction (hy : ProductFormulaTraceTheory.IsSeparableFixedBy H y) (y0 : y ≠ 0) : ∃ c, IsOrderFunction H y c := by
  have : ∀ s : ClosureValuationSubring K, ∃ d : ℤ, (s = ⊤ → d = 0) ∧ ∀ t, s ≠ ⊤ → IsUniformizerFixedBy H s t → s.valuation y = s.valuation t ^ d := fun s => by
    by_cases hs : s = ⊤
    · exact ⟨0, fun _ => rfl, fun _ h => absurd hs h⟩
    obtain ⟨t, ht⟩ := (k.D H s hH hs).1
    obtain ⟨d, hd⟩ := ((k.L H hH).2 s hs t ht).2.1 y hy y0
    exact ⟨d, fun e => absurd e hs, fun τ _ hτ => by rw [hd, valuation_eq_of_uf ht hτ]⟩
  choose d d0 d1 using this
  exact ⟨d, d0 _ rfl, d1⟩
theorem isOrderFunction_eq_zero_of_valuation_eq_one (h : IsOrderFunction H y c) (hv : s ≠ ⊤ → s.valuation y = 1) : c s = 0 := by
  by_cases hs : s = ⊤
  · exact hs ▸ h.1
  obtain ⟨t, ht⟩ := (k.D H s hH hs).1
  exact (an k hH hs ht).injective ((h.2 s t hs ht).symm.trans ((hv hs).trans (zpow_zero _).symm))
theorem ne_zero_of_isOrderFunction (h : IsOrderFunction H y c) (hs : s ≠ ⊤) : y ≠ 0 := by
  obtain ⟨t, ht⟩ := (k.D H s hH hs).1
  rintro rfl
  exact (zpow_pos ((k.L H hH).2 s hs t ht).1 _).ne (by simpa using h.2 s t hs ht)
theorem dv_of_od (hy : ProductFormulaTraceTheory.IsSeparableFixedBy H y) (h : IsOrderFunction H y c) (hZ : ∀ s ≠ ⊤, below s ∈ Z → s.valuation y = 1) : IsInvariantDivisorOff H Z c := by
  refine ⟨fun g hg s => ?_, ?_, fun s hs => by_contra fun e => hs (isOrderFunction_eq_zero_of_valuation_eq_one k hH h fun a => hZ s a (by_contra fun b => e ⟨a, b⟩))⟩
  · by_cases hs : s = ⊤
    · rw [hs, ValuationActionOrbits.act_top]
    obtain ⟨t, ht⟩ := (k.D H s hH hs).1
    have := h.2 _ t (act_ne g hs) (uf_act_of_uf hg ht)
    rw [act_valuation_eq_zpow_iff, hy.2 _ (H.inv_mem hg), ht.1.2 _ (H.inv_mem hg), h.2 s t hs ht] at this
    exact ((an k hH hs ht).injective this).symm
  · obtain ⟨Y, m, hY, hp⟩ := k.P {y, y⁻¹}
    refine (fin_r k.E hH hY).subset fun o ho => by_contra fun e => ho (isOrderFunction_eq_zero_of_valuation_eq_one k hH h fun a => ?_)
    have b : below o.out ∉ Y := fun b => e ⟨a, b⟩
    have := (o.out.valuation_le_one_iff _).2 ((hp y⁻¹ (by simp) _ a 1).1 b)
    rw [AlgEquiv.one_apply, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using ne_zero_of_isOrderFunction k hH h a))] at this
    exact le_antisymm ((o.out.valuation_le_one_iff _).2 ((hp y (by simp) _ a 1).1 b)) this
theorem characterOfDivisor_add (hχ : IsMultiplicativeOn₄ H (o1 χ)) (h : IsInvariantDivisorOff H Z c) (h' : IsInvariantDivisorOff H Z c') : dv p H (o1 χ) (c + c') = dv p H (o1 χ) c * dv p H (o1 χ) c' := by
  have f : ∀ c, IsInvariantDivisorOff H Z c → (Function.mulSupport fun o : PlaceOrbitQuotient H => (o1 χ (fr p H o.out ^ (-c o.out))).det).Finite := fun c h =>
    h.2.1.subset fun o ho e => ho (by simp [e, hχ.1])
  refine Eq.trans (finprod_congr fun o => ?_) (finprod_mul_distrib (f c h) (f c' h'))
  by_cases e : c o.out = 0
  · simp [e, hχ.1]
  have m := (k.E H hH _ (h.2.2 _ e).1).1
  rw [Pi.add_apply, neg_add, zpow_add, hχ.2 _ (zpow_mem m _) _ (zpow_mem m _), Matrix.det_mul]
theorem nc [Fact p.Prime] [CharP K p] [Fintype (H ⧸ U.subgroupOf H)] (hU : IsOpenGaloisSubgroup₂ U) (hl : U ≤ H) (hz : H.carrier ∩ InertiaOff₂ Z ⊆ U) (hχ : IsOpenKernelRepresentation H (InertiaOff₂ Z) (o1 χ))
    (hy : ProductFormulaTraceTheory.IsSeparableFixedBy U y) (h' : IsOrderFunction U y c') (hZ : ∀ s ≠ ⊤, below s ∈ Z → s.valuation y = 1) (h : IsOrderFunction H (∏ q : H ⧸ U.subgroupOf H, ap q y) c) :
    dv p U (o1 χ) c' = dv p H (o1 χ) c := by
  have d' := dv_of_od k hU hy h' hZ
  have := fi hU
  have e : c = pu p H U c' := funext fun s => by
    by_cases o : IsPlaceOff Z s
    swap
    · rw [pushforward_eq_zero (divisor_eq_zero_of_not_isPlaceOff d'.2.2 o)]
      refine isOrderFunction_eq_zero_of_valuation_eq_one k hH h fun a => (map_prod _ _ _).trans (Finset.prod_eq_one fun q _ => ?_)
      have := (act_valuation_eq_zpow_iff (s := s) q.out.1⁻¹ y 1 0).1 (by
        rw [zpow_zero]; exact hZ _ (act_ne _ a) (by rw [below_act]; exact by_contra fun b => o ⟨a, b⟩))
      rwa [zpow_zero] at this
    obtain ⟨t, ht⟩ := (k.D H s hH o.1).1
    have v : ∀ q : H ⧸ U.subgroupOf H, s.valuation (ap q y) = s.valuation t ^ c' (mk U (act q.out.1⁻¹ s)).out := fun q => by
      have o' := of_act q.out.1⁻¹ o
      obtain ⟨τ, hτ⟩ := (k.D U _ hU o'.1).1
      obtain ⟨-, -, -, hv⟩ := (k.D H _ hH o'.1).2 U hl 1 hU (by rw [one_mul, ramificationIdx_eq_of_isPlaceOff k.E hH hl hz o'])
      obtain ⟨u, hu, e⟩ := (mk_eq (mk U (act q.out.1⁻¹ s))).1 rfl
      have := h'.2 _ τ o'.1 hτ
      rw [← pow_one (ValuationSubring.valuation _ τ), ← hv t τ (uf_act_of_uf (H.inv_mem q.out.2) ht) hτ, act_valuation_eq_zpow_iff, inv_inv, ht.1.2 _ q.out.2] at this
      rwa [← e, d'.1 u hu]
    have e1 : c s = ∑ q : H ⧸ U.subgroupOf H, c' (mk U (act q.out.1⁻¹ s)).out := (an k hH o.1 ht).injective (by
      simp only [← h.2 s t o.1 ht, map_prod, v]
      exact Finset.induction_on Finset.univ (by simp) fun a T ha ih => by
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ ((k.L H hH).2 s o.1 t ht).1.ne'])
    obtain ⟨T, hT, -⟩ := fib k.E hH hU hl o.1
    simp only [pu, ← hT, finsum_mem_finset_eq_sum]
    rw [e1, ← Finset.sum_fiberwise_of_maps_to' (t := T) (g := fun q : H ⧸ U.subgroupOf H => mk U (act q.out.1⁻¹ s)) (f := fun o => c' o.out) fun q _ => by
      obtain ⟨u, hu, e⟩ := (mk_eq (mk U (act q.out.1⁻¹ s))).1 rfl
      exact (hT _).2 ⟨_, H.mul_mem (hl hu) (H.inv_mem q.out.2), (act_mul _ _ _).trans e⟩]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨g, hg, e⟩ := (hT x).1 hx
    have o' := of_act g o
    have := k.F _ o'.1
    have lc := LocalDegreeFormula.loc (p := p) H U hH hU hl (act g s)
    rw [ramificationIdx_eq_of_isPlaceOff k.E hH hl hz o', mul_left_comm, mul_right_inj' (k.E H hH _ o'.1).2.2.1, frobeniusDegree_act_eq hg,
      show DecompositionInertiaConj.DecompositionSubgroupIn₂ U (act g s) = U ⊓ DecompositionInertiaConj.DecompositionSubgroupIn₂ H (act g s) from Subgroup.ext fun a => ⟨fun b => ⟨b.1, hl b.1, b.2⟩, fun b => ⟨b.1, b.2.2⟩⟩,
      Subgroup.inf_relIndex_right, ← cnt hl hg, (mk_eq x).2 ⟨1, U.one_mem, (act_one _).trans e⟩, e] at lc
    rw [lc, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (frobeniusDegree_ne_zero k.E hH o.1)), Finset.sum_const, nsmul_eq_mul, mul_comm]
  obtain ⟨δ, hδ⟩ := exists_units_eq_det hχ.1
  rw [dv_eq_pd_det k.E hU d'.2.1 h'.1 (BrauerInductionTensorProduct.isMultiplicativeOn_of_le hχ.1 hl) fun g hg => hδ g (hl hg), dv_eq_pd_det k.E hH (e ▸ finite_support_pu d') h.1 hχ.1 hδ,
    pd_eq_pd_pu k.E hH hU hl d' hχ.1 hχ.2.2 hδ, e]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.NormOfDivisor
