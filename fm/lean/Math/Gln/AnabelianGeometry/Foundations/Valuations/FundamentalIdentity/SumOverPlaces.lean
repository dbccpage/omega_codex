import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.DecompositionGroup
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.SumLemmas

noncomputable section

namespace PadicSections.G.SumOfLocalTerms

open HE PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory PadicSections.G.FrobeniusCongruenceExponent PadicSections.G.InertiaSubgroupAtPlace PadicSections.G.ValuationActionOrbits PadicSections.G.DecompositionInertiaConj

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [CharP (Cl K) p]

theorem lt_act (g : GK K) (s : ClosureValuationSubring K) (x : Cl K) :
    (act g s).valuation x < 1 ↔ s.valuation (g⁻¹ x) < 1 := by
  rw [PadicSections.G.valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, PadicSections.G.valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, map_eq_zero_iff _ (g⁻¹).injective, ← map_inv₀, mem_act]

theorem cg_act (q : ℕ) (g h : GK K) (s : ClosureValuationSubring K) (n : ℕ) (hh : IsFrobeniusCongruence q h s n) :
    IsFrobeniusCongruence q (g * h * g⁻¹) (act g s) n := by
  have e : ∀ a, g⁻¹ ((g * h * g⁻¹) a) = h (g⁻¹ a) := fun a => by
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]; congr 1; group
  refine ⟨fun a => by rw [mem_act, mem_act, e, hh.1], fun a ha => ?_⟩
  rw [lt_act, map_sub, map_pow, e]
  exact hh.2 _ ((mem_act _ _ _).1 ha)

theorem act_inv (g : GK K) (s : ClosureValuationSubring K) : act g⁻¹ (act g s) = s := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem frobeniusDegree_act_of_mem (q : ℕ) (H : Subgroup (GK K)) {g : GK K} (hg : g ∈ H) (s : ClosureValuationSubring K) :
    dg q H (act g s) = dg q H s := by
  have k : ∀ g ∈ H, ∀ (s : ClosureValuationSubring K) n, (∃ h ∈ H, Fr q h s n) → ∃ h ∈ H, Fr q h (act g s) n :=
    fun g hg s n ⟨h, hh, hF⟩ =>
      ⟨_, H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg), hF.1, cg_act q g h s n hF.2⟩
  unfold dg
  congr 1
  ext n
  refine ⟨fun h => ?_, k g hg s n⟩
  have := k _ (H.inv_mem hg) _ n h
  rwa [act_inv] at this

include p in
theorem ramificationIdx_act_of_mem (H : Subgroup (GK K)) {g : GK K} (hg : g ∈ H) (s : ClosureValuationSubring K) :
    ee H (act g s) = ee H s := by
  have k : ∀ (g h : GK K) (s : ClosureValuationSubring K), h ∈ InertiaGroupAt s → g * h * g⁻¹ ∈ InertiaGroupAt (act g s) := fun g h s hh =>
    (mem_inertia_iff_inertAt (p := p) _ _).2 (cg_zero_iff.1 (cg_act p g h s 0 (cg_zero_iff.2 ((mem_inertia_iff_inertAt (p := p) _ _).1 hh))))
  have e1 : (InertiaGroupAt s).map (MulAut.conj g).toMonoidHom = InertiaGroupAt (act g s) := by
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact k g h s hh
    · intro hx
      have := k g⁻¹ x _ hx
      rw [act_inv] at this
      exact ⟨_, this, by simp [mul_assoc]⟩
  have e2 : H.comap (MulAut.conj g).toMonoidHom = H := by
    ext x
    show g * x * g⁻¹ ∈ H ↔ _
    rw [H.mul_mem_cancel_right (H.inv_mem hg), H.mul_mem_cancel_left hg]
  unfold ee
  rw [← e1, ← Subgroup.relIndex_comap, e2]

theorem mem_decompositionGroup_iff (H : Subgroup (GK K)) (t : ClosureValuationSubring K) (g : GK K) : g ∈ DecompositionSubgroupIn₂ H t ↔ g ∈ H ∧ act g t = t := by
  refine and_congr_right fun _ => ⟨act_of_stab, fun h a => ?_⟩
  conv_lhs => rw [← h, mem_act]
  simp

theorem sum_of_loc (H H' : Subgroup (GK K)) (hle : H' ≤ H) (hO : IsOpenGaloisSubgroup₂ H') (s : ClosureValuationSubring K) (hs : s ≠ ⊤)
    (hloc : ∀ t : ClosureValuationSubring K, t ≠ ⊤ →
      ee H' t * dg p H' t = (DecompositionSubgroupIn₂ H' t).relIndex (DecompositionSubgroupIn₂ H t) * (ee H t * dg p H t)) :
    ∑ᶠ (o : PlaceOrbitQuotient H') (_ : ∃ g ∈ H, act g s = o.out), ee H' o.out * dg p H' o.out =
      H'.relIndex H * (ee H s * dg p H s) := by
  haveI := fin_index H' hO
  refine Eq.trans ?_ (PadicSections.G.FiberCardOrbitSum.orbit_sum act act_mul act_one H H' hle
    (Subgroup.FiniteIndex.index_ne_zero (H := H'.subgroupOf H)) (DecompositionSubgroupIn₂ H) (mem_decompositionGroup_iff H) s _)
  refine finsum_congr fun o => finsum_congr fun ⟨g, hg, e⟩ => ?_
  have e1 : ∀ t, (DecompositionSubgroupIn₂ H' t).relIndex (DecompositionSubgroupIn₂ H t) = H'.relIndex (DecompositionSubgroupIn₂ H t) := fun t => by
    rw [← Subgroup.inf_relIndex_right, ← Subgroup.inf_relIndex_right (H := H')]
    congr 1
    ext g
    simp only [Subgroup.mem_inf]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2⟩⟩
  have e2 := hloc _ (act_ne_top g hs)
  rw [e1, ramificationIdx_act_of_mem (p := p) H hg, frobeniusDegree_act_of_mem p H hg, e] at e2
  exact e2

end PadicSections.G.SumOfLocalTerms
