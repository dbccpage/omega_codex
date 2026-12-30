import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Invariant

noncomputable section

namespace PadicSections
namespace G

open ChainInvariant MoebiusChainField

theorem chainStepRationalCoordinate_holds : ChainStepRationalCoordinate := by
  intro k _ l y z al be _ hy hne hz
  unfold GeneratesRationalCoordinate at *
  set F := Subfield.closure (Set.range (algebraMap k (AlgebraicClosure (RatFunc k))) ∪ {z}) with hF
  have hk : ∀ c : k, algebraMap k (AlgebraicClosure (RatFunc k)) c ∈ F :=
    fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have hzF : z ∈ F := Subfield.subset_closure (Or.inr rfl)
  have hm : moebiusCoordinate al be y ∈ F := hz ▸ pow_mem hzF l
  have hinj := (algebraMap k (AlgebraicClosure (RatFunc k))).injective
  have hyF : y ∈ F := by
    cases al with
    | none =>
      cases be with
      | none => exact absurd rfl hne
      | some b =>
        simp only [moebiusCoordinate] at hm
        by_cases h : y - algebraMap k _ b = 0
        · rw [sub_eq_zero.mp h]; exact hk b
        · have key : (1 / (y - algebraMap k _ b))⁻¹ + algebraMap k _ b = y := by
            rw [one_div, inv_inv]; ring
          have := add_mem (inv_mem hm) (hk b)
          rwa [key] at this
    | some a =>
      cases be with
      | none =>
        simp only [moebiusCoordinate] at hm
        have key : (y - algebraMap k _ a) + algebraMap k _ a = y := by ring
        have := add_mem hm (hk a)
        rwa [key] at this
      | some b =>
        simp only [moebiusCoordinate] at hm
        by_cases h : y - algebraMap k _ b = 0
        · rw [sub_eq_zero.mp h]; exact hk b
        · set m := (y - algebraMap k _ a) / (y - algebraMap k _ b) with hmdef
          have hmul : m * (y - algebraMap k _ b) = y - algebraMap k _ a := div_mul_cancel₀ _ h
          have hab : a ≠ b := fun e => hne (by rw [e])
          have h1 : 1 - m ≠ 0 := by
            intro e
            have hm1 : m = 1 := (sub_eq_zero.mp e).symm
            rw [hm1, one_mul] at hmul
            exact hab (hinj (by linear_combination hmul))
          have key : (algebraMap k _ a - m * algebraMap k _ b) / (1 - m) = y := by
            rw [div_eq_iff h1]; linear_combination hmul
          have := div_mem (sub_mem (hk a) (mul_mem hm (hk b))) (sub_mem (one_mem F) hm)
          rwa [key] at this
  exact Subfield.closure_le.mpr
    (Set.union_subset (Set.range_subset_iff.mpr fun c => hk c) (Set.singleton_subset_iff.mpr hyF)) hy

theorem chainStepPointsFinite_holds : ChainStepPointsFinite := by
  intro k _ l S al be hac hl _ hS hnone h3 hal hbe hne
  have := hac
  have hl0 : 0 < l := hl.pos
  have hfin : (ovr l al be S).Finite := by
    have hT : ∀ s ∈ S, {c : k | some (c ^ l) = moebiusPoint al be s}.Finite := by
      intro s _
      cases h : moebiusPoint al be s with
      | none => simp
      | some d =>
        apply (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hl0 d)).subset
        intro c hc
        simp only [Set.mem_ofPred_eq, Option.some.injEq] at hc
        simp [hc]
    apply ((Set.finite_singleton none).union ((hS.biUnion hT).image some)).subset
    rintro z0 (⟨rfl, _⟩ | ⟨c, rfl, s, hs, hcs⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨c, Set.mem_biUnion hs hcs.symm, rfl⟩
  have hbe' : moebiusPoint al be be = none := by
    rcases al with _ | a <;> rcases be with _ | b <;> simp_all [moebiusPoint]
  have hal' : moebiusPoint al be al = some 0 := by
    rcases al with _ | a <;> rcases be with _ | b <;> simp_all [moebiusPoint]
  have hnon : none ∈ ovr l al be S := Or.inl ⟨rfl, be, hbe, hbe'⟩
  have h0 : (some 0 : Option k) ∈ ovr l al be S :=
    Or.inr ⟨0, rfl, al, hal, by rw [hal', zero_pow hl.ne_zero]⟩
  obtain ⟨s, hs, hsa, hsb⟩ : ∃ s ∈ S, s ≠ al ∧ s ≠ be := by
    obtain ⟨x, y, w, hx, hy, hw, hxy, hxw, hyw⟩ := (Set.two_lt_ncard_iff hS).mp (by omega)
    by_contra hcon
    push Not at hcon
    have hx' : x = al ∨ x = be := by
      by_cases h : x = al
      · exact Or.inl h
      · exact Or.inr (hcon x hx h)
    have hy' : y = al ∨ y = be := by
      by_cases h : y = al
      · exact Or.inl h
      · exact Or.inr (hcon y hy h)
    have hw' : w = al ∨ w = be := by
      by_cases h : w = al
      · exact Or.inl h
      · exact Or.inr (hcon w hw h)
    rcases hx' with h1 | h1 <;> rcases hy' with h2 | h2 <;> rcases hw' with h4 | h4 <;>
      first
      | exact hxy (h1.trans h2.symm)
      | exact hxw (h1.trans h4.symm)
      | exact hyw (h2.trans h4.symm)
  have hd : ∃ d : k, d ≠ 0 ∧ moebiusPoint al be s = some d := by
    rcases al with _ | a <;> rcases be with _ | b <;> rcases s with _ | c <;> simp_all [moebiusPoint, sub_eq_zero]
  obtain ⟨d, hd0, hsd⟩ := hd
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq d hl0
  have hcm : (some c : Option k) ∈ ovr l al be S := Or.inr ⟨c, rfl, s, hs, by rw [hsd, hc]⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero] at hc
    exact hd0 hc.symm
  refine ⟨hfin, hnon, ?_⟩
  have := (Set.two_lt_ncard_iff hfin).mpr
    ⟨none, some 0, some c, hnon, h0, hcm, by simp, by simp, by simpa using hc0.symm⟩
  omega

end G
end PadicSections
