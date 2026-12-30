import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
open Polynomial

section Val
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

theorem valuation_eval_prod_X_sub_C_lt (x z : L) (hx : v x < v z) (s : Multiset L) (hs : ∀ r ∈ s, v r < v z) :
    0 < v ((s.map fun r => X - C r).prod.eval z) ∧
    v ((s.map fun r => X - C r).prod.eval x) ≤ v ((s.map fun r => X - C r).prod.eval z) ∧
    (s ≠ 0 → v ((s.map fun r => X - C r).prod.eval x) < v ((s.map fun r => X - C r).prod.eval z)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨h0, h1, -⟩ := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have ha := hs a (Multiset.mem_cons_self _ _)
    have e1 : v (z - a) = v z := v.map_sub_eq_of_lt_left ha
    have e2 : v (x - a) < v z := v.map_sub_lt hx ha
    have hz : 0 < v z := lt_of_le_of_lt zero_le ha
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, map_mul, e1]
    have h : v (x - a) * v ((s.map fun r => X - C r).prod.eval x) <
        v z * v ((s.map fun r => X - C r).prod.eval z) :=
      lt_of_le_of_lt (mul_le_mul' le_rfl h1) (mul_lt_mul_of_pos_right e2 h0)
    exact ⟨mul_pos hz h0, h.le, fun _ => h⟩

theorem valuation_X_mul_derivative_sub_lt (x : L) (s : Multiset L) (hs : ∀ r ∈ s, v r < v x) :
    v (x * (derivative (s.map fun r => X - C r).prod).eval x -
      (s.card : L) * (s.map fun r => X - C r).prod.eval x) < v ((s.map fun r => X - C r).prod.eval x) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have ha := hs a (Multiset.mem_cons_self _ _)
    have e1 : v (x - a) = v x := v.map_sub_eq_of_lt_left ha
    have hz : 0 < v x := lt_of_le_of_lt zero_le ha
    have h0 := lt_of_le_of_lt zero_le h1
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    generalize (s.map fun r => X - C r).prod = q at *
    have e : x * (derivative ((X - C a) * q)).eval x - ((s.card + 1 : ℕ) : L) * ((X - C a) * q).eval x =
        (x - a) * (x * (derivative q).eval x - (s.card : L) * q.eval x) + a * q.eval x := by
      simp [derivative_mul]; ring
    rw [e]
    simp only [eval_mul, eval_sub, eval_X, eval_C, map_mul]
    apply v.map_add_lt
    · rw [map_mul, e1]; exact mul_lt_mul_of_pos_left h1 hz
    · rw [map_mul, e1]; exact mul_lt_mul_of_pos_right ha h0

theorem valuation_critical_point_lt (hv : ∀ n : ℕ, n ≠ 0 → v n = 1) (x z : L) (s : Multiset L) (h0 : s ≠ 0)
    (hs : ∀ r ∈ s, v r < v z) (hx : (derivative (s.map fun r => X - C r).prod).eval x = 0) : v x < v z := by
  by_contra h
  have := valuation_X_mul_derivative_sub_lt v x s fun r hr => (hs r hr).trans_le (not_lt.1 h)
  rw [hx, mul_zero, zero_sub, v.map_neg, map_mul, hv _ (by simpa using h0), one_mul] at this
  exact lt_irrefl _ this
end Val

section Alg
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem natDegree_minpoly_aeval_le [Algebra.IsAlgebraic k L] (c : L) (f : k[X]) :
    (minpoly k (aeval c f)).natDegree ≤ (minpoly k c).natDegree := by
  have hc : IsIntegral k c := Algebra.IsIntegral.isIntegral c
  haveI := IntermediateField.adjoin.finiteDimensional hc
  rw [← IntermediateField.adjoin.finrank hc]
  have e : aeval c f = algebraMap (IntermediateField.adjoin k {c}) L
      (aeval (IntermediateField.AdjoinSimple.gen k c) f) := by
    rw [← aeval_algebraMap_apply]; rfl
  rw [e, minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin k {c}) L).injective]
  exact minpoly.natDegree_le _

theorem exists_minpoly_eq_prod_conjugates [IsAlgClosure k L] (c : L) : ∃ s : Multiset L, s ≠ 0 ∧
    (minpoly k c).map (algebraMap k L) = (s.map fun r => X - C r).prod ∧
    ∀ r ∈ s, ∃ σ : L ≃ₐ[k] L, σ c = r := by
  haveI := IsAlgClosure.isAlgClosed k (K := L)
  have hc : IsIntegral k c := Algebra.IsIntegral.isIntegral c
  have hm := (minpoly.monic hc).map (algebraMap k L)
  refine ⟨((minpoly k c).map (algebraMap k L)).roots, ?_, ?_, ?_⟩
  · intro h
    have : c ∈ ((minpoly k c).map (algebraMap k L)).roots := by
      rw [mem_roots hm.ne_zero, IsRoot, eval_map_algebraMap]; exact minpoly.aeval k c
    simp [h] at this
  · exact (IsAlgClosed.splits _).eq_prod_roots_of_monic hm
  · intro r hr
    rw [mem_roots hm.ne_zero, IsRoot, eval_map_algebraMap] at hr
    have h : IsConjRoot k c r := isConjRoot_of_aeval_eq_zero hc hr
    exact h.symm.exists_algEquiv
end Alg

section Main
variable {k L Γ : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [IsAlgClosure k L]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

def ConclusionForLargePoint (Z : Finset L) (z : k) : Prop :=
  ∃ (F : k[X]) (Z' : Finset k), F.Monic ∧ 0 < F.natDegree ∧ F.eval z ∉ Z' ∧
    ∀ c : L, c ∈ Z ∨ aeval c (derivative F) = 0 → ∃ ζ ∈ Z', aeval c F = algebraMap k L ζ

theorem conclusionForLargePoint_of_natDegree_le_one (Z : Finset L) (z : k) (hZ : ∀ c ∈ Z, v c < v (algebraMap k L z))
    (hd : ∀ c ∈ Z, (minpoly k c).natDegree ≤ 1) : ConclusionForLargePoint Z z := by
  refine ⟨X, Z.preimage (algebraMap k L) (algebraMap k L).injective.injOn, monic_X, by simp, ?_, ?_⟩
  · intro h
    rw [Finset.mem_preimage, eval_X] at h
    exact lt_irrefl _ (hZ _ h)
  · rintro c (hc | hc)
    · have h1 : (minpoly k c).natDegree = 1 :=
        le_antisymm (hd c hc) (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral c))
      obtain ⟨ζ, rfl⟩ := minpoly.natDegree_eq_one_iff.1 h1
      exact ⟨ζ, Finset.mem_preimage.2 hc, by simp⟩
    · simp at hc

theorem conclusionForLargePoint_of_aeval (Z Z₁ : Finset L) (z : k) (f : k[X]) (hm : f.Monic) (hp : 0 < f.natDegree)
    (h : ∀ c : L, c ∈ Z ∨ aeval c (derivative f) = 0 → aeval c f ∈ Z₁) (H : ConclusionForLargePoint Z₁ (f.eval z)) :
    ConclusionForLargePoint Z z := by
  obtain ⟨F, Z', h1, h2, h3, h4⟩ := H
  refine ⟨F.comp f, Z', h1.comp hm hp.ne', ?_, by rwa [eval_comp], ?_⟩
  · rw [natDegree_comp]; exact Nat.mul_pos h2 hp
  · intro c hc
    rw [aeval_comp]
    apply h4
    rcases hc with hc | hc
    · exact Or.inl (h c (Or.inl hc))
    · rw [derivative_comp, map_mul, aeval_comp, mul_eq_zero] at hc
      rcases hc with hc | hc
      · exact Or.inl (h c (Or.inr hc))
      · exact Or.inr hc

theorem conclusionForLargePoint_of_natDegree_le_succ (hv : ∀ n : ℕ, n ≠ 0 → v n = 1) (d : ℕ) : ∀ (Z : Finset L) (z : k),
    (∀ c ∈ Z, ∀ σ : L ≃ₐ[k] L, v (σ c) < v (algebraMap k L z)) →
    (∀ c ∈ Z, (minpoly k c).natDegree ≤ d + 1) → ConclusionForLargePoint Z z := by
  classical
  induction d with
  | zero => exact fun Z z hZ hd => conclusionForLargePoint_of_natDegree_le_one v Z z (fun c hc => hZ c hc AlgEquiv.refl) hd
  | succ d ih =>
    intro Z z hZ hd
    generalize hm : (Z.filter fun c => (minpoly k c).natDegree = d + 2).card = m
    induction m using Nat.strong_induction_on generalizing Z z with
    | _ m ihm =>
    by_cases hex : ∃ c ∈ Z, (minpoly k c).natDegree = d + 2
    swap
    · refine ih Z z hZ fun c hc => ?_
      have := hd c hc
      have : (minpoly k c).natDegree ≠ d + 2 := fun h => hex ⟨c, hc, h⟩
      omega
    obtain ⟨a, ha, hda⟩ := hex
    obtain ⟨s, hs0, hs, hσ⟩ := exists_minpoly_eq_prod_conjugates (k := k) a
    have hsz : ∀ r ∈ s, v r < v (algebraMap k L z) := fun r hr => by
      obtain ⟨σ, rfl⟩ := hσ r hr
      exact hZ a ha σ
    have hafil : a ∈ Z.filter fun c => (minpoly k c).natDegree = d + 2 := Finset.mem_filter.2 ⟨ha, hda⟩
    have hfa := minpoly.aeval k a
    have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := k) a)
    generalize minpoly k a = f at hda hs hfa hmon
    have hnd : (derivative f).natDegree = d + 1 := by rw [natDegree_derivative, hda]; rfl
    have hf0 : derivative f ≠ 0 := fun h => by simp [h] at hnd
    have hR : ∀ c : L, c ∈ ((derivative f).aroots L).toFinset ↔ aeval c (derivative f) = 0 := fun c => by
      simp [mem_aroots, hf0]
    have hRd : ∀ c : L, aeval c (derivative f) = 0 → (minpoly k c).natDegree ≤ d + 1 := fun c hc =>
      hnd ▸ natDegree_le_of_dvd (minpoly.dvd k c hc) hf0
    refine conclusionForLargePoint_of_aeval Z ((Z ∪ ((derivative f).aroots L).toFinset).image fun c => aeval c f) z f hmon
      (by omega) (fun c hc => Finset.mem_image_of_mem _ (by rwa [Finset.mem_union, hR])) ?_
    refine ihm _ ?_ _ _ ?_ ?_ rfl
    · rw [← hm]
      have hsub : (((Z ∪ ((derivative f).aroots L).toFinset).image fun c => aeval c f).filter
          fun c => (minpoly k c).natDegree = d + 2) ⊆
          ((Z.filter fun c => (minpoly k c).natDegree = d + 2).erase a).image fun c => aeval c f := by
        intro y hy
        obtain ⟨hy, hdy⟩ := Finset.mem_filter.1 hy
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
        have h1 := natDegree_minpoly_aeval_le c f
        refine Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨?_, ?_⟩)
        · rintro rfl
          rw [hfa, minpoly.zero, natDegree_X] at hdy
          omega
        · rw [Finset.mem_union, hR] at hc
          rcases hc with hc | hc
          · have := hd c hc
            exact Finset.mem_filter.2 ⟨hc, by omega⟩
          · have := hRd c hc
            omega
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_lt
        (Finset.card_erase_lt_of_mem hafil)
    · intro y hy σ
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
      have hx : v (σ c) < v (algebraMap k L z) := by
        rw [Finset.mem_union, hR] at hc
        rcases hc with hc | hc
        · exact hZ c hc σ
        · refine valuation_critical_point_lt v hv _ _ s hs0 hsz ?_
          rw [← hs, derivative_map, eval_map_algebraMap, aeval_algHom_apply, hc, map_zero]
      have := (valuation_eval_prod_X_sub_C_lt v _ _ hx s hsz).2.2 hs0
      rwa [← hs, eval_map_algebraMap, eval_map_algebraMap, aeval_algHom_apply,
        aeval_algebraMap_apply_eq_algebraMap_eval] at this
    · intro y hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
      refine (natDegree_minpoly_aeval_le c f).trans ?_
      rw [Finset.mem_union, hR] at hc
      rcases hc with hc | hc
      · exact hd c hc
      · exact (hRd c hc).trans (Nat.le_succ _)
end Main

theorem firstEndomorphismFact_holds : B1 := by
  intro k L _ _ _ _ _ Γ _ v hv Z z hc hZ
  exact conclusionForLargePoint_of_natDegree_le_succ v hv (Z.sup fun c => (minpoly k c).natDegree) Z z
    (fun c h σ => hZ _ (hc c h _ (isConjRoot_of_algEquiv c σ)))
    fun c h => (Finset.le_sup (f := fun c => (minpoly k c).natDegree) h).trans (Nat.le_succ _)

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
