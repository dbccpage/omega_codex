import Mathlib

namespace PadicSections
namespace O

theorem sum_eq_sum_filter_castSucc_add_ite_last {G : Type*} [AddCommMonoid G] (n : ℕ) (a : Fin (n + 1) → G)
    (I : Finset (Fin (n + 1))) :
    ∑ j ∈ I, a j = ∑ j ∈ Finset.univ.filter (fun j : Fin n => Fin.castSucc j ∈ I),
      a (Fin.castSucc j) + (if Fin.last n ∈ I then a (Fin.last n) else 0) := by
  classical
  rw [Finset.sum_filter]
  have h1 : ∑ j ∈ I, a j = ∑ j : Fin (n + 1), if j ∈ I then a j else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext j; simp
  rw [h1, Fin.sum_univ_castSucc]

theorem exists_subsums_not_mem_of_finite_fibres {G X : Type*} [AddCommGroup G] (T : Set G) (hT : T.Finite)
    (good : X → Prop) (hgood : ∀ Z : Set X, Z.Finite → ∃ x, x ∉ Z ∧ good x)
    (x₀ : G) (h0 : x₀ ∉ T) :
    ∀ (r : ℕ) (f : Fin r → X → G), (∀ i s, {x | f i x = s}.Finite) →
      ∃ p : Fin r → X, (∀ i, good (p i)) ∧ ∀ I : Finset (Fin (r + 1)), I.Nonempty →
        ∑ j ∈ I, (Fin.cons x₀ (fun i => f i (p i)) : Fin (r + 1) → G) j ∉ T := by
  classical
  intro r
  induction r with
  | zero =>
    intro f _
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    intro I hI
    have hI' : I = {0} := by
      obtain ⟨j, hj⟩ := hI
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro _; exact Fin.eq_zero _
      · intro hx; rw [hx, ← Fin.eq_zero j]; exact hj
    rw [hI', Finset.sum_singleton]
    exact h0
  | succ r ih =>
    intro f hf
    obtain ⟨p₀, hp₀, hI₀⟩ := ih (fun i => f (Fin.castSucc i)) (fun i s => hf _ s)
    set a₀ : Fin (r + 1) → G := Fin.cons x₀ (fun i => f (Fin.castSucc i) (p₀ i)) with ha₀
    set S : Set G := (fun z : G × Finset (Fin (r + 1)) => z.1 - ∑ j ∈ z.2, a₀ j) '' (T ×ˢ Set.univ)
      with hS
    have hSf : S.Finite := (hT.prod Set.finite_univ).image _
    have hZ : (⋃ s ∈ S, {x | f (Fin.last r) x = s}).Finite := hSf.biUnion fun s _ => hf _ s
    obtain ⟨x, hxZ, hxg⟩ := hgood _ hZ
    refine ⟨Fin.snoc (α := fun _ => X) p₀ x, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact hxg
      · simp only [Fin.snoc_castSucc]; exact hp₀ j
    · intro I hI
      set a : Fin (r + 2) → G :=
        Fin.cons x₀ (fun i => f i (Fin.snoc (α := fun _ => X) p₀ x i)) with ha
      have hcs : ∀ j : Fin (r + 1), a (Fin.castSucc j) = a₀ j := by
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [ha, ha₀]
        · rw [← Fin.succ_castSucc]
          simp [ha, ha₀]
      have hlast : a (Fin.last (r + 1)) = f (Fin.last r) x := by
        rw [← Fin.succ_last]; simp [ha]
      change ∑ j ∈ I, a j ∉ T
      rw [sum_eq_sum_filter_castSucc_add_ite_last (r + 1) a I]
      simp only [hcs]
      by_cases hl : Fin.last (r + 1) ∈ I
      · rw [if_pos hl, hlast]
        intro hmem
        apply hxZ
        set J := Finset.univ.filter (fun j : Fin (r + 1) => Fin.castSucc j ∈ I)
        refine Set.mem_biUnion (x := (∑ j ∈ J, a₀ j + f (Fin.last r) x) - ∑ j ∈ J, a₀ j)
          ⟨(_, J), ⟨hmem, Set.mem_univ _⟩, rfl⟩ ?_
        show f (Fin.last r) x = _
        rw [add_sub_cancel_left]
      · rw [if_neg hl, add_zero]
        apply hI₀
        obtain ⟨j, hj⟩ := hI
        have hjl : j ≠ Fin.last (r + 1) := fun h => hl (h ▸ hj)
        refine ⟨j.castPred hjl, ?_⟩
        simp [Fin.castSucc_castPred, hj]

end O
end PadicSections
