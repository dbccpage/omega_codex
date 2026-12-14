import Init
namespace Erasure
variable {M : Type}
def best (ok : M → Bool) (price : M → Nat) : List M → Option M
  | [] => none
  | m :: ms =>
    let tail := best ok price ms
    if ok m then
      match tail with
      | none => some m
      | some b => if price m ≤ price b then some m else some b
    else tail
def Spec (ok : M → Bool) (price : M → Nat) (ms : List M) : Option M → Prop
  | none => ∀ m ∈ ms, ok m ≠ true
  | some b => b ∈ ms ∧ ok b = true ∧ ∀ m ∈ ms, ok m = true → price b ≤ price m
theorem optimal (ok : M → Bool) (price : M → Nat) (ms : List M) :
    Spec ok price ms (best ok price ms) := by
  induction ms with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons m ms ih =>
    rw [best]
    cases ht : best ok price ms with
    | none =>
      rw [ht] at ih
      change ∀ x ∈ ms, ok x ≠ true at ih
      by_cases hm : ok m = true
      · simp only [hm, ite_true]
        refine ⟨List.mem_cons_self ..,hm,?_⟩
        intro x hx good
        rcases List.mem_cons.mp hx with rfl | h
        · exact Nat.le_refl _
        · exact False.elim (ih x h good)
      · simp only [hm]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact hm
        · exact ih x h
    | some b =>
      rw [ht] at ih
      obtain ⟨mem,legal,low⟩ := ih
      have tail : price b ≤ price m ∨ ok m ≠ true →
          Spec ok price (m :: ms) (some b) := by
        intro h
        refine ⟨List.mem_cons_of_mem _ mem,legal,?_⟩
        intro x hx good
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h.resolve_right (fun hn => hn good)
        · exact low x hx good
      by_cases hm : ok m = true
      · simp only [hm, ite_true]
        split
        · rename_i le
          refine ⟨List.mem_cons_self ..,hm,?_⟩
          intro x hx good
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Nat.le_refl _
          · exact Nat.le_trans le (low x hx good)
        · rename_i gt
          exact tail (.inl (by omega))
      · simp only [hm]
        exact tail (.inr hm)
theorem refused {ok : M → Bool} {price : M → Nat} {ms : List M}
    (full : ∀ m, m ∈ ms) (h : best ok price ms = none) : ∀ m, ok m ≠ true := by
  have cert := optimal ok price ms
  rw [h] at cert
  exact fun m => cert m (full m)
structure Machine (S G M : Type) where
  run : S → M → S
  enabled : S → M → Prop
  retain : S → S → Prop
  goal : G → S → Prop
variable {S G : Type} (D : Machine S G M)
structure Step (s t : S) (g : G) (m : M) : Prop where
  blocked : ¬ D.goal g s
  permitted : D.enabled s m
  result : t = D.run s m
  retained : D.retain s t
  solved : D.goal g t
theorem changed {s t : S} {g : G} {m : M} (h : Step D s t g m) : s ≠ t :=
  fun eq => h.blocked (eq.symm ▸ h.solved)
inductive History : S → List (G × M) → S → Prop where
  | stop (s : S) : History s [] s
  | next {s t u : S} {g : G} {m : M} {ms : List (G × M)} :
      Step D s t g m → History t ms u → History s ((g,m)::ms) u
def permanent (neg : S → Prop) (s : S) :=
  neg s ∧ ∀ ms t, History D s ms t → neg t
theorem persistent (neg : S → Prop)
    (kept : ∀ s t g m, Step D s t g m → neg s → neg t)
    {s : S} (h : neg s) : permanent D neg s := by
  refine ⟨h,?_⟩
  intro ms t trace
  induction trace with
  | stop => exact h
  | next step _ ih => exact ih (kept _ _ _ _ step h)
end Erasure
