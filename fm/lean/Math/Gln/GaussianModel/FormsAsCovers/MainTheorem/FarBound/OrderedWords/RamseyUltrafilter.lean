import Mathlib

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open Filter Function

def placed : List ℚ → Ultrafilter (ℚ → ℕ)
  | [] => pure 0
  | a :: l => (hyperfilter ℕ).bind fun n => (placed l).map (update · a n)

variable {P : (ℚ → ℕ) → Prop} {F : Finset ℚ} {f : ℚ → ℚ}

theorem eventually_cons {a l} : (∀ᶠ p in placed (a :: l), P p) ↔ ∀ᶠ n in hyperfilter ℕ, ∀ᶠ p in placed l, P (update p a n) := .rfl

theorem dependsOn_update (h : DependsOn P F) (a n) : DependsOn (fun p => P (update p a n)) F := fun p q e => h fun i m => by simp [update_apply, e i m]

theorem placed_filter (h : DependsOn P F) (l : List ℚ) : (∀ᶠ p in placed (l.filter (· ∈ F)), P p) ↔ ∀ᶠ p in placed l, P p := by
  induction l generalizing P with
  | nil => rfl
  | cons a l k =>
    by_cases m : a ∈ F
    · simp only [List.filter_cons, m, decide_true, ite_true, eventually_cons, k (dependsOn_update h a _)]
    · have (p) (n) : P (update p a n) = P p := h fun i c => update_of_ne (ne_of_mem_of_not_mem c m) ..
      simp [m, eventually_cons, this, k h]

theorem placed_map (h : DependsOn P F) (inj : Set.InjOn f F) (l : List ℚ) (sub : ∀ a ∈ l, a ∈ F) : (∀ᶠ p in placed (l.map f), P (p ∘ f)) ↔ ∀ᶠ p in placed l, P p := by
  induction l generalizing P with
  | nil => rfl
  | cons a l k =>
    rw [List.forall_mem_cons] at sub
    have (p : ℚ → ℕ) (n) : P (update p (f a) n ∘ f) = P (update (p ∘ f) a n) := h fun i m => by simp [update_apply, inj.eq_iff m sub.1]
    simp only [List.map_cons, eventually_cons, this, k (dependsOn_update h a _) sub.2]

def spread : Ultrafilter (ℚ → ℕ) := (Ultrafilter.of atTop).bind fun E : Finset ℚ => placed E.sort

theorem eventually_spread (h : DependsOn P F) {l : List ℚ} (sorted : l.Pairwise (· < ·)) (same : ∀ a, a ∈ l ↔ a ∈ F) : (∀ᶠ p in spread, P p) ↔ ∀ᶠ p in placed l, P p := by
  refine (eventually_congr (f := (Ultrafilter.of (atTop : Filter (Finset ℚ))).toFilter) (p := fun E => ∀ᶠ p in placed E.sort, P p) ?_).trans eventually_const
  filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop F)] with E (sub : F ⊆ E)
  rw [← placed_filter h, (E.sortedLT_sort.pairwise.filter _).eq_of_mem_iff sorted fun a => by simpa [same] using @sub a]

theorem spread_lt {a b : ℚ} (h : a < b) : ∀ᶠ p : ℚ → ℕ in spread, p a < p b := by
  rw [eventually_spread (F := {a, b}) (l := [a, b]) (fun p q e => by simp [e]) (by simpa) (by simp)]
  simp only [eventually_cons, update_self, update_of_ne h.ne']
  exact .of_forall fun n => Nat.hyperfilter_le_atTop (eventually_gt_atTop n)

theorem map_spread {β : Type*} {g : (ℚ → ℕ) → β} (h : DependsOn g F) (mono : StrictMonoOn f F) : map (fun p : ℚ → ℕ => g (p ∘ f)) spread = map g spread := by
  ext s
  have d : DependsOn (g · ∈ s) F := fun p q e => by simp only [h e]
  refine (eventually_spread (F := F.image f) (l := F.sort.map f) (P := fun p => g (p ∘ f) ∈ s) (fun p q e => d fun i m => e _ (Finset.mem_image_of_mem f m)) ?_ (by simp)).trans
    ((placed_map d mono.injOn _ (by simp)).trans (eventually_spread d F.sortedLT_sort.pairwise (by simp)).symm)
  exact List.pairwise_map.2 (F.sortedLT_sort.pairwise.imp_of_mem fun a b => mono (by simpa using a) (by simpa using b))

end FormsAsCovers.Summit.Far.Orders
