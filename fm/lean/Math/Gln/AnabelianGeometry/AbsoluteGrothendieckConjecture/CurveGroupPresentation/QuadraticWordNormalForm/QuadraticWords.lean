import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement

namespace AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂
variable {G : Type} [Group G] {α : Type}

def nf_i (x : α × Bool) : α × Bool := (x.1, !x.2)
def nf_l (e : α → G) (x : α × Bool) : G := cond x.2 (e x.1) (e x.1)⁻¹
def nf_Q (A : Finset α) (W : List (α × Bool)) : Prop := W.Nodup ∧ (∀ x ∈ W, nf_i x ∈ W) ∧ ∀ x ∈ W, x.1 ∈ A

theorem letterInverse_letterInverse (x : α × Bool) : nf_i (nf_i x) = x := by simp [nf_i]
theorem nf_ne (x : α × Bool) : nf_i x ≠ x := by
  obtain ⟨a, b⟩ := x
  cases b <;> simp [nf_i]
theorem letterValue_letterInverse (e : α → G) (x : α × Bool) : nf_l e (nf_i x) = (nf_l e x)⁻¹ := by
  obtain ⟨a, b⟩ := x
  cases b <;> simp [nf_i, nf_l]
theorem nf_ev_nil (e : α → G) : ev e [] = 1 := by simp [ev]
theorem nf_ev_cons (e : α → G) (x : α × Bool) (l : List (α × Bool)) : ev e (x :: l) = nf_l e x * ev e l := by
  simp [ev, nf_l]
theorem nf_ev_app (e : α → G) (l l' : List (α × Bool)) : ev e (l ++ l') = ev e l * ev e l' := by
  simp [ev]
theorem nf_l_mem (e : α → G) (x : α × Bool) (K : Subgroup G) : nf_l e x ∈ K ↔ e x.1 ∈ K := by
  obtain ⟨a, b⟩ := x
  cases b <;> simp [nf_l]
theorem nf_le (e : α → G) (A : Finset α) (K : Subgroup G) :
    Subgroup.closure (e '' (A : Set α)) ≤ K ↔ ∀ a ∈ A, e a ∈ K := by
  rw [Subgroup.closure_le, Set.image_subset_iff]
  rfl
theorem nf_ev_mem (e : α → G) (A : Finset α) (l : List (α × Bool)) (h : ∀ x ∈ l, x.1 ∈ A) :
    ev e l ∈ Subgroup.closure (e '' (A : Set α)) := by
  induction l with
  | nil => rw [nf_ev_nil]; exact Subgroup.one_mem _
  | cons x l ih =>
    rw [nf_ev_cons]
    rw [List.forall_mem_cons] at h
    exact Subgroup.mul_mem _ ((nf_l_mem _ _ _).2 ((nf_le e A _).1 le_rfl _ h.1)) (ih h.2)
theorem nf_le_erase [DecidableEq α] (e : α → G) (A : Finset α) (x : α × Bool) (h : x.1 ∈ A) (K : Subgroup G) :
    Subgroup.closure (e '' (A : Set α)) ≤ K ↔
      Subgroup.closure (e '' (A.erase x.1 : Finset α)) ≤ K ∧ nf_l e x ∈ K := by
  rw [nf_le, nf_le, nf_l_mem]
  refine ⟨fun k => ⟨fun a ha => k a (Finset.mem_of_mem_erase ha), k _ h⟩, fun k a ha => ?_⟩
  by_cases e1 : a = x.1
  · exact e1 ▸ k.2
  · exact k.1 a (Finset.mem_erase.2 ⟨e1, ha⟩)

theorem nf_Q_erase [DecidableEq α] {A : Finset α} {W W' : List (α × Bool)} {x : α × Bool} (h : nf_Q A W)
    (hp : W.Perm (x :: nf_i x :: W')) : x.1 ∈ A ∧ nf_Q (A.erase x.1) W' := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [hp.nodup_iff, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at h1
  simp only [hp.mem_iff, List.mem_cons] at h2 h3
  obtain ⟨⟨-, k1⟩, k2, k3⟩ := h1
  refine ⟨h3 x (.inl rfl), k3, fun y hy => ?_, fun y hy => Finset.mem_erase.2 ⟨fun e1 => ?_, h3 y (.inr (.inr hy))⟩⟩
  · rcases h2 y (.inr (.inr hy)) with e1 | e1 | e1
    · exact absurd hy (by rw [← letterInverse_letterInverse y, e1]; exact k2)
    · exact absurd hy (by rw [← letterInverse_letterInverse y, e1, letterInverse_letterInverse]; exact k1)
    · exact e1
  · obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    obtain rfl : a' = a := e1
    cases b <;> cases b' <;> simp_all [nf_i]

theorem nf_shape {W : List (α × Bool)} (h1 : W.Nodup) (h2 : ∀ x ∈ W, nf_i x ∈ W) (n : ℕ) :
    ∀ (S Q T : List (α × Bool)) (a : α × Bool), Q.length < n → W = S ++ a :: (Q ++ nf_i a :: T) →
    (∃ (P T : List (α × Bool)) (a : α × Bool), W = P ++ a :: nf_i a :: T) ∨
    ∃ (S P Q T U : List (α × Bool)) (a b : α × Bool),
      W = S ++ a :: (P ++ b :: (Q ++ nf_i a :: (T ++ nf_i b :: U))) := by
  induction n with
  | zero => intro S Q T a h; omega
  | succ n ih =>
    intro S Q T a hl hW
    cases Q with
    | nil => exact .inl ⟨S, T, a, hW⟩
    | cons b Q =>
      have hb := h2 b (by simp [hW])
      have hn := h1
      rw [hW] at hb hn
      simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | hb | (hb | hb) | hb | hb
      · obtain ⟨S1, S2, rfl⟩ := List.append_of_mem hb
        exact .inr ⟨S1, S2, [], Q, T, nf_i b, a, by simp [hW, letterInverse_letterInverse]⟩
      · subst hb
        simp [letterInverse_letterInverse, List.nodup_append] at hn
      · exact absurd hb (nf_ne b)
      · obtain ⟨Q1, Q2, rfl⟩ := List.append_of_mem hb
        exact ih (S ++ [a]) Q1 (Q2 ++ nf_i a :: T) b (by simp at hl; omega) (by simp [hW])
      · obtain rfl : b = a := by rw [← letterInverse_letterInverse b, hb, letterInverse_letterInverse]
        simp [List.nodup_append] at hn
      · obtain ⟨T1, T2, rfl⟩ := List.append_of_mem hb
        exact .inr ⟨S, [], Q, T1, T2, a, b, by simp [hW]⟩

end AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂
