import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericSteps

open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection.LinkedLc
variable {A : Type}

variable (A) in
structure Seg where
  ρ : A
  b : ℝ
  k : ℕ
def run (ρ : A) (b : ℝ) (n : ℕ) : Multiset (A × ℝ) := (Multiset.range n).map fun j : ℕ => (ρ, b - j)
def Seg.pts (s : Seg A) : Multiset (A × ℝ) := run s.ρ s.b (s.k + 1)
def Link (s s' : Seg A) : Prop := s.ρ = s'.ρ ∧ ∃ i ≤ s.k, i ≤ s'.k ∧ s'.b + i = s.b + s'.k + 1
def Unlinked (m : Multiset (Seg A)) : Prop := ∀ s ∈ m, ∀ s' ∈ m, ¬ Link s s'
variable {s s' : Seg A} {m m' : Multiset (Seg A)} {ρ : A} {x : ℝ}

theorem mem_pts : (ρ, x) ∈ m.bind Seg.pts ↔ ∃ s ∈ m, s.ρ = ρ ∧ ∃ j ≤ s.k, s.b - j = x := by
  simp only [Multiset.mem_bind, Seg.pts, run, Multiset.mem_map, Multiset.mem_range, Prod.mk.injEq, Nat.lt_succ_iff]
  grind
theorem run_add (b : ℝ) (n l : ℕ) : run ρ b (n + l) = run ρ b n + run ρ (b - n) l := by
  simp [run, Multiset.range_add, sub_sub]
theorem Link.ne (h : Link s s') : s ≠ s' := by
  rintro rfl
  obtain ⟨-, i, a, -, e⟩ := h
  linarith [(Nat.cast_le (α := ℝ)).2 a]
theorem Link.merge (h : Link s s') : ∃ m : Multiset (Seg A), (∀ u ∈ m, u.ρ = s.ρ) ∧ m.bind Seg.pts = s.pts + s'.pts ∧
    ((s.k : ℝ) + 1) ^ 3 + (s'.k + 1) ^ 3 < (m.map fun u => ((u.k : ℝ) + 1) ^ 3).sum := by
  obtain ⟨ρ, b, k⟩ := s
  obtain ⟨ρ', b', k'⟩ := s'
  obtain ⟨rfl, i, a, a', e⟩ : ρ = ρ' ∧ ∃ i ≤ k, i ≤ k' ∧ b' + i = b + k' + 1 := h
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le a'
  have E : run ρ b' (i + l' + 1 + l + 1) + run ρ b i = run ρ b (i + l + 1) + run ρ b' (i + l' + 1) := by
    rw [add_assoc _ l, add_assoc _ l, run_add b' _ (l + 1), run_add b i, show b' - (i + l' + 1 : ℕ) = b - i by push_cast at e ⊢; linarith]
    abel
  have I : (((i + l : ℕ) : ℝ) + 1) ^ 3 + ((i + l' : ℕ) + 1) ^ 3 < ((i + l' + 1 + l : ℕ) + 1) ^ 3 + i ^ 3 := by
    have : (0 : ℝ) < 3 * (l + 1) * (l' + 1) * (2 * i + l + l' + 2) := by positivity
    push_cast
    linarith
  cases i with
  | zero => exact ⟨{⟨ρ, b', 0 + l' + 1 + l⟩}, by simp, by simpa [run, Seg.pts] using E, by simpa using I⟩
  | succ i => exact ⟨{⟨ρ, b', i + 1 + l' + 1 + l⟩, ⟨ρ, b, i⟩}, by simp, by simpa [Seg.pts] using E, by simpa using I⟩
theorem longest (h : Unlinked m) (h' : Unlinked m') (e : m.bind Seg.pts = m'.bind Seg.pts) (a : s ∈ m) (b : ∀ u ∈ m + m', u.k ≤ s.k) : s ∈ m' := by
  have top : (s.ρ, s.b + 1) ∉ m'.bind Seg.pts := fun c => by
    obtain ⟨u, c, d, j, f, g⟩ := mem_pts.1 (e ▸ c)
    have := b u (by simp [c])
    exact h s a u c ⟨d.symm, u.k - j, by omega, by omega, by rw [Nat.cast_sub f]; linarith⟩
  have near l (c : l ≤ s.k) : ∃ u ∈ m', u.ρ = s.ρ ∧ ∃ j ≤ u.k, u.b - j = s.b - l ∧ j ≤ l := by
    obtain ⟨u, c, d, j, f, g⟩ := mem_pts.1 (e ▸ mem_pts.2 ⟨s, a, rfl, l, c, rfl⟩)
    refine ⟨u, c, d, j, f, g, not_lt.1 fun z => top (mem_pts.2 ⟨u, c, d, j - (l + 1), by omega, ?_⟩)⟩
    rw [Nat.cast_sub z]; push_cast; linarith
  have key l (c : l ≤ s.k) : ∃ u ∈ m', u.ρ = s.ρ ∧ u.b = s.b ∧ l ≤ u.k := by
    obtain ⟨u, d, f, j, g, i, z⟩ := near l c
    rcases z.eq_or_lt with rfl | z
    · exact ⟨u, d, f, by linarith, g⟩
    induction l generalizing u j with
    | zero => omega
    | succ l ih =>
      obtain ⟨w, d', f', g', i'⟩ : ∃ u ∈ m', u.ρ = s.ρ ∧ u.b = s.b ∧ l ≤ u.k := by
        obtain ⟨u, d, f, j, g, i, z⟩ := near l (by omega)
        rcases z.eq_or_lt with rfl | y
        · exact ⟨u, d, f, by linarith, g⟩
        exact ih (by omega) u d f j g i z y
      rcases i'.eq_or_lt with rfl | y
      · exact absurd ⟨f.trans f'.symm, j, g, by omega, by push_cast at i; linarith⟩ (h' u d w d')
      exact ⟨w, d', f', g', y⟩
  obtain ⟨⟨_, _, _⟩, c, d, f, g⟩ := key _ le_rfl
  have := le_antisymm g (b _ (by simp [c]))
  cases s
  simp_all
theorem Unlinked.unique (h : Unlinked m) (h' : Unlinked m') (e : m.bind Seg.pts = m'.bind Seg.pts) : m = m' := by
  induction m using Multiset.strongInductionOn generalizing m' with | _ m ih =>
  by_cases z : m + m' = 0
  · simp_all
  obtain ⟨s, a, b⟩ := (m + m').exists_max_image (·.k) z
  obtain ⟨c, c'⟩ : s ∈ m ∧ s ∈ m' := (Multiset.mem_add.1 a).elim (fun a => ⟨a, longest h h' e a b⟩) fun a => ⟨longest h' h e.symm a (add_comm m m' ▸ b), a⟩
  obtain ⟨m, rfl⟩ := Multiset.exists_cons_of_mem c
  obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem c'
  rw [ih m (Multiset.lt_cons_self _ _) (m' := m') (fun u d w f => h u (by simp [d]) w (by simp [f])) (fun u d w f => h' u (by simp [d]) w (by simp [f])) (by simpa using e)]

end GeneralLinearForms.LocalBijection.LinkedLc
