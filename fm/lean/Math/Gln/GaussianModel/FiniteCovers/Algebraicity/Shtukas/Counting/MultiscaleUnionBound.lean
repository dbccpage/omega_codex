import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Counting.IndependentCopies
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Counting.Mean
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.Shtuka₂.Count
open FiniteCoverTheory.Flags MeasureTheory Real
open scoped BigOperators

section
variable {L κ : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [Fintype κ] [Nonempty κ]

theorem dil_bar (w : ℝ) (x : κ → GaussianFoundations.Flag L) : ((w : ℝ) • bar x) = bar fun j => ((w : ℝ) • x j : GaussianFoundations.Flag _) :=
  map_bar₂ (f := fun x (_ : GaussianFoundations.Flag L) => ((w : ℝ) • x : GaussianFoundations.Flag _)) (by fun_prop) (fun _ _ _ _ => dil_chord w _ _) x x

theorem bar_perm (e : κ ≃ κ) (x : κ → GaussianFoundations.Flag L) : bar x = bar fun j => x (e j) := by
  have a := le_pair_bar (fun j => x (e j)) (bar x)
  have b := le_pair_bar x (bar fun j => x (e j))
  rw [e.sum_comp fun j => GaussianFoundations.Flag.pair (x j) _, ← size_bar_sq, GaussianFoundations.Flag.pair_comm] at a
  rw [← e.sum_comp, ← size_bar_sq fun j => x (e j)] at b
  exact dist_eq_zero.1 ((sq_nonpos_iff _).1 (by linarith [pair_eq (bar x) (bar fun j => x (e j))]))

end

section
variable {N S : System} {α : Type} [Fintype α] {μ : α → ℝ} {Λ : ℝ → Rule N S α} {Ψ : Rule N S α}
  {Ω : Type} [Finite Ω] [Nonempty Ω]

def blend (Λ : ℝ → Rule N S α) {m : ℕ} (s : Fin (m + 1) → ℝ) : Rule N S α := fun Ω C => bar fun j => Λ (s j) Ω C

theorem IsFlow.blend (h : IsFlow μ Λ) (hS : S.Exact) {m : ℕ} {s : Fin (m + 1) → ℝ} (one : ∀ j, 1 ≤ s j) :
    IsMean μ (blend Λ s) := .bar hS fun j => h.mean (one_pos.trans_le (one j))

theorem IsFlow.near (h : IsFlow μ Λ) {M : ℝ} (hM : 0 ≤ M) {C : α → N.Flag Ω} (c : ∀ a, (C a ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M))) {σ τ : ℝ}
    (le : σ ≤ τ) : Near ((τ - σ) * M) (Λ (exp σ) Ω C) (Λ (exp τ) Ω C) := by
  have w0 := exp_pos (σ - τ)
  have w1 : exp (σ - τ) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have e := h.dil_eq C (exp_pos τ) w0
  rw [← exp_add, sub_add_cancel] at e
  have m := h.mean (exp_pos τ)
  obtain ⟨a, b⟩ := dil_between ((h.mean (exp_pos σ)).inCap c) w0.le w1
  have a' := m.mono fun a => (dil_between (c a) w0.le w1).1
  have b' := m.mono fun a => (dil_between (c a) w0.le w1).2
  rw [m.shift_const] at b'
  rw [e] at a' b'
  refine Near.mono ⟨b.trans (shift_mono _ a'), b'.trans (shift_mono _ a)⟩ ?_
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (σ - τ)]) hM

theorem IsMean.power (h : IsMean μ Ψ) (f : α → ℕ → N.Flag Ω) (k : ℕ) :
    Ψ _ (fun a => power N (f a) k) = power S (fun j => Ψ Ω fun a => f a j) k := by
  induction k with
  | zero => exact h.zero _
  | succ k ih => exact (h.oplus _ _).trans (congrArg (S.oplus · _) ih)

end

theorem exists_scales {M w₀ η : ℝ} (hM : 0 < M) (hw : 0 < w₀) (hη : 0 < η) :
    ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, 1 ≤ s j) ∧ ∀ {N S : System} {α : Type} [Fintype α] {μ : α → ℝ}
      {Λ : ℝ → Rule N S α} {Ω : Type} [Finite Ω] [Nonempty Ω] {C : α → N.Flag Ω} {w : ℝ}, IsFlow μ Λ →
      (∀ a, (C a ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M))) → w = 0 ∨ w ∈ Set.Icc w₀ 1 →
      Near η (blend Λ s Ω fun a => ((w : ℝ) • C a)) ((w : ℝ) • blend Λ s Ω C) := by
  obtain ⟨h, h0, hh⟩ : ∃ h > 0, h * M = η / 2 := ⟨η / 2 / M, by positivity, by field_simp⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (-log w₀ / h / h)
  refine ⟨m, fun j => exp (j * h), fun j => one_le_exp (by positivity), ?_⟩
  rintro N S α _ μ Λ Ω _ _ C w f c (rfl | ⟨l, r⟩)
  · simp only [blend, GaussianFoundations.Flag.zero_smul, (f.mean (exp_pos _)).zero, bar_const]
    exact (Near.refl _).mono hη.le
  have w0 := hw.trans_le l
  let Φ (τ : ℝ) := bar fun j : Fin (m + 1) => Λ (exp (τ + j * h)) Ω C
  have lip {σ τ : ℝ} (le : σ ≤ τ) : Near ((τ - σ) * M) (Φ σ) (Φ τ) := by
    simpa using Near.mean (S.total_eq Ω) fun j : Fin (m + 1) => f.near hM.le c (add_le_add_left le (j * h))
  have step (τ : ℝ) : Near (M / (m + 1)) (Φ τ) (Φ (τ + h)) := by
    have e : Φ τ = bar fun j => Λ (exp (τ + finRotate (m + 1) j * h)) Ω C :=
      bar_perm (finRotate _) _
    rw [e]
    refine (Near.mean (S.total_eq Ω) (η := fun j => if j = Fin.last m then M else 0) fun j => ?_).mono
      (by rw [Fintype.expect_eq_sum_div_card]; simp)
    split_ifs with k
    · have b (t : ℝ) := (f.mean (exp_pos t)).inCap c
      exact ⟨le_shift_cap (b _) (b _), le_shift_cap (b _) (b _)⟩
    · rw [coe_finRotate_of_ne_last k, show τ + ((j + 1 : ℕ) : ℝ) * h = τ + h + j * h by push_cast; ring]
      exact .refl _
  have steps (p : ℕ) (τ : ℝ) : Near (p * (M / (m + 1))) (Φ τ) (Φ (τ + p * h)) := by
    induction p with
    | zero => simpa using Near.refl (Φ τ)
    | succ p ih => simpa [add_mul, add_assoc] using ih.trans (step _)
  have e1 : blend Λ (fun j : Fin (m + 1) => exp (j * h)) Ω (fun a => ((w : ℝ) • C a)) = ((w : ℝ) • Φ (log w)) := by
    simp only [blend, f.dil_eq C (exp_pos _) w0, Φ, exp_add, exp_log w0]
    exact (dil_bar w _).symm
  have e2 : blend Λ (fun j : Fin (m + 1) => exp (j * h)) Ω C = Φ 0 := by simp only [blend, Φ, zero_add]
  have n : 0 ≤ -log w / h := div_nonneg (neg_nonneg.2 (log_nonpos w0.le r)) h0.le
  have p1 := Nat.floor_le n
  have p2 := Nat.lt_floor_add_one (-log w / h)
  generalize ⌊-log w / h⌋₊ = p at p1 p2
  have p3 : p * (M / (m + 1)) ≤ h * M := by
    have : (p : ℝ) ≤ m * h := (p1.trans (by gcongr)).trans ((div_le_iff₀ h0).1 hm)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  rw [le_div_iff₀ h0] at p1
  rw [div_lt_iff₀ h0] at p2
  rw [e1, e2]
  exact ((((steps p _).trans (lip (τ := 0) (by linarith))).mono (ζ := η) (by nlinarith)).smul w0.le).mono
    (mul_le_of_le_one_left hη.le r)

def along {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (u : ℝ) (R X : GaussianFoundations.Flag L) : GaussianFoundations.Flag L := (((1 - u : ℝ) • R) + ((u : ℝ) • X))

def Clusters {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {ι : Type} [Fintype ι] (q : ℕ) (ε H : ℝ) (R : GaussianFoundations.Flag L) (X : ι → GaussianFoundations.Flag L) : Prop :=
  ∃ A : ℕ → Finset ι, (∀ i < q, (A i).Nonempty ∧ ∀ x ∈ A i, ∀ y ∈ A i,
      dist (along ((i + 1) / (q + 2)) R (X x)) (along ((i + 1) / (q + 2)) R (X y)) ≤ ε) ∧
    (∑ i ∈ Finset.range q, log (Fintype.card ι / (A i).card)) / (q + 2) ≤ H

theorem level_mem {i q : ℕ} (h : i < q) : ((i + 1) / (q + 2) : ℝ) ∈ Set.Icc 0 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by have := Nat.cast_lt (α := ℝ).2 h; linarith) (by positivity)⟩

theorem dist_along {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {u r : ℝ} (h : u ∈ Set.Icc 0 1) {R R' X X' : GaussianFoundations.Flag L} (a : dist R R' ≤ r)
    (b : dist X X' ≤ r) : dist (along u R X) (along u R' X') ≤ r := by
  refine (dist_coneAdd_le₂ ..).trans ?_
  rw [dist_dil (sub_nonneg.2 h.2), dist_dil h.1]
  nlinarith [h.1, h.2]

end FiniteCoverTheory.Shtuka₂.Count
