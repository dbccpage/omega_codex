import Gln.GaussianModel.AllRanks.CountingFunctions.Sizes
import Gln.GaussianModel.AllRanks.CountingFunctions.Entropy

noncomputable section

namespace Grand.Count

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Real

variable {Ω : Lin} [Tensor Ω] {k G : SubField Ω} {N X Y : Sys Ω} {ν ν' ε ε' q t d : ℝ}

def HasRelations (G : SubField Ω) (X : Sys Ω) (ν ε : ℝ) : Prop :=
  ∃ K : Sys Ω, K.IsSub G X ∧ X.size - K.size ≤ ν * X.rank ∧ K.rank ≤ ε * X.rank

theorem HasRelations.mono (h : HasRelations G X ν ε) (l : ν ≤ ν') (l' : ε ≤ ε') : HasRelations G X ν' ε' :=
  have := X.rank_nonneg
  h.imp fun _ h => ⟨h.1, h.2.1.trans (by gcongr), h.2.2.trans (by gcongr)⟩

theorem hasRelations_top {A : Ω.Sub Unit} :
    HasRelations G (sys ⊤ A) ν ε ↔ ∃ C, G C ∧ 1 - rk C ≤ ν * (1 - rk A) ∧ exc C A ≤ ε * (1 - rk A) := by
  simp [HasRelations, Sys.isSub_sys_iff, excess_of_ge₂ (le_top (a := A))]

theorem HasRelations.ent_le [Complete Ω] (h : HasRelations k X ν ε) (x : X.Over k ⊤) (l : 1 ≤ ν) :
    ent k X ≤ 1 + log ν + ε * log (X.size / X.rank) := by
  obtain ⟨K, s, a, b⟩ := h
  refine (Varieties.Printed.Counting.eq_14_4 x s (div_mul_cancel₀ K.rank x.pos.ne').symm l a).trans ?_
  have := log_nonneg ((one_le_div x.pos).2 X.rank_le_size)
  gcongr; rwa [div_le_iff₀ x.pos]

namespace Scaling

variable (φ : Scaling k)

def run (N : Sys Ω) (q : ℝ) (a : ℕ) : Sys Ω := ∏ i ∈ range a, φ.flow (q ^ i) N

def Grows (C : ℝ) (N : Sys Ω) : Prop := ∃ b, ∀ {α : Type} (s : Finset α) (t : α → ℝ) (D : ℝ), 1 ≤ D → #s ≤ D →
  (∀ i ∈ s, t i ∈ Set.Icc D⁻¹ D) → ent k (∏ i ∈ s, φ.flow (t i) N) ≤ C * log D + b

def DimLe (d : ℝ) : Prop := ∀ N : Sys Ω, N.Over k ⊤ → ∀ q > 1, ∀ ε > 0, ∃ᶠ a : ℕ in atTop, ent k (φ.run N q a) ≤ (d * log q + ε) * a

def DimOver (G : SubField Ω) (N : Sys Ω) (q d : ℝ) : Prop :=
  ∀ ε > 0, ∃ᶠ a : ℕ in atTop, HasRelations G (φ.run N q a) (exp ((d * log q + ε) * a)) ε

@[simp] theorem run_zero (N : Sys Ω) (q : ℝ) : φ.run N q 0 = 1 := prod_range_zero _

theorem run_succ (N : Sys Ω) (q : ℝ) (a : ℕ) : φ.run N q (a + 1) = φ.run N q a * φ.flow (q ^ a) N := prod_range_succ ..

theorem over_run (x : N.Over k ⊤) (q : ℝ) (a : ℕ) : (φ.run N q a).Over k ⊤ := .prod fun _ _ => φ.over_flow _ x

@[simp] theorem rank_prod_flow {α : Type*} (s : Finset α) (t : α → ℝ) (N : Sys Ω) : (∏ i ∈ s, φ.flow (t i) N).rank = N.rank ^ #s := by
  induction s using Finset.cons_induction <;> simp_all [pow_succ']

@[simp] theorem size_prod_flow {α : Type*} (s : Finset α) (t : α → ℝ) (N : Sys Ω) : (∏ i ∈ s, φ.flow (t i) N).size = N.size ^ #s := by
  induction s using Finset.cons_induction <;> simp_all [pow_succ']

@[simp] theorem rank_run (N : Sys Ω) (q : ℝ) (a : ℕ) : (φ.run N q a).rank = N.rank ^ a := by simp [run]

@[simp] theorem size_run (N : Sys Ω) (q : ℝ) (a : ℕ) : (φ.run N q a).size = N.size ^ a := by simp [run]

theorem run_run (p : 0 < q) (N : Sys Ω) (a j : ℕ) : φ.run (φ.run N q a) (q ^ a) j = φ.run N q (a * j) := by
  induction j with
  | zero => simp
  | succ j h =>
    rw [run_succ, h, mul_add_one, run, run, run, prod_range_add, map_prod]
    congr! 2 with i
    rw [φ.flow_flow (by positivity) (by positivity), pow_add, pow_mul]

variable [Complete Ω] {φ}

theorem dimLe_of_dense (r : k.Rich) (z : 0 ≤ d) {S : Set (Ω.Sub Unit)} (dense : Dense S)
    (h : ∀ A ∈ S, A ≠ ⊤ → ∀ q > 1, φ.DimOver k (sys ⊤ A) q d) : φ.DimLe d := by
  intro N x q q1 ε e
  obtain ⟨_, ⟨A, m, rfl⟩, y, near⟩ := exists_ent_near (p := fun Y => ∃ A ∈ S, sys ⊤ A = Y) r
    (fun A _ => (mem_closure_iff_frequently.1 (dense A)).mono fun B m => ⟨B, m, rfl⟩) x (by positivity : 0 < ε / 3)
  have far := h A m (over_top.1 y) q q1
  generalize sys ⊤ A = Y at *
  have key (a : ℕ) : ∀ M : Sys Ω, M.Over k ⊤ → ent k (M * φ.run N q a) ≤ ent k (M * φ.run Y q a) + ε / 3 * a := by
    induction a with
    | zero => simp
    | succ a ih =>
      intro M m
      have p : 0 < q ^ a := by positivity
      have o := φ.over_flow (q ^ a)⁻¹ (m.mul (φ.over_run y q a))
      have b := (abs_le.1 (near _ o)).1
      rw [← φ.ent_flow (q ^ a) (o.mul x), ← φ.ent_flow (q ^ a) (o.mul y), map_mul (φ.flow (q ^ a)), map_mul (φ.flow (q ^ a)),
        φ.flow_flow p (inv_pos.2 p), mul_inv_cancel₀ p.ne', flow_one] at b
      have c := ih _ (m.mul (φ.over_flow (q ^ a) x))
      rw [mul_right_comm, mul_right_comm M (φ.flow _ _)] at c
      simp only [run_succ, ← mul_assoc]; push_cast; linarith
  have R := log_nonneg ((one_le_div y.pos).2 Y.rank_le_size)
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt (by positivity : 0 < ε / 3) (1 + log (Y.size / Y.rank))
  refine (far δ δ0).mp ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 / ε)] with a big rel
  have := log_pos q1
  have b := rel.ent_le (φ.over_run y q a) (one_le_exp (by positivity))
  rw [log_exp, rank_run, size_run, ← div_pow, log_pow] at b
  have c := key a 1 .one
  rw [one_mul, one_mul] at c
  rw [div_le_iff₀ e] at big
  nlinarith [a.cast_nonneg (α := ℝ)]

theorem DimLe.up (h : φ.DimLe d) {H : Sizes k} (e : ∀ h ∈ H, φ.Scales h) {𝒯 : Sys Ω → Prop} (one : 𝒯 1) (mul : ∀ {X Y}, 𝒯 X → 𝒯 Y → 𝒯 (X * Y))
    (flow : ∀ {X}, ∀ t > 0, 𝒯 X → 𝒯 (φ.flow t X)) (m : 𝒯 N) (l : 2 ≤ t) (s : H.Size N t) :
    ∃ O, 𝒯 O ∧ H.Size O 2 ∧ ent k (O * N) ≤ ent k O + d * log t + 1 := by
  have p : 0 < t := by linarith
  let O (j : ℕ) := φ.flow (t ^ j)⁻¹ (φ.run N t j)
  have step (j) : O j * N = φ.flow (t ^ j)⁻¹ (φ.run N t (j + 1)) := by
    rw [run_succ, map_mul, φ.flow_flow (by positivity) (by positivity), inv_mul_cancel₀ (by positivity), flow_one]
  have ok (j) : 𝒯 (O j) ∧ H.Size (O j) 2 := by
    induction j with
    | zero => simpa [O] using ⟨one, Sizes.Size.one.mono zero_le_two⟩
    | succ j ih =>
      rw [show O (j + 1) = φ.flow t⁻¹ (O j * N) by rw [step, φ.flow_flow (by positivity) (by positivity), ← mul_inv, ← pow_succ']]
      exact ⟨flow _ (inv_pos.2 p) (mul ih.1 m), ((ih.2.mul s).flow e (inv_pos.2 p)).mono (by rw [inv_mul_le_iff₀ p]; linarith)⟩
  by_contra! no
  have low (j : ℕ) : ent k (1 : Sys Ω) + (d * log t + 1) * j ≤ ent k (φ.run N t j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := no _ (ok j).1 (ok j).2
      rw [step, φ.ent_flow _ (φ.over_run s.over t _), φ.ent_flow _ (φ.over_run s.over t _)] at this
      push_cast; linarith
  obtain ⟨j, a, b⟩ := ((h N s.over t (by linarith) _ one_half_pos).and_eventually
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (-2 * ent k (1 : Sys Ω)))).exists
  linarith [low j]

end Scaling

end Grand.Count
