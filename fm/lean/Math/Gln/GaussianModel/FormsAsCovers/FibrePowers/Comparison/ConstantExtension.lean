import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Petridis

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Grand Grand.Count Filter Topology

variable {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete F] {k₀ : SubField F} {k : SubField Ω} {σ : SitedFieldEmbedding F Ω} {Λ L b u v ε ρ : ℝ} {m : Sys F → ℝ → ℝ} {X M V N : Sys F}

variable (k₀ m) in
def Commands (ε ρ : ℝ) (X : Sys F) : Prop := ∀ ⦃B Y b⦄, 0 < (sys ⊤ B).rank → Sys.IsSub k₀ Y (X * sys ⊤ B) → 0 ≤ b →
  m (sys ⊤ B) b ≤ Y.rank / (X * sys ⊤ B).rank * m Y b + 8 * ε * b + (1 + ε) * ρ * (((X * sys ⊤ B).size - Y.size) / (X * sys ⊤ B).rank)

theorem IsReadingFunction.commands (h : IsReadingFunction k₀ m) (x : X.Over k₀ ⊤) (o : M.Over k₀ ⊤) (e0 : 0 < ε) (e1 : ε ≤ 1 / 4) (r0 : 0 < ρ) (u0 : 0 < u) (v0 : 0 < v)
    (full : (1 - ε ^ 2) * u ≤ X.hull k₀ u) (few : m X (2 / ε ^ 4 * (ρ * u)) ≤ (1 + ε ^ 2) * (ρ * u)) (lo : ∀ b ≥ ρ * v, (1 - ε ^ 2) * (ρ * v) ≤ m M b)
    (hi : (X * M).hull k₀ (2 * v) ≤ (X * M).hull k₀ v + ε ^ 4 * v) : Commands k₀ m ε ρ X := by
  have e2 : ε ^ 2 ≤ ε / 4 := by nlinarith
  have a0 : 0 < 2 / ε ^ 4 * (ρ * u) := by positivity
  have err : m X (2 / ε ^ 4 * (ρ * u)) / (2 / ε ^ 4 * (ρ * u)) ≤ ε ^ 4 := by grw [few]; field_simp; linarith
  generalize 2 / ε ^ 4 * (ρ * u) = a at a0 err few
  obtain ⟨N, A, U, c, -, on, oa, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨n, -, pa⟩ := Sys.over_sys.1 x
  have pos : 0 < 1 - 3 * ε ^ 2 := by linarith
  obtain ⟨K, i⟩ := h.exists_best (t := (1 + ε) * ρ) x c on oa a0.le (by positivity)
  obtain ⟨K', i'⟩ := h.exists_best (t := (1 - 3 * ε ^ 2) * ρ) x c on oa a0.le (by positivity)
  have cost {K} (mem : k₀ K) : (1 - ε ^ 2) * u * exc N A ≤ exc N K + u * exc K A := by
    rw [Sys.hull_sys, le_div_iff₀ pa] at full; exact full.trans (rawHull_le u0.le mem)
  have small : exc K' A ≤ 3 / 2 * ε ^ 2 * exc N A := by
    have a := h.mul_sub_le (Λ := 2 * v) i' o a0 (by positivity) v0.le (by linarith)
    have := exc_nonneg K' A
    grw [← lo _ (by nlinarith [mul_pos r0 v0]), hi, err] at a
    refine (div_le_iff₀ pa).1 (le_of_mul_le_mul_left ?_ (show 0 < 2 * ε ^ 2 * ρ * v by positivity))
    linarith [show 0 ≤ ε ^ 6 * ρ * v by positivity]
  have corank : exc N K ≤ 13 / 2 * ε * u * exc N A := by
    refine le_of_mul_le_mul_left ?_ (mul_pos e0 r0)
    linear_combination i.le_whole + i'.min i.mem i.le + (h.mem A a0.le i'.mem).1 + exc N A * few + (1 - 3 * ε ^ 2) * ρ * (cost i'.mem + u * small) +
      3 * ε ^ 2 * ρ * exc_nonneg N K + 15 / 2 * ε ^ 4 * ρ * u * pa.le
  have large : (1 - 7 * ε) * exc N A ≤ exc K A := le_of_mul_le_mul_left (by linear_combination cost i.mem + corank + u * exc N A * (e2 + e0 / 4)) u0
  intro B Y b pb sub zb
  obtain ⟨B, U', c', d, ob, eq⟩ := exists_top_off B c
  simp only [eq, Sys.rank_mul, Sys.rank_sys] at pb sub ⊢
  rw [sys_mul_of_disjoint d on oa (On U').top ob, inf_top_eq] at sub ⊢
  obtain ⟨C, mem, le, rfl⟩ := Sys.isSub_sys_iff.1 sub
  have h₁ := h.sub a0 zb i.mem (k₀.inf mem i.mem) inf_le_right c c' d i.sites oa ob
  have h₂ := i.min (k₀.inf mem i.mem) (inf_le_left.trans le)
  have h₃ := h.le (A ⊔ B) (A ⊔ B) zb (k₀.inf mem i.mem) mem
  have h₄ := (h.mem B zb k₀.top).2
  have h₅ : exc K A * m (sys K A) a / a ≤ exc N A * ε := by
    grw [show exc K A * m (sys K A) a ≤ exc N A * m (sys N A) a by linear_combination i.le_whole + (1 + ε) * ρ * exc_nonneg N K, mul_div_assoc, err]
    gcongr; exact pow_le_of_le_one e0.le (by linarith) (by simp)
  simp only [excess_eq_zero₂.2 inf_le_left, excess_eq_zero₂.2 inf_le_right] at h₃
  have := sub_nonneg.2 (excess_mono₃ i.le (le_refl A))
  simp only [Sys.rank_sys, Sys.size_sys, ← excess_of_ge₂ le]
  field_simp
  linear_combination h₁ + h₂ + h₃ + (exc N A - exc K A) * h₄ + b * exc ⊤ B * (h₅ + large) + (1 + ε) * ρ * excess_inf_le₂ N C K

variable [Complete Ω] {S : Sys Ω} (c : ∀ {ι : Type} [Finite ι] {A : F.Sub ι}, k₀ A → k (σ A)) (r₀ : k₀.Rich) (r : k.Rich) (s : S.Over k ⊤)
  (h : Commands k₀ (fun N => (sysMap σ N * S).hull k) ε ρ X) (x : X.Over k₀ ⊤) (y : V.Over k₀ ⊤) (e0 : 0 ≤ ε) (r0 : 0 ≤ ρ)
include c r₀ r s y

omit r in
theorem exists_whole : ∃ B, (sys ⊤ B).rank = V.rank ∧ (∀ b ≥ 0, (sysMap σ V * S).hull k b ≤ (sysMap σ (sys ⊤ B) * S).hull k b) ∧
    (∀ X : Sys F, X.Over k₀ ⊤ → ∀ Λ ≥ 0, (X * sys ⊤ B).hull k₀ Λ = (X * V).hull k₀ Λ) ∧ ∀ N : Sys F, N.IsSub k₀ V → ∃ N' : Sys F, N'.IsSub k₀ (sys ⊤ B) ∧ N'.rank = N.rank ∧
      ∀ X : Sys F, X.Over k₀ ⊤ → ∀ Λ ≥ 0, (X * N').hull k₀ Λ = (X * N).hull k₀ Λ ∧ (sysMap σ (X * N') * S).hull k Λ = (sysMap σ (X * N) * S).hull k Λ := by
  obtain ⟨M, B, rfl⟩ := V.exists_rep
  obtain ⟨n, -, p⟩ := Sys.over_sys.1 y
  obtain ⟨f, -, i, e⟩ := exists_source_top r₀ n
  refine ⟨f B, by simp [(e B).1], fun b z => ?_, fun X x Λ l => by simp only [mul_comm X, (e B).2 X x Λ l], fun N sub => ?_⟩
  · simp only [Sys.hull_eq_div, Sys.rank_mul, rank_sysMap, Sys.rank_sys, (e B).1]
    refine div_le_div_of_nonneg_right ?_ (mul_pos p s.pos).le
    rw [sysMap_sys, sysMap_sys, ← Sys.unnormalizedHull_mul_congr (A := σ (f B)) (c n) s.source z (by simpa using congrArg (σ ·) (i B))]
    exact Sys.unnormalizedHull_mul_mono z (by simp) le_rfl S
  obtain ⟨C, mem, le, rfl⟩ := Sys.isSub_sys_iff.1 sub
  have same : C ⊓ f B = C ⊓ B := by rw [← inf_eq_left.2 le, inf_assoc, inf_assoc, i]
  refine ⟨_, Sys.isSub_sys mem le_top _, by simp [excess_eq_rank_sub_rank_inf₂, same], fun X x Λ l => ?_⟩
  simp only [mul_comm X, map_mul, sysMap_sys, mul_assoc]
  exact ⟨Sys.hull_mul_congr mem x.source l same, Sys.hull_mul_congr (c mem) (Sys.source_mem_mul (by simpa [sysMap] using c x.source) s.source) l (by simpa using congrArg (σ ·) same)⟩

include h x e0 r0

theorem Commands.hull_le (l : 0 ≤ Λ) : (sysMap σ V * S).hull k (ρ * Λ) ≤ ρ * ((X * V).hull k₀ Λ + 9 * ε * Λ) := by
  obtain ⟨B, rank, le, e, -⟩ := exists_whole c r₀ s y
  have o := x.mul (show (sys ⊤ B).Over k₀ ⊤ from ⟨by simp, trivial, rank ▸ y.pos⟩)
  obtain ⟨K, θ, i, ⟨z, -⟩, share, size, -⟩ := exists_minimiser o l
  have a := h (rank ▸ y.pos) i (mul_nonneg r0 l)
  rw [share, size, mul_div_cancel_right₀ _ o.pos.ne', mul_div_cancel_right₀ _ o.pos.ne'] at a
  have b := Sys.hull_le (Sys.source_mem_mul (X := sysMap σ K) (by simpa [sysMap] using c i.source) s.source) (mul_nonneg r0 l)
  rw [← e X x Λ l]
  linear_combination le _ (mul_nonneg r0 l) + a + θ * b + ε * ρ * o.hull_le l + ε * ρ * Λ * z

theorem Commands.hull_le_sub (sub : N.IsSub k₀ V) (z : 0 ≤ b) (l : 0 < L) : (sysMap σ V * S).hull k b ≤ N.rank / V.rank * (sysMap σ (X * N) * S).hull k b +
    (8 * ε + (X * V).hull k₀ L / L) * b + (1 + ε) * ρ * ((X * V).hull k₀ L - N.rank / V.rank * (X * N).hull k₀ L) := by
  obtain ⟨B, rank, le, e, all⟩ := exists_whole c r₀ s y
  obtain ⟨N', sub', rank', e'⟩ := all N sub
  have o := x.mul (show (sys ⊤ B).Over k₀ ⊤ from ⟨by simp, trivial, rank ▸ y.pos⟩)
  refine (le b z).trans ?_
  rw [← e X x L l.le, ← (e' X x L l.le).1, ← (e' X x b z).2, ← rank, ← rank', ← mul_div_mul_left N'.rank _ x.pos.ne', ← Sys.rank_mul, ← Sys.rank_mul]
  replace sub' := sub'.mul_left x.source
  replace h Y := @h B Y b (rank ▸ y.pos)
  obtain ⟨M, A, eq⟩ := (X * sys ⊤ B).exists_rep
  rw [← eq] at sub' h o ⊢
  obtain ⟨C, mem, le, eq⟩ := Sys.isSub_sys_iff.1 sub'
  obtain ⟨n, -, pos⟩ := Sys.over_sys.1 o
  obtain ⟨R, i⟩ : ∃ R, IsMinimiser k₀ L M A R := ⟨_, isMinimiser n l.le _⟩
  refine (h _ (Sys.isSub_sys (k₀.sup i.mem mem) (sup_le i.le le) A) z).trans ?_
  have m := isReadingFunction_hull c r₀ r s
  have a := m.submodular A z i.mem mem
  have d := Sys.rank_mul_hull (X := sys C A) (Sys.source_mem_sys.2 mem) l.le
  simp only [← eq, Sys.rank_sys, Sys.size_sys, Sys.raw_sys_eq_unnormalisedHull, Sys.hull_sys M A, ← excess_of_ge₂ (sup_le i.le le), exc_sup_eq_sub_of_le le] at d ⊢
  field_simp
  linear_combination L * (a + (m.mem A z (k₀.inf i.mem mem)).1 + (m.mem A z i.mem).2) + b * i.mul_share_le +
    L * (1 + ε) * ρ * (d - i.eq + rawHull_le (N := C) (A := A) l.le i.mem)

end FormsAsCovers.Powers
