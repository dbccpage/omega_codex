import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.FlatProduct

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Diagonal.Seeds
open scoped Pointwise ENNReal

variable (K : Type) {Φ R N ι κ α β : Type} [OpField K] [OpField Φ] [Consts K Φ] [Ring R] [AddCommGroup N] [Module R N] [Module Φ N] [SMulCommClass Φ R N]
  (G : Gauge R) [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] {Z Y : Submodule R N} {ω : ℝ≥0∞} {δ : ℝ}

theorem exists_add [Serves K Φ] {x y : Φ} (l : ‖x‖ + ‖y‖ ≤ 1) : ∃ a b, ‖x + emb K Φ a * y * emb K Φ b‖ = ‖x‖ + ‖y‖ := by
  obtain ⟨⟨q, i⟩, g, j⟩ := And.intro (exists_ann x) (exists_ker x)
  obtain ⟨a, ha⟩ := exists_rank_mul_const K q y
  obtain ⟨b, hb⟩ := exists_rank_mul_const K (q * emb K Φ a * y) g
  rw [ha, min_eq_right (b := ‖y‖) (by linarith [i.norm]), min_eq_left (by linarith [j.norm])] at hb
  have small : ‖emb K Φ a * y * emb K Φ b‖ ≤ ‖y‖ := rank_mul_le_mid ..
  refine ⟨a, b, le_antisymm (by grw [norm_add_le, small]) ?_⟩
  replace hb : ‖q * (emb K Φ a * y * emb K Φ b) * g‖ = ‖y‖ := by simpa only [mul_assoc] using hb
  generalize emb K Φ a * y * emb K Φ b = τ at small hb
  obtain ⟨w, k⟩ := exists_ker (x + τ)
  have u : q * τ * w = 0 := by simpa [← mul_assoc, mul_add, i.zero] using congr(q * $k.zero)
  replace u : τ * w = 0 := norm_le_zero_iff.1 (by have := rank_frobenius q τ w; rw [u, norm_zero] at this; linarith [rank_mul_le_left (q * τ) g])
  obtain ⟨v, rfl⟩ := j.iff.1 (show x * w = 0 by simpa [add_mul, u] using k.zero)
  have := rank_frobenius τ g v
  rw [mul_assoc, u, norm_zero] at this
  rw [mul_assoc] at hb
  linarith [rank_mul_le_right q (τ * g), k.norm, j.norm]

variable (R N) in
def mat (φ : Matrix κ ι Φ) : (ι → N) →ₗ[R] κ → N := .pi fun j => ∑ i, DistribSMul.toLinearMap R N (φ j i) ∘ₗ .proj i

omit [Fintype κ] in
@[simp] theorem mat_apply (φ : Matrix κ ι Φ) (ξ j) : mat R N φ ξ j = ∑ i, φ j i • ξ i := by simp [mat]

variable (Z Y) in
def reach (φ : Matrix κ ι Φ) : ℝ≥0∞ := G ((Submodule.pi univ fun _ => Z).map (mat R N φ)) (.pi univ fun _ => Y)

variable (Φ) in
def IsFull (Z : Submodule R N) : Prop := ∀ c, ∀ ξ ∈ Z, emb K Φ c • ξ ∈ Z

variable {K}

omit [Fintype α] in
theorem reach_le (z : IsFull K Φ Z) (y : IsFull K Φ Y) (A : Matrix α κ K) (φ : Matrix κ ι Φ) (B : Matrix ι β K) :
    reach G Z Y (A.map (emb K Φ) * φ * B.map (emb K Φ)) ≤ reach G Z Y φ := by
  refine le_trans (G.mono ?_ ?_) (G.map_le (mat R N (A.map (emb K Φ))) _ _)
  · rintro _ ⟨ξ, m, rfl⟩
    refine ⟨_, ⟨mat R N (B.map (emb K Φ)) ξ, fun i _ => ?_, rfl⟩, funext fun j => ?_⟩
    · simpa using Z.sum_mem fun k _ => z _ _ (m k trivial)
    · simp only [mat_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
      rw [Finset.sum_comm]; exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  · rintro _ ⟨ξ, m, rfl⟩ j -
    simpa using Y.sum_mem fun k _ => y _ _ (m k trivial)

variable {W : AddSubmonoid Φ} (both : ∀ a b, ∀ φ ∈ W, emb K Φ a * φ * emb K Φ b ∈ W)
include both

theorem exists_pack {φ : Matrix κ ι Φ} (mem : ∀ j i, φ j i ∈ W) (n : ℕ) : ∃ m ≥ n, ∃ ψ ∈ W, ∀ {R N : Type} [Ring R] [AddCommGroup N] [Module R N] [Module Φ N]
    [SMulCommClass Φ R N] (G : Gauge R) {Z Y : Submodule R N}, IsFull K Φ Z → IsFull K Φ Y → reach G Z Y φ = m * G (ψ • Z) Y := by
  classical
  obtain ⟨μ, _, _, ⟨f⟩, ⟨g⟩, large⟩ : ∃ (μ : Type) (_ : Fintype μ), Nonempty μ ∧ Nonempty (κ ↪ μ) ∧ Nonempty (ι ↪ μ) ∧ n ≤ Fintype.card μ :=
    ⟨(κ ⊕ ι) ⊕ Fin (n + 1), inferInstance, inferInstance, ⟨.trans .inl .inl⟩, ⟨.trans .inr .inl⟩, by simp; omega⟩
  obtain ⟨⟨E, mul, one, -⟩, T, count, lies⟩ := And.intro (exists_matrix_units K μ) (exists_lies fun j i => φ j i)
  obtain ⟨J, off⟩ := exists_avoid count
  obtain ⟨e, eq⟩ : ∃ e : K →+* Φ, ∀ c, e c = emb K Φ (moveHom J c) := ⟨(emb K Φ).toRingHom.comp (moveHom J), fun _ => rfl⟩
  have comm (c j i) : φ j i * e c = e c * φ j i := eq c ▸ (Diagonal.commute_of_lies ((lies.apply j).apply i)
    ((emb K Φ).lies_iff.2 ((lies_move J (Nominal.lies c)).mono ((image_subset_range ..).trans off)))).eq
  let A : Matrix μ κ K := .of fun k j => E (f j) k
  let A' : Matrix κ μ K := .of fun j k => E k (f j)
  let B : Matrix ι μ K := .of fun i k => E k (g i)
  let B' : Matrix μ ι K := .of fun k i => E (g i) k
  let ψ := ∑ i, ∑ j, e (E (f j) (g i)) * φ j i
  have flip : A.map e * φ * B.map e = Matrix.diagonal fun _ => ψ := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, mul_assoc, comm]
    by_cases h : k = l <;> simp [← mul_assoc, ← map_mul, A, B, mul, h, ψ]
  have back : A'.map e * Matrix.diagonal (fun _ : μ => ψ) * B'.map e = φ := by
    have a : A' * A = 1 := by ext j k; by_cases h : j = k <;> simp [Matrix.one_apply, Matrix.mul_apply, A, A', mul, h, one]
    have b : B * B' = 1 := by ext j k; by_cases h : j = k <;> simp [Matrix.one_apply, Matrix.mul_apply, B, B', mul, h, one]
    rw [← flip, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (B.map e), ← Matrix.map_mul, ← Matrix.map_mul, a, b]; simp
  have same {α κ : Type} (A : Matrix α κ K) : A.map e = (A.map (moveHom J)).map (emb K Φ) := by ext; simp [eq]
  refine ⟨Fintype.card μ, large, ψ, W.sum_mem fun i _ => W.sum_mem fun j _ => by simpa [eq] using both _ 1 _ (mem j i), fun {R N _ _ _ _ _} G Z Y z y => ?_⟩
  simp only [same] at flip back
  refine (le_antisymm ((congrArg _ back).ge.trans (reach_le G z y ..)) ((congrArg _ flip).ge.trans (reach_le G z y ..))).trans ?_
  have : (Submodule.pi univ fun _ : μ => Z).map (mat R N (.diagonal fun _ => ψ)) = .pi univ fun _ => ψ • Z := SetLike.coe_injective <| .trans
    (congrArg (· '' _) (funext₂ (by simp [Matrix.diagonal_apply]))) (piMap_image_univ_pi (fun _ (ξ : N) => ψ • ξ) fun _ => Z)
  rw [reach, this, G.pi, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

variable [Serves K Φ] (z : IsFull K Φ Z) (y : IsFull K Φ Y) (h : ∀ ψ ∈ W, 1 - δ ≤ ‖ψ‖ → ω ≤ G (ψ • Z) Y)
include z y h

theorem le_of_small {ψ} (m : ψ ∈ W) (small : ‖ψ‖ ≤ δ) : .ofReal ‖ψ‖ * ω ≤ G (ψ • Z) Y := by
  obtain e | pos := (norm_nonneg ψ).eq_or_lt
  · simp [← e]
  have sum (k : ℕ) (l : k * ‖ψ‖ ≤ 1) : ∃ φ ∈ W, ‖φ‖ = k * ‖ψ‖ ∧ G (φ • Z) Y ≤ k * G (ψ • Z) Y := by
    induction k with
    | zero => exact ⟨0, zero_mem _, by simp, (G.eq_zero (by rintro _ ⟨_, -, rfl⟩; simp)).trans_le bot_le⟩
    | succ k ih =>
      push_cast at l ⊢
      obtain ⟨φ, i, n, le⟩ := ih (by linarith)
      obtain ⟨a, b, e⟩ := exists_add K (x := φ) (y := ψ) (by linarith)
      refine ⟨_, add_mem i (both a b ψ m), by linarith, ?_⟩
      rw [add_one_mul]
      refine le_trans (G.mono_left ?_) ((G.sup_le_add ..).trans (add_le_add le ((G.anti_right (Submodule.map_le_iff_le_comap.2 (y a))).trans
        (G.map_le (DistribSMul.toLinearMap R N (emb K Φ a)) ..))))
      rintro _ ⟨ξ, k, rfl⟩
      exact Submodule.mem_sup.2 ⟨_, ⟨ξ, k, rfl⟩, _, ⟨_, ⟨_, z b ξ k, rfl⟩, rfl⟩, by simp [add_smul, mul_smul]⟩
  have l := (le_div_iff₀ pos).1 (Nat.floor_le (one_div_pos.2 pos).le)
  obtain ⟨φ, i, n, le⟩ := sum _ l
  grw [h φ i (by linarith [(div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (1 / ‖ψ‖))]), le, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul pos.le,
    mul_comm ‖ψ‖, l, ENNReal.ofReal_one, one_mul]

theorem le_reach (pos : 0 < δ) {φ : Matrix κ ι Φ} (mem : ∀ j i, φ j i ∈ W) : Rk (mat Φᵐᵒᵖ Φ φ).range ⊥ * ω ≤ reach G Z Y φ := by
  have full : IsFull K Φ (⊤ : Submodule Φᵐᵒᵖ Φ) ∧ IsFull K Φ (⊥ : Submodule Φᵐᵒᵖ Φ) := by simp [IsFull]
  have rank (ψ : Φ) : Rk (ψ • (⊤ : Submodule Φᵐᵒᵖ Φ)) ⊥ = .ofReal ‖ψ‖ := by
    rw [show ψ • (⊤ : Submodule Φᵐᵒᵖ Φ) = Φᵐᵒᵖ ∙ ψ by ext; simp [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_span_singleton]]
    let _ : Consts Φ Φ := ⟨.id Φ⟩
    obtain ⟨p, d, l⟩ := exists_principal (Φᵐᵒᵖ ∙ ψ)
    obtain ⟨a, e⟩ := d ψ (Submodule.subset_span rfl)
    exact le_antisymm (by simpa [show emb Φ Φ ψ = ψ from rfl] using Rk_smul_le ψ (1 : Φ) ⊥) ((ENNReal.ofReal_le_ofReal (e ▸ rank_mul_le_left p a)).trans l)
  rw [show Rk (mat Φᵐᵒᵖ Φ φ).range ⊥ = reach Rk (⊤ : Submodule Φᵐᵒᵖ Φ) ⊥ φ by simp [reach]]
  obtain ⟨m₀, -, ψ₀, -, first⟩ := exists_pack both mem 0
  obtain ⟨n, large⟩ := exists_lt_nsmul pos (m₀ * ‖ψ₀‖)
  obtain ⟨m, l, ψ, i, e⟩ := exists_pack both mem n
  have same := congrArg ENNReal.toReal ((first Rk full.1 full.2).symm.trans (e Rk full.1 full.2))
  simp only [rank, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (norm_nonneg _)] at same
  grw [same, nsmul_eq_mul, l.le] at large
  grw [e Rk full.1 full.2, e G z y, rank, mul_assoc, le_of_small G both z y h i (lt_of_mul_lt_mul_left large m.cast_nonneg).le]

end FormsAsCovers.Summit.Far.Halves
