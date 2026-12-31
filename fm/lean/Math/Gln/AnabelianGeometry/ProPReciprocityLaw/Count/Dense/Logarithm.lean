import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Slope

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Dense
open Filter Matrix

variable {l r : ℕ} {K Γ : Type} [NormedField K] [Group Γ]

variable (l) in
def log (g : Mat r K) : Mat r K :=
  of fun a b => limUnder (hyperfilter ℕ) fun k : ℕ => ((g ^ l ^ k) a b - (g ^ 0) a b) / (l : K) ^ k

variable (l) in
def HasSlopes (f : ℕ → Mat r K) (X : Mat r K) : Prop := ∀ a b, HasSlope l (fun n => f n a b) (X a b)

lemma hasSlopes_const (g : Mat r K) : HasSlopes l (fun _ => g) 0 := fun _ _ => hasSlope_const _

lemma HasSlopes.log_eq {g X : Mat r K} (h : HasSlopes l (g ^ ·) X) : log l g = X :=
  Matrix.ext fun a b => Tendsto.limUnder_eq (h a b)

@[simp] lemma log_one : log l (1 : Mat r K) = 0 :=
  HasSlopes.log_eq (by simpa using hasSlopes_const 1)

lemma inv_map_eq (ρ : Γ →* Mat r K) (γ : Γ) : (ρ γ)⁻¹ = ρ γ⁻¹ :=
  inv_eq_left_inv (by simp [← map_mul])

variable [Fact l.Prime] [Algebra ℤ_[l] K]

variable (l) in
structure IsCongruence (ρ : Γ →* Mat r K) : Prop where
  ne_two : l ≠ 2
  exists_order : ∃ O : Subalgebra ℤ_[l] (Mat r K), Module.Finite ℤ_[l] O ∧
    ∀ γ, ∃ S : O, ρ γ = (1 + (l : ℤ_[l]) • S : O)

variable [NormSMulClass ℤ_[l] K]

lemma HasSlopes.mul {f f' : ℕ → Mat r K} {X X' : Mat r K} (h : HasSlopes l f X)
    (h' : HasSlopes l f' X') : HasSlopes l (fun n => f n * f' n) (X * f' 0 + f 0 * X') := fun a b => by
  simpa only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using
    HasSlope.sum .univ fun c => (h a c).mul (h' c b)

lemma exists_bound_of_finite (O : Subalgebra ℤ_[l] (Mat r K)) [Module.Finite ℤ_[l] O] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : O) a b, ‖S.val a b‖ ≤ C := by
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin (R := ℤ_[l]) (M := O)
  obtain ⟨C, hC⟩ := Finite.exists_le fun x : Fin r × Fin r => ∑ i, ‖(e i).val x.1 x.2‖
  refine ⟨max 1 C, le_max_left _ _, fun S a b => le_max_of_le_right (le_trans ?_ (hC (a, b)))⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).1 (he.ge (Submodule.mem_top (x := S)))
  rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [Subalgebra.coe_smul, Matrix.smul_apply, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (c i).norm_le_one

namespace IsCongruence
variable {ρ : Γ →* Mat r K} (h : IsCongruence l ρ)
include h

lemma exists_order_log : ∃ O : Subalgebra ℤ_[l] (Mat r K), Module.Finite ℤ_[l] O ∧
    ∀ γ, ∃ S T : O, ρ γ = (1 + (l : ℤ_[l]) • S : O) ∧ S ∈ Algebra.adjoin ℤ_[l] {T} ∧
      HasSlopes l (ρ γ ^ ·) ((l : ℤ_[l]) • T : O) := by
  obtain ⟨O, hO, hρ⟩ := h.exists_order
  refine ⟨O, hO, fun γ => ?_⟩
  obtain ⟨S, hS⟩ := hρ γ
  obtain ⟨T, -, hT, hφ⟩ := exists_logarithm K h.ne_two S
  refine ⟨S, T, hS, hT, fun a b => ?_⟩
  rw [hS, Subalgebra.coe_smul, Matrix.smul_apply, Algebra.smul_def _ (T.val a b), map_natCast]
  exact hφ (entryLinearMap ℤ_[l] K a b ∘ₗ O.val.toLinearMap)

lemma hasSlopes (γ : Γ) : HasSlopes l (ρ γ ^ ·) (log l (ρ γ)) := by
  obtain ⟨O, -, hρ⟩ := h.exists_order_log
  obtain ⟨S, T, -, -, hT⟩ := hρ γ
  rwa [hT.log_eq]

lemma eventually_norm_le : ∀ᶠ C in atTop, ∀ γ a b, ‖ρ γ a b‖ ≤ C ∧ ‖log l (ρ γ) a b‖ ≤ C := by
  obtain ⟨O, hO, hρ⟩ := h.exists_order_log
  obtain ⟨C, -, hC⟩ := exists_bound_of_finite O
  filter_upwards [eventually_ge_atTop C] with C' hC' γ a b
  obtain ⟨S, T, hS, -, hT⟩ := hρ γ
  rw [hT.log_eq, hS]
  exact ⟨(hC _ a b).trans hC', (hC _ a b).trans hC'⟩

lemma log_pow (γ : Γ) (m : ℕ) : log l (ρ γ ^ m) = (m : K) • log l (ρ γ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine HasSlopes.log_eq ?_
    simpa [ih, add_smul, ← pow_mul, ← pow_add, add_mul] using (h.hasSlopes (γ ^ m)).mul (h.hasSlopes γ)

lemma log_conj (δ γ : Γ) : log l (ρ (δ * γ * δ⁻¹)) = ρ δ * log l (ρ γ) * ρ δ⁻¹ := by
  refine HasSlopes.log_eq ?_
  simp only [← map_pow, conj_pow]
  simpa using ((hasSlopes_const (ρ δ)).mul (h.hasSlopes γ)).mul (hasSlopes_const (ρ δ⁻¹))

lemma eventually_norm_le_log [IsUltrametricDist K] : ∀ᶠ C in atTop, ∀ γ a b, a ≠ b →
    ∃ c ≠ b, ‖ρ γ a b‖ ≤ C * ‖log l (ρ γ) c b‖ := by
  obtain ⟨O, hO, hρ⟩ := h.exists_order_log
  obtain ⟨C, hC1, hC⟩ := exists_bound_of_finite O
  obtain ⟨d, hd⟩ := exists_degree_bound l O
  filter_upwards [eventually_ge_atTop (C ^ d)] with C' hC' γ a b hab
  obtain ⟨S, T, hS, hST, hT⟩ := hρ γ
  have : Nonempty (Fin r) := ⟨a⟩
  have key (k : ℕ) : ∃ c ≠ b, ‖(T.val ^ k) a b‖ ≤ C ^ k * ‖T.val c b‖ := by
    induction k with
    | zero => exact ⟨a, hab, by simp [hab]⟩
    | succ k ih =>
      obtain ⟨c, -, hc⟩ := IsUltrametricDist.exists_norm_finsetSum_le .univ
        fun c => (T.val ^ k) a c * T.val c b
      rw [← Matrix.mul_apply, ← pow_succ, norm_mul] at hc
      by_cases e : c = b
      · obtain ⟨c', hc', ih⟩ := ih
        refine ⟨c', hc', hc.trans ?_⟩
        grw [e, ih, hC T b b]
        exact le_of_eq (by ring)
      · exact ⟨c, e, hc.trans (mul_le_mul_of_nonneg_right
          ((hC (T ^ k) a c).trans (le_self_pow₀ hC1 k.succ_ne_zero)) (norm_nonneg _))⟩
  obtain ⟨e, he⟩ := hd T S hST
  obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le .univ
    fun k => e k • (T.val ^ k.val) a b
  obtain ⟨c, hcb, hc⟩ := key k
  have h1 : ρ γ a b = (l : ℤ_[l]) • ∑ k, e k • (T.val ^ k.val) a b := by
    simp [hS, he, hab, Matrix.sum_apply]
  refine ⟨c, hcb, ?_⟩
  rw [hT.log_eq, h1, Subalgebra.coe_smul, Matrix.smul_apply, norm_smul, norm_smul, mul_left_comm]
  grw [hk, norm_smul, (e k).norm_le_one, one_mul, hc, pow_le_pow_right₀ hC1 k.is_le, hC']

end IsCongruence

end MainClauses.AnabelianReciprocity.ProP.Count.Dense
