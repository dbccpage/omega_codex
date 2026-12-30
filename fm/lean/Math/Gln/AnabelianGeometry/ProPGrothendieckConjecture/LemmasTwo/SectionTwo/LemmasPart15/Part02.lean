import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.KernelDomain

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
variable {p : ℕ} [hp : Fact p.Prime]
theorem padicComplex_norm_intCast_lt_one_iff (k : ℤ) : ‖(k : ℂ_[p])‖ < 1 ↔ (p : ℤ) ∣ k := by
  rw [← PadicInt.norm_int_lt_one_iff_dvd, ← SenTheoryCharts.norm_zC₂, map_intCast]
theorem padicComplex_norm_mul_sub_one_lt_one {z w : ℂ_[p]} (a : ‖z - 1‖ < 1) (b : ‖w - 1‖ < 1) : ‖z * w - 1‖ < 1 := by
  rw [show z * w - 1 = (z - 1) * w + (w - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ b)
  rw [norm_mul, IR.norm_eq_one_of_norm_sub_one_lt_one b, mul_one]; exact a
theorem padicComplex_norm_inv_sub_one_lt_one {w : ℂ_[p]} (b : ‖w - 1‖ < 1) : ‖w⁻¹ - 1‖ < 1 := by
  have n := IR.norm_eq_one_of_norm_sub_one_lt_one b
  have w0 : w ≠ 0 := norm_pos_iff.1 (n ▸ one_pos)
  rw [show w⁻¹ - 1 = (1 - w) * w⁻¹ by field_simp, norm_mul, norm_inv, n, inv_one, mul_one, norm_sub_rev]; exact b
theorem norm_pow_sub_one_lt_one₆ {z : ℂ_[p]} (a : ‖z - 1‖ < 1) (n : ℕ) : ‖z ^ n - 1‖ < 1 := (VirtuallySolubleAction.padicComplex_norm_pow_sub_one_le₂ a.le n).trans_lt a
theorem padicComplex_norm_pow_sub_pow_le {x y : ℂ_[p]} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) a)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) b).trans ih
theorem padicComplex_norm_div_sub_one_lt_one {x y : ℂ_[p]} (x0 : x ≠ 0) (d : ‖x - y‖ < ‖x‖) : ‖y / x - 1‖ < 1 := by
  rw [div_sub_one x0, norm_div, div_lt_one (norm_pos_iff.2 x0), norm_sub_rev]; exact d
variable {ζ : ℂ_[p]}
theorem norm_le_one_of_mem_closure_singleton₂ (h : ‖ζ‖ ≤ 1) : ∀ x ∈ Subring.closure {ζ}, ‖x‖ ≤ 1 := by
  intro x m
  induction m using Subring.closure_induction with
  | mem x h' => rw [Set.mem_singleton_iff.1 h']; exact h
  | zero => simp
  | one => simp
  | add x y _ _ a b => exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  | neg x _ a => rwa [norm_neg]
  | mul x y _ _ a b => rw [norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b
theorem exists_eq_int_add_zeta_sub_one_mul : ∀ x ∈ Subring.closure {ζ}, ∃ a : ℤ, ∃ x' ∈ Subring.closure {ζ}, x = a + (ζ - 1) * x' := by
  intro x m
  have z : ζ ∈ Subring.closure {ζ} := Subring.subset_closure rfl
  induction m using Subring.closure_induction with
  | mem x h' => exact ⟨1, 1, one_mem _, by rw [Set.mem_singleton_iff.1 h']; simp⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, 0, zero_mem _, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨a, x', hx, rfl⟩ := a
    obtain ⟨b, y', hy, rfl⟩ := b
    exact ⟨a + b, x' + y', add_mem hx hy, by push_cast; ring⟩
  | neg x _ a =>
    obtain ⟨a, x', hx, rfl⟩ := a
    exact ⟨-a, -x', neg_mem hx, by push_cast; ring⟩
  | mul x y _ _ a b =>
    obtain ⟨a, x', hx, rfl⟩ := a
    obtain ⟨b, y', hy, rfl⟩ := b
    exact ⟨a * b, a * y' + x' * b + (ζ - 1) * x' * y', add_mem (add_mem (mul_mem (intCast_mem _ a) hy) (mul_mem hx (intCast_mem _ b))) (mul_mem (mul_mem (sub_mem z (one_mem _)) hx) hy),
      by push_cast; ring⟩
variable {N : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ (N + 1)))
include hζ
theorem exists_prime_eq_zeta_sub_one_mul : ∃ c ∈ Subring.closure {ζ}, (p : ℂ_[p]) = (ζ - 1) * c := by
  have z : ζ ∈ Subring.closure {ζ} := Subring.subset_closure rfl
  have g := (hζ.pow (pow_pos hp.out.pos _) (pow_succ p N)).geom_sum_eq_zero hp.out.one_lt
  refine ⟨-∑ i ∈ Finset.range p, ∑ j ∈ Finset.range (p ^ N * i), ζ ^ j, neg_mem (sum_mem fun i _ => sum_mem fun j _ => pow_mem z j), ?_⟩
  rw [mul_neg, Finset.mul_sum]
  simp_rw [mul_geom_sum, pow_mul]
  rw [Finset.sum_sub_distrib, g]
  simp
theorem norm_zeta_sub_one_lt_one : ‖ζ - 1‖ < 1 := VirtuallySolubleAction.mk_lt hζ.pow_eq_one
theorem norm_root_of_unity_le_one : ‖ζ‖ ≤ 1 := (IR.norm_eq_one_of_norm_sub_one_lt_one (norm_zeta_sub_one_lt_one hζ)).le
theorem exists_eq_zeta_sub_one_mul_of_norm_lt_one {x : ℂ_[p]} (m : x ∈ Subring.closure {ζ}) (s : ‖x‖ < 1) : ∃ x' ∈ Subring.closure {ζ}, x = (ζ - 1) * x' := by
  obtain ⟨a, x', hx, rfl⟩ := exists_eq_int_add_zeta_sub_one_mul x m
  have k : ‖(ζ - 1) * x'‖ < 1 := by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_zeta_sub_one_lt_one hζ) (norm_le_one_of_mem_closure_singleton₂ (norm_root_of_unity_le_one hζ) x' hx)
  have : ‖(a : ℂ_[p])‖ < 1 := by
    have := (IsUltrametricDist.norm_add_le_max (a + (ζ - 1) * x') (-((ζ - 1) * x'))).trans_lt (max_lt s (by rwa [norm_neg]))
    rwa [add_neg_cancel_right] at this
  obtain ⟨b, rfl⟩ := (padicComplex_norm_intCast_lt_one_iff a).1 this
  obtain ⟨c, hc, e⟩ := exists_prime_eq_zeta_sub_one_mul hζ
  exact ⟨c * b + x', add_mem (mul_mem hc (intCast_mem _ b)) hx, by push_cast; rw [e]; ring⟩
theorem norm_pow_pred_sub_one_lt_one {x : ℂ_[p]} (m : x ∈ Subring.closure {ζ}) (s : ‖x‖ = 1) : ‖x ^ (p - 1) - 1‖ < 1 := by
  obtain ⟨a, x', hx, rfl⟩ := exists_eq_int_add_zeta_sub_one_mul x m
  have k : ‖(ζ - 1) * x'‖ < 1 := by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_zeta_sub_one_lt_one hζ) (norm_le_one_of_mem_closure_singleton₂ (norm_root_of_unity_le_one hζ) x' hx)
  have nd : ¬ (p : ℤ) ∣ a := fun d => (((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((padicComplex_norm_intCast_lt_one_iff a).2 d) k)).trans_eq s.symm).false
  have f : ‖(a : ℂ_[p]) ^ (p - 1) - 1‖ < 1 := by
    have := (padicComplex_norm_intCast_lt_one_iff (p := p) (a ^ (p - 1) - 1)).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by
      push_cast
      rw [ZMod.pow_card_sub_one_eq_one fun z => nd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 z), sub_self]))
    simpa using this
  rw [← sub_add_sub_cancel _ ((a : ℂ_[p]) ^ (p - 1)) 1]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((padicComplex_norm_pow_sub_pow_le s.le (norm_le_one_of_mem_closure_singleton₂ (norm_root_of_unity_le_one hζ) _ (intCast_mem _ a)) _).trans_lt ?_) f)
  rwa [add_sub_cancel_left]
end ProPGrothendieck.MotivicMarkedExtensions.G
