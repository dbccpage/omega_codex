import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part22

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.L
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T.L Polynomial
open ProPGrothendieck.CurveTowers.C (val_prime_eq_norm)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D δ : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {u f z : F} {ρ : ℝ}
  (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include na vc
theorem exists_pth_power_approx_of_small_derivative (p2 : p ≠ 2) (h : IsSmoothWithCoordinate v D L u) (m : f ∈ L) (f1 : v f ≤ 1) (r : v p ≤ ρ) (k : v (D f / D u) ≤ ρ) : ∃ b ∈ L, v b ≤ 1 ∧ v (f - b ^ p) ≤ ρ := by
  obtain ⟨s1, s2⟩ := s0_holds p F v D L p2 na vc _ h
  obtain ⟨b, e⟩ := (s2 f m).1
  have vp : v p ≤ 1 := natCast_mem (integralElementsSubring₂ na) p
  replace e := e.trans (mul_le_of_le_one_left (v.nonneg _) f1)
  have vb : ∀ i, v (b i) ≤ 1 := fun i => (pow_le_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 ((s1 b i).trans (by simpa using abv_sub_le_of_le_of_le na f1 (e.trans vp)))
  have q := abv_sub_le_of_le_of_le na k ((deriv_div_deriv_mem_and_abv_le h (sub_mem m (sum_mem fun i _ => mul_mem (pow_mem h.1.1 _) (pow_mem (b i).2 _)))).2.trans (e.trans r))
  have d0 := h.2.2.2.1
  have ρ0 := (v.nonneg _).trans r
  have sm : ∀ {n} (g : Fin n → F), (∀ i, v (g i) ≤ ρ) → v (∑ i, g i) ≤ ρ := fun g o => Finset.sum_induction _ (v · ≤ ρ) (fun _ _ => abv_add_le_of_le_of_le na) (v.map_zero.trans_le ρ0) fun i _ => o i
  replace q := abv_sub_le_of_le_of_le na q (sm (fun i => D (u ^ i.1 * (b i).1 ^ p) / D u - u ^ (i.1 - 1) * (i.1 * (b i).1) ^ p) fun i => by
    obtain ⟨c, hr⟩ := Int.prime_dvd_pow_self_sub hp.out i.1
    replace hr : (i.1 : F) ^ p = i.1 + p * c := by rw [← sub_eq_iff_eq_add']; exact_mod_cast congrArg (Int.cast : ℤ → F) hr
    rw [show _ - _ = p * (u ^ i.1 * (b i).1 ^ (p - 1) * (D (b i) / D u) - c * u ^ (i.1 - 1) * (b i).1 ^ p) by simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, mul_pow, hr]; field, map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) ((integralElementsSubring₂ na).sub_mem (mul_mem (mul_mem (pow_mem h.1.2.1 _) (pow_mem (vb i) _)) ((deriv_div_deriv_mem_and_abv_le h (b i).2).2.trans (vb i))) (mul_mem (mul_mem (intCast_mem _ c) (pow_mem h.1.2.1 _)) (pow_mem (vb i) _)))).trans r)
  rw [map_sub D, sub_div, sub_sub_cancel, map_sum D, Finset.sum_div, Finset.sum_sub_distrib, sub_sub_cancel] at q
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp.out.ne_zero
  refine ⟨_, (b 0).2, vb 0, ?_⟩
  have := abv_add_le_of_le_of_le na (e.trans r) (sm (fun j : Fin n => u ^ (j.1 + 1) * (b j.succ).1 ^ (n + 1)) fun j => by
    have := (s1 (Fin.snoc (α := fun _ => L) (fun j : Fin n => (j.1 + 1 : ℕ) * b j.succ) 0) j.castSucc).trans (le_of_eq_of_le (congrArg v (by simp [Fin.sum_univ_castSucc (n := n) fun i => u ^ i.1 * _, Fin.sum_univ_succ (n := n) fun i => u ^ (i.1 - 1) * _])) q)
    rw [Fin.snoc_castSucc, MulMemClass.coe_mul, map_mul, show v ((j.1 + 1 : ℕ) : L).1 = 1 from (congrArg v (map_natCast (algebraMap (Qb (n + 1)) F) _).symm).trans ((vc _).trans (AbsoluteGenusZero.padicAlgCl_norm_natCast_eq_one (Nat.not_dvd_of_pos_of_lt j.1.succ_pos (by omega)))), one_mul] at this
    rw [map_mul, map_pow v (b _).1]
    exact (mul_le_of_le_one_left (by positivity) ((integralElementsSubring₂ na).pow_mem h.1.2.1 _)).trans this)
  simpa [Fin.sum_univ_succ, ← sub_sub] using this
theorem val_iterate_deriv_truncated_log_le {r : Qb p} (r1 : ‖r‖ ≤ 1) (h : hasOperatorNormLE v L δ.toLinearMap 1) (k : hasOperatorNormLE v L (δ.toLinearMap ^ p - r • δ.toLinearMap) (p : ℝ)⁻¹) (m : z ∈ L) (z1 : v z < 1) :
    v ((δ.toLinearMap ^ (p - 1)) (δ z / (1 + z)) - r • (δ z / (1 + z))) ≤ max (p : ℝ)⁻¹ (v z ^ p) := by
  have y1 : v (1 + z) = 1 := (abv_eq_of_abv_sub_lt₂ na (by simpa using z1)).trans v.map_one
  have y0 := v.ne_zero_iff.1 (y1 ▸ one_ne_zero)
  have e : δ z / (1 + z) = δ (-∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : Qb p)⁻¹ • (-z) ^ (i + 1)) + (-z) ^ (p - 1) * δ z / (1 + z) := by
    rw [map_neg, map_sum, Finset.sum_congr rfl fun i _ => show _ = -((-z) ^ i * δ z) by rw [δ.map_smul, δ.leibniz_pow, ← Nat.cast_smul_eq_nsmul (Qb p), inv_smul_smul₀ (Nat.cast_ne_zero.2 i.succ_ne_zero)]; simp, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul]
    field_simp
    linear_combination δ z * geom_sum_mul (-z) (p - 1)
  have a := k.le (neg_mem (sum_mem (t := Finset.range (p - 1)) fun i _ => L.smul_mem (x := ((i + 1 : ℕ) : Qb p)⁻¹) (pow_mem (neg_mem m) (i + 1)))) ((integralElementsSubring₂ na).neg_mem (sum_mem fun i o => show v _ ≤ 1 by
    rw [abv_smul_eq_norm_mul vc, norm_inv, AbsoluteGenusZero.padicAlgCl_norm_natCast_eq_one (Nat.not_dvd_of_pos_of_lt i.succ_pos (by have := Finset.mem_range.1 o; omega)), inv_one, one_mul]; exact (integralElementsSubring₂ na).pow_mem (neg_mem z1.le) _))
  have mE := div_mem (mul_mem (pow_mem (neg_mem m) (p - 1)) (h.2 z m).1) (add_mem (one_mem L) m)
  have vE : v ((-z) ^ (p - 1) * δ z / (1 + z)) ≤ v z ^ p := by
    rw [map_div₀, y1, div_one, map_mul, map_pow, v.map_neg, ← pow_sub_one_mul hp.out.ne_zero (v z)]; exact mul_le_mul_of_nonneg_left ((h.2 z m).2.trans_eq (one_mul _)) (by positivity)
  rw [e, map_add, smul_add, add_sub_add_comm]
  refine (na _ _).trans (max_le_max (le_of_eq_of_le (congrArg v ?_) a) (abv_sub_le_of_le_of_le na (((h.pow _).2 _ mE).2.trans (by rwa [one_pow, one_mul])) ((abv_smul_eq_norm_mul vc _ _).trans_le ((mul_le_of_le_one_left (v.nonneg _) r1).trans vE))))
  rw [← pow_sub_one_mul hp.out.ne_zero δ.toLinearMap]; rfl
theorem valuation_aeval_sub_smul_pow_le {T θ : Module.End (Qb p) F} {ϱ α β : Qb p} {m N r n n' : ℕ} {ε : ℝ} (o : ‖ϱ‖ ≤ 1) (ε1 : ε ≤ 1) (hθ : hasOperatorNormLE v L θ 1) (k : hasOperatorNormLE v L (θ ^ (m + 1) - ϱ ^ m • θ) (p : ℝ)⁻¹) (k1 : hasOperatorNormLE v L (T ^ n - 1 - α • θ) (‖α‖ ^ 2))
    (k2 : hasOperatorNormLE v L (T ^ n' - 1 - β • θ) (‖β‖ ^ 2)) (l1 : ‖α‖ ≤ ‖ϱ‖ ^ (m * N) * ε) (l2 : ‖β‖ ≤ ε) (l3 : (p : ℝ)⁻¹ ≤ ‖ϱ‖ ^ (m * N) * ε) (φL : f ∈ L) (φ1 : v f ≤ 1) {c : Qb p} (hc : c = α ^ (m * N + 1) * β ^ r * ϱ ^ (m * N)) :
    v (aeval T ((X ^ n - 1) ^ (m * N + 1) * (X ^ n' - 1) ^ r : ℤ[X]) f - c • (θ ^ (r + 1)) f) ≤ ‖c‖ * ε := by
  have ε0 := (norm_nonneg β).trans l2
  obtain ⟨-, a2⟩ := ((hθ.smul vc α).mono (mul_one _).le).dif na k1 (l1.trans (mul_le_one₀ (pow_le_one₀ (norm_nonneg ϱ) o) ε0 ε1)) (m * N + 1)
  obtain ⟨a3, a4⟩ := ((hθ.smul vc β).mono (mul_one _).le).dif na k2 (l2.trans ε1) r
  have nc : ‖c‖ * ε = ‖α‖ ^ (m * N + 1) * (‖β‖ ^ r * (‖ϱ‖ ^ (m * N) * ε)) := by simp only [hc, norm_mul, norm_pow]; ring
  have s := (((a2.mul a3).mono (e := ‖c‖ * ε) (by rw [nc, mul_assoc, mul_comm ‖α‖]; gcongr)).add na ((((hasOperatorNormLE_pow_mul_add_one_sub na vc o hθ k N).mul a3).smul vc (α ^ (m * N + 1))).mono
    (by rw [nc, norm_pow, mul_comm _⁻¹]; gcongr))).add na (((hθ.mul a4).smul vc (α ^ (m * N + 1) * ϱ ^ (m * N))).mono (by
      rw [nc, norm_mul, norm_pow, norm_pow, one_mul, mul_assoc, mul_left_comm (‖ϱ‖ ^ _)]; gcongr))
  simp only [map_mul, map_pow, map_sub, aeval_X, map_one]
  replace s : hasOperatorNormLE v L ((T ^ n - 1) ^ (m * N + 1) * (T ^ n' - 1) ^ r - c • θ ^ (r + 1)) (‖c‖ * ε) := by
    convert s using 1
    generalize (T ^ n - 1) ^ (m * N + 1) = A, (T ^ n' - 1) ^ r = B
    simp only [hc, _root_.smul_pow, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, pow_succ' θ r]
    module
  exact s.le φL φ1
end ProPGrothendieck.CurveTowers.X.L
