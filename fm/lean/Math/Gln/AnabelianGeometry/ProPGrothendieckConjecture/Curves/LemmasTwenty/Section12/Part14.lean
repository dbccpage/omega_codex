import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SuccessiveApproximation

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter Polynomial ProPGrothendieck.CurveTowers.C ProPGrothendieck.CurveTowers.F IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_prime_eq_inv₄ : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
theorem fermat_norm_intCast_pow_prime_pow_sub_le (k : ℤ) (N : ℕ) : ‖(k : Qb p) ^ p ^ N - k‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨c, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (k ^ p ^ N - k) p).1 (by simp [ZMod.pow_card_pow])
  have := congrArg (Int.cast : ℤ → Qb p) e
  push_cast at this
  rw [this, norm_mul, norm_prime_eq_inv₄]
  exact mul_le_of_le_one_right (by positivity) (norm_intCast_le_one _ _)
variable {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (L : IntermediateField (Qb p) F)
def hasOperatorNormLE (X : Module.End (Qb p) F) (r : ℝ) : Prop := 0 ≤ r ∧ ∀ a ∈ L, X a ∈ L ∧ v (X a) ≤ r * v a
variable {v L} {X Y : Module.End (Qb p) F} {r e : ℝ}
theorem hasOperatorNormLE.mono (h : hasOperatorNormLE v L X r) (l : r ≤ e) : hasOperatorNormLE v L X e := ⟨h.1.trans l, fun a m => ⟨(h.2 a m).1, (h.2 a m).2.trans (mul_le_mul_of_nonneg_right l (v.nonneg a))⟩⟩
theorem hasOperatorNormLE.mul (h : hasOperatorNormLE v L X r) (k : hasOperatorNormLE v L Y e) : hasOperatorNormLE v L (X * Y) (r * e) := ⟨mul_nonneg h.1 k.1, fun a m =>
  ⟨(h.2 _ (k.2 a m).1).1, (h.2 _ (k.2 a m).1).2.trans (mul_assoc r e _ ▸ mul_le_mul_of_nonneg_left (k.2 a m).2 h.1)⟩⟩
theorem hasOperatorNormLE.pow (h : hasOperatorNormLE v L X r) (n : ℕ) : hasOperatorNormLE v L (X ^ n) (r ^ n) := by
  induction n with
  | zero => exact ⟨by simp, fun a m => ⟨m, by simp⟩⟩
  | succ n i => rw [pow_succ, pow_succ]; exact i.mul h
theorem hasOperatorNormLE.le (h : hasOperatorNormLE v L X r) {a} (m : a ∈ L) (o : v a ≤ 1) : v (X a) ≤ r := (h.2 a m).2.trans (mul_le_of_le_one_right h.1 o)
variable (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
section
include vc
theorem absoluteValue_smul_field (c : Qb p) (a : F) : v (c • a) = ‖c‖ * v a := by rw [Algebra.smul_def, map_mul, vc]
theorem absoluteValue_prime_eq_inv₂ : v (p : F) = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap (Qb p) F), vc, norm_prime_eq_inv₄]
theorem hasOperatorNormLE.smul (h : hasOperatorNormLE v L X r) (c : Qb p) : hasOperatorNormLE v L (c • X) (‖c‖ * r) := ⟨mul_nonneg (norm_nonneg c) h.1, fun a m =>
  ⟨L.smul_mem (h.2 a m).1, by rw [LinearMap.smul_apply, absoluteValue_smul_field vc, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.2 a m).2 (norm_nonneg c)⟩⟩
end
include na
theorem hasOperatorNormLE.add (h : hasOperatorNormLE v L X r) (k : hasOperatorNormLE v L Y r) : hasOperatorNormLE v L (X + Y) r := ⟨h.1, fun a m => ⟨add_mem (h.2 a m).1 (k.2 a m).1, c5_ad na (h.2 a m).2 (k.2 a m).2⟩⟩
theorem hasOperatorNormLE.sub (h : hasOperatorNormLE v L X r) (k : hasOperatorNormLE v L Y r) : hasOperatorNormLE v L (X - Y) r := ⟨h.1, fun a m => ⟨sub_mem (h.2 a m).1 (k.2 a m).1, val_sub_le_of_le na (h.2 a m).2 (k.2 a m).2⟩⟩
theorem hasOperatorNormLE.dif (k : hasOperatorNormLE v L Y r) (d : hasOperatorNormLE v L (X - Y) (r ^ 2)) (o : r ≤ 1) (n : ℕ) : hasOperatorNormLE v L (X ^ n) (r ^ n) ∧ hasOperatorNormLE v L (X ^ n - Y ^ n) (r ^ n * r) := by
  have h : hasOperatorNormLE v L X r := by simpa using (d.mono (pow_le_of_le_one k.1 o two_ne_zero)).add na k
  refine ⟨h.pow n, ?_⟩
  induction n with
  | zero => exact ⟨by simpa using k.1, fun a m => ⟨by simp, by simpa using mul_nonneg k.1 (v.nonneg a)⟩⟩
  | succ n i =>
    convert ((i.mul h).mono (le_of_eq (by ring))).add na (((k.pow n).mul d).mono (le_of_eq (show _ = r ^ (n + 1) * r by ring))) using 1
    simp only [pow_succ, sub_mul, mul_sub, sub_add_sub_cancel]
include vc
theorem hasOperatorNormLE.aeval (h : hasOperatorNormLE v L X 1) (P : ℤ[X]) : hasOperatorNormLE v L (aeval X P) 1 := by
  induction P using Polynomial.induction_on' with
  | add a b i j => rw [map_add]; exact i.add na j
  | monomial n a =>
    rw [aeval_monomial, eq_intCast, ← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul (Qb p)]
    exact ((h.pow n).smul vc _).mono (by simpa using norm_intCast_le_one _ _)
theorem hasOperatorNormLE_pow_mul_add_one_sub {ϱ : Qb p} {m : ℕ} (o : ‖ϱ‖ ≤ 1) (h : hasOperatorNormLE v L X 1) (k : hasOperatorNormLE v L (X ^ (m + 1) - ϱ ^ m • X) e) (N : ℕ) : hasOperatorNormLE v L (X ^ (m * N + 1) - ϱ ^ (m * N) • X) e := by
  induction N with
  | zero => exact ⟨k.1, fun a m => ⟨by simp, by simpa using mul_nonneg k.1 (v.nonneg a)⟩⟩
  | succ N i =>
    convert (((h.pow (m * N)).mul k).mono (by simp)).add na ((i.smul vc (ϱ ^ m)).mono (mul_le_of_le_one_left k.1 ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) o)))) using 1
    simp only [mul_sub, smul_sub, mul_smul_comm, ← pow_add, ← pow_succ, smul_smul, sub_add_sub_cancel, mul_add_one m, add_assoc, add_comm m (m * N)]
theorem operator_near_smul_derivation {T θ : Module.End (Qb p) F} {ϱ α β : Qb p} {m N d n n' : ℕ} {P : ℤ[X]} {ε : ℝ} {φ γ : F} (o : ‖ϱ‖ ≤ 1) (ε1 : ε ≤ 1) (hT : hasOperatorNormLE v L T 1) (hθ : hasOperatorNormLE v L θ 1)
    (k : hasOperatorNormLE v L (θ ^ (m + 1) - ϱ ^ m • θ) (p : ℝ)⁻¹) (k1 : hasOperatorNormLE v L (T ^ n - 1 - α • θ) (‖α‖ ^ 2)) (k2 : hasOperatorNormLE v L (T ^ n' - 1 - β • θ) (‖β‖ ^ 2))
    (l1 : ‖α‖ ≤ ‖ϱ‖ ^ (m * N) * ‖ϱ‖ ^ (m * d) * ε) (l2 : ‖β‖ ≤ ‖ϱ‖ ^ (m * d) * ε) (l3 : (p : ℝ)⁻¹ ≤ ‖β‖ ^ (m * d) * (‖ϱ‖ ^ (m * N) * ‖ϱ‖ ^ (m * d) * ε))
    (hP : P * (Polynomial.X - 1) = (Polynomial.X ^ n' - 1) ^ (m * d)) (φL : φ ∈ L) (γL : γ ∈ L) (φ1 : v φ ≤ 1) (γ1 : v γ ≤ 1) {c : Qb p} (hc : c = α ^ (m * N + 1) * β ^ (m * d) * (ϱ ^ (m * N) * ϱ ^ (m * d))) :
    v (aeval T ((Polynomial.X ^ n - 1) ^ (m * N + 1) * P) (T φ - φ + (p : ℤ) • γ) - c • θ φ) ≤ ‖c‖ * ε := by
  have r1 := fun n => pow_le_one₀ (norm_nonneg ϱ) o (n := n)
  have r0 := fun n => pow_nonneg (norm_nonneg ϱ) n
  have ε0 : 0 ≤ ε := by
    by_contra! l
    exact (inv_pos.2 (Nat.cast_pos.2 hp.out.pos)).not_ge (l3.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) l.le)))
  have b1 := l2.trans (mul_le_one₀ (r1 _) ε0 ε1)
  have l4 := l3.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg β) b1))
  have l5 : (p : ℝ)⁻¹ ≤ ‖ϱ‖ ^ (m * d) * ε := l4.trans (mul_assoc _ _ ε ▸ mul_le_of_le_one_left (by positivity) (r1 _))
  obtain ⟨a1, a2⟩ := ((hθ.smul vc α).mono (mul_one _).le).dif na k1 (l1.trans (mul_le_one₀ (mul_le_one₀ (r1 _) (r0 _) (r1 _)) ε0 ε1)) (m * N + 1)
  obtain ⟨a3, a4⟩ := ((hθ.smul vc β).mono (mul_one _).le).dif na k2 b1 (m * d)
  have nc : ‖c‖ * ε = ‖α‖ ^ (m * N + 1) * (‖β‖ ^ (m * d) * (‖ϱ‖ ^ (m * N) * ‖ϱ‖ ^ (m * d) * ε)) := by simp only [hc, norm_mul, norm_pow]; ring
  have s := (((a2.mul a3).mono (e := ‖c‖ * ε) (by rw [nc, mul_assoc, mul_comm ‖α‖]; gcongr)).add na ((((hasOperatorNormLE_pow_mul_add_one_sub na vc o hθ k N).mul a3).smul vc (α ^ (m * N + 1))).mono
    (by rw [nc, norm_pow, mul_comm _⁻¹]; gcongr))).add na ((((hθ.mul a4).smul vc (α ^ (m * N + 1) * ϱ ^ (m * N))).mono (by
      rw [nc, norm_mul, norm_pow, norm_pow, one_mul, mul_assoc, mul_left_comm (‖ϱ‖ ^ _), mul_assoc _ _ ε]; gcongr)).add na
    (((hasOperatorNormLE_pow_mul_add_one_sub na vc o hθ k d).smul vc (α ^ (m * N + 1) * (β ^ (m * d) * ϱ ^ (m * N)))).mono (by
      rw [nc, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, mul_assoc, mul_assoc, mul_assoc _ _ ε]; gcongr)))
  have s' := ((a1.mul (hT.aeval na vc P)).smul vc p).mono (e := ‖c‖ * ε) (by rw [nc, norm_prime_eq_inv₄, mul_one, mul_comm]; gcongr)
  have e1 := congrArg (aeval T) hP
  simp only [map_mul, map_pow, map_sub, aeval_X, map_one] at e1 ⊢
  replace s : hasOperatorNormLE v L ((T ^ n - 1) ^ (m * N + 1) * (T ^ n' - 1) ^ (m * d) - c • θ) (‖c‖ * ε) := by
    convert s using 1
    generalize (T ^ n - 1) ^ (m * N + 1) = A, (T ^ n' - 1) ^ (m * d) = B
    simp only [hc, _root_.smul_pow, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, pow_succ' θ (m * d)]
    module
  convert c5_ad na (s.le φL φ1) (s'.le γL γ1) using 2
  simp only [← e1, map_add, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, natCast_zsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
  abel
theorem hasOperatorNormLE_derivation_pow_prime_sub (p2 : p ≠ 2) {D δ : Derivation (Qb p) F F} {u : F} {ϱ : Qb p} (sm : IsSmoothWithCoordinate v D L u) (h : hasOperatorNormLE v L δ.toLinearMap 1) (ϱ0 : ϱ ≠ 0) (o : ‖ϱ‖ ≤ 1) (e : δ u = 1 + ϱ • (u - 1)) :
    hasOperatorNormLE v L (δ.toLinearMap ^ p - ϱ ^ (p - 1) • δ.toLinearMap) (p : ℝ)⁻¹ := by
  have o' : ‖ϱ ^ (p - 1)‖ ≤ 1 := (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) o)
  have hn (n : ℕ) : hasOperatorNormLE v L (δ.toLinearMap ^ n) 1 := by simpa using h.pow n
  have N1 := (hn p).sub na ((h.smul vc (ϱ ^ (p - 1))).mono (by simpa only [mul_one] using o'))
  have uL := sm.1.1
  have u1 := sm.1.2.1
  have y1 := h.le uL u1
  have s1 (f b) (fL : f ∈ L) (bL : b ∈ L) (f1 : v f ≤ 1) (n : ℕ) : v ((δ.toLinearMap ^ n) (f * b ^ p) - (δ.toLinearMap ^ n) f * b ^ p) ≤ (p : ℝ)⁻¹ * v b ^ p := by
    induction n with
    | zero => simp only [pow_zero, Module.End.one_apply, sub_self, map_zero]; positivity
    | succ n i =>
      have a1 := (h.2 _ (sub_mem ((hn n).2 _ (mul_mem fL (pow_mem bL p))).1 (mul_mem ((hn n).2 _ fL).1 (pow_mem bL p)))).2.trans ((one_mul _).trans_le i)
      have a2 : v ((δ.toLinearMap ^ n) f * δ (b ^ p)) ≤ (p : ℝ)⁻¹ * v b ^ p := by
        rw [map_mul, δ.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, absoluteValue_prime_eq_inv₂ vc, map_pow, ← pow_sub_one_mul hp.out.ne_zero (v b)]
        refine (mul_le_of_le_one_left (by positivity) ((hn n).le fL f1)).trans ?_
        gcongr
        exact (h.2 b bL).2.trans_eq (one_mul _)
      convert c5_ad na a1 a2 using 2
      simp only [pow_succ', Module.End.mul_apply, Derivation.coeFn_coe, map_sub, Derivation.leibniz, smul_eq_mul]
      ring
  change v (δ u) ≤ 1 at y1
  have e' : δ (δ u) = ϱ • δ u := by nth_rw 1 [e]; simp
  generalize δ u = y at e y1 e'
  have s2 (k n : ℕ) : (δ.toLinearMap ^ n) (y ^ k) = (k * ϱ) ^ n • y ^ k := by
    induction n with
    | zero => simp
    | succ n i =>
      rw [pow_succ', Module.End.mul_apply, i, map_smul, pow_succ, mul_smul, Derivation.coeFn_coe, δ.leibniz_pow, e']
      cases k with
      | zero => simp
      | succ k => rw [mul_smul, Nat.cast_smul_eq_nsmul, smul_eq_mul, mul_smul_comm, Nat.add_sub_cancel, pow_succ y]
  generalize hΔ : δ.toLinearMap ^ p - ϱ ^ (p - 1) • δ.toLinearMap = Δ at N1
  have s3 (i : ℕ) : ∀ k, v (Δ (y ^ k * (ϱ • u) ^ i)) ≤ (p : ℝ)⁻¹ * ‖ϱ‖ ^ p := by
    induction i with
    | zero =>
      intro k
      have := s2 k 1
      rw [pow_one] at this
      rw [pow_zero, mul_one, ← hΔ, LinearMap.sub_apply, LinearMap.smul_apply, s2, this, smul_smul, ← sub_smul, pow_one, mul_left_comm, pow_sub_one_mul hp.out.ne_zero, mul_pow, ← sub_mul,
        absoluteValue_smul_field vc, norm_mul, norm_pow, map_pow]
      refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (v.nonneg _) y1)).trans ?_
      gcongr
      simpa using fermat_norm_intCast_pow_prime_pow_sub_le (p := p) k 1
    | succ i j =>
      intro k
      rw [show y ^ k * (ϱ • u) ^ (i + 1) = y ^ (k + 1) * (ϱ • u) ^ i + (ϱ - 1) • (y ^ k * (ϱ • u) ^ i) by
        rw [pow_succ y, e]; simp only [Algebra.smul_def, map_sub, map_one]; ring, map_add, map_smul]
      refine c5_ad na (j _) ?_
      rw [absoluteValue_smul_field vc]
      exact (mul_le_of_le_one_left (v.nonneg _) (by rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le o (by simp)))).trans (j _)
  have s4 (i : Fin p) : v (Δ (u ^ i.1)) ≤ (p : ℝ)⁻¹ := by
    have := s3 i 0
    rw [pow_zero, one_mul, _root_.smul_pow, map_smul, absoluteValue_smul_field vc, norm_pow, mul_comm] at this
    exact le_of_mul_le_mul_right (this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) o i.2.le) (by positivity))) (pow_pos (norm_pos_iff.2 ϱ0) _)
  obtain ⟨x1, x2⟩ := s0_holds p F v D L p2 na vc u sm
  refine ⟨by positivity, fun a m => ⟨(N1.2 a m).1, ?_⟩⟩
  obtain ⟨b, hb⟩ := (x2 a m).1
  rw [absoluteValue_prime_eq_inv₂ vc, mul_comm] at hb
  have b1 (i) : v (b i) ^ p ≤ v a := (x1 b i).trans (by
    simpa using val_sub_le_of_le na le_rfl (hb.trans (mul_le_of_le_one_left (v.nonneg a) inv_prime_lt_one₄.le)))
  rw [← sub_add_cancel a (∑ i, u ^ i.1 * (b i).1 ^ p), map_add, map_sum, sub_add_cancel]
  refine c5_ad na ((N1.2 _ (sub_mem m (sum_mem fun i _ => mul_mem (pow_mem uL _) (pow_mem (b i).2 _)))).2.trans ((one_mul _).trans_le hb))
    (s0_sum na _ _ (by positivity) fun i _ => le_trans ?_ (mul_le_mul_of_nonneg_left (b1 i) (by positivity)))
  have t := s1 _ _ (pow_mem uL i.1) (b i).2 (by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) u1)
  have t1 := (absoluteValue_smul_field vc (ϱ ^ (p - 1)) _).trans_le ((mul_le_of_le_one_left (v.nonneg _) o').trans (t 1))
  have t2 : v (Δ (u ^ i.1) * (b i).1 ^ p) ≤ (p : ℝ)⁻¹ * v (b i).1 ^ p := by rw [map_mul, map_pow v]; gcongr; exact s4 i
  refine le_of_eq_of_le (congrArg v ?_) (c5_ad na (val_sub_le_of_le na (t p) t1) t2)
  simp only [← hΔ, LinearMap.sub_apply, LinearMap.smul_apply, pow_one, Algebra.smul_def (A := F)]
  ring
end ProPGrothendieck.CurveTowers.T.L
