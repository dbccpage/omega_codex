import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal Matrix

namespace BreuilKisin.FreenessAndGeneration
noncomputable section
variable {p : ℕ} [Fact p.Prime] {N h : ℕ} {P Q : Matrix (Fin N) (Fin N) (B0 p)}

theorem smallB_mul {k l : ℕ} {a b : B0 p} (ha : IsPowMultipleOfAmax p _ k a) (hb : IsPowMultipleOfAmax p _ l b) : IsPowMultipleOfAmax p _ (k + l) (a * b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x * y, by rw [map_mul]; ring⟩
theorem smallB_sum {ι : Type} (s : Finset ι) {k : ℕ} {f : ι → B0 p} (h : ∀ i, IsPowMultipleOfAmax p _ k (f i)) :
    IsPowMultipleOfAmax p _ k (∑ i ∈ s, f i) := by
  choose z hz using h
  exact ⟨∑ i ∈ s, z i, by simp [hz, Finset.mul_sum]⟩
theorem smallB_prime_pow (k : ℕ) : IsPowMultipleOfAmax p ℤ_[p] k ((p : B0 p) ^ k) := ⟨1, by simp⟩
theorem smallB_of_prime_pow_mul {k c : ℕ} {a : B0 p} (h : IsPowMultipleOfAmax p _ (c + k) ((p : B0 p) ^ c * a)) : IsPowMultipleOfAmax p _ k a := by
  obtain ⟨z, e⟩ := h
  exact ⟨z, (isUnit_p_bmaxPlusWithCoefficients.pow c).mul_left_cancel (by rw [e]; ring)⟩
theorem t_pow_padicInt_mem_nonZeroDivisors : tB p ℤ_[p] ^ h ∈ nonZeroDivisors (B0 p) := mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ tBmax_ne_zero)

theorem mem_Mp (e : P * Q = tB p ℤ_[p] ^ h • (1 : Matrix (Fin N) (Fin N) (B0 p))) {x : Fin N → Ainf p}
    (hx : ∀ i, tB p ℤ_[p] ^ h ∣ (Q *ᵥ (iB _ ∘ x)) i) : x ∈ PeriodIntersectionModule P := by
  choose y hy using hx
  refine ⟨y, smul_right_injective _ (pow_ne_zero h (tBmax_ne_zero (p := p))) ?_⟩
  have : Q *ᵥ (iB _ ∘ x) = tB p ℤ_[p] ^ h • y := funext hy
  simp only [← mv_smul, ← this, mulVec_mulVec, e, smul_mulVec, one_mulVec]
theorem Q_mv (e : P * Q = tB p ℤ_[p] ^ h • (1 : Matrix (Fin N) (Fin N) (B0 p))) (y : Fin N → B0 p) :
    Q *ᵥ (P *ᵥ y) = tB p ℤ_[p] ^ h • y := by
  rw [mulVec_mulVec, mul_comm_of_smul t_pow_padicInt_mem_nonZeroDivisors e, smul_mulVec, one_mulVec]

theorem bound (R : T.CoefficientPeriodRingProperties p ℤ_[p]) (e : P * Q = tB p ℤ_[p] ^ h • (1 : Matrix (Fin N) (Fin N) (B0 p))) :
    ∃ c, ∀ (x : Fin N → Ainf p) y, iB _ ∘ x = P *ᵥ y → ∀ i, IsPowMultipleOfAmax p _ 0 ((p : B0 p) ^ c * y i) := by
  obtain ⟨c, hc⟩ := R.tdiv h
  obtain ⟨d, hd⟩ := exists_pow_mul_small_of_finite fun x : Fin N × Fin N => Q x.1 x.2
  refine ⟨c + d, fun x y hy i => hc 0 _ ?_⟩
  have := congrFun (Q_mv e y) i
  rw [← hy, Pi.smul_apply, smul_eq_mul] at this
  rw [mul_left_comm, ← this, pow_add, mul_assoc, zero_add, mulVec, dotProduct, Finset.mul_sum]
  exact smallB_mul (smallB_prime_pow c) (l := 0) (smallB_sum _ fun j => by
    rw [← mul_assoc]; exact smallB_mul (hd (i, j)) (small_zero_iB _))

theorem start (R : T.CoefficientPeriodRingProperties p ℤ_[p]) (e : P * Q = tB p ℤ_[p] ^ h • (1 : Matrix (Fin N) (Fin N) (B0 p))) :
    ∃ (Z : Matrix (Fin N) (Fin N) (Ainf p)) (W : Matrix (Fin N) (Fin N) (B0 p)),
      Z.map (iB _) = P * W ∧ IsUnit W.det := by
  obtain ⟨u, hu⟩ := (t_mu (p := p) (A := ℤ_[p])).pow_pow (n := h)
  obtain ⟨d, hd⟩ := exists_pow_mul_small_of_finite fun x : Fin N × Fin N => u.val * Q x.1 x.2
  choose c r z h1 h2 using fun i j => R.dec h (d + 1) (P i j)
  choose s hs using fun i j => iR_padicInt_surjective₂ (r i j)
  obtain ⟨C, hC⟩ := (Set.finite_range fun x : Fin N × Fin N => c x.1 x.2).bddAbove
  have h3 : ∀ i j, IsPowMultipleOfAmax p _ 1 (((u.val • Q) * Matrix.of z) i j) := fun i j => smallB_of_prime_pow_mul (c := d) (by
    rw [mul_apply, Finset.mul_sum]
    exact smallB_sum _ fun k => by
      rw [← mul_assoc]; simpa using smallB_mul (hd (i, k)) (h1 k j))
  choose w hw using h3
  refine ⟨Matrix.of fun i j => p ^ (C - c i j) * s i j, (p : B0 p) ^ C • (1 - (u.val • Q) * Matrix.of z), ?_, ?_⟩
  · rw [Matrix.mul_smul, mul_sub, ← mul_assoc, Matrix.mul_smul, e, smul_smul, mul_comm u.val, hu]
    ext i j
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hC ⟨(i, j), rfl⟩)
    have := h2 i j
    rw [← hs] at this
    simp only [hk, map_apply, of_apply, Nat.add_sub_cancel_left, map_mul, map_pow, map_natCast, mul_one,
      smul_mul_assoc, one_mul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    exact (congrArg _ this.symm).trans (by rw [pow_add]; exact (mul_assoc _ _ _).symm.trans (by rw [mul_comm (_ ^ k)]; rfl))
  · rw [det_smul]
    refine ((isUnit_p_bmaxPlusWithCoefficients.pow _).pow _).mul ?_
    have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
    obtain ⟨b, hb⟩ := z_unit (Ideal.Quotient.mk (span {(p : AmaxWithCoefficients p ℤ_[p])})) (p : AmaxWithCoefficients p ℤ_[p])
      (fun r => by rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton])
      (1 - (p : AmaxWithCoefficients p ℤ_[p]) • Matrix.of w) (by
        rw [Matrix.map_sub _ (map_sub _), map_smul_one, Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _),
          zero_smul, sub_zero, Matrix.map_one _ (map_zero _) (map_one _)])
    have u1 := (isUnit_det_of_right_inverse hb).map (mB p ℤ_[p])
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub _), map_smul_one,
      Matrix.map_one _ (map_zero _) (map_one _)] at u1
    convert u1
    ext i j
    simpa using hw i j

theorem φΨ (a : Ainf p) : φA (Ψ 1 a) = a := (Φ_eq 1 _).trans (ΦΨ 1 a)

theorem height (R : T.CoefficientPeriodRingProperties p ℤ_[p]) (e : P * Q = tB p ℤ_[p] ^ h • (1 : Matrix (Fin N) (Fin N) (B0 p)))
    (a : GL (Fin N) (B0 p)) (ha : P.map (fB _) = P * a.val) {x} (hx : x ∈ PeriodIntersectionModule P) :
    xi p ^ h • (Ψ 1 ∘ x) ∈ PeriodIntersectionModule P := by
  obtain ⟨y, hy⟩ := hx
  refine mem_Mp e fun i => ?_
  have e1 : Q.map (fB _) * P = ((p : B0 p) * tB p _) ^ h • a⁻¹.val := by
    have := congrArg (·.map (fB ℤ_[p])) (mul_comm_of_smul t_pow_padicInt_mem_nonZeroDivisors e)
    simp only [Matrix.map_mul, map_smul_one, ha, map_pow, t_phi, Matrix.map_one _ (map_zero _) (map_one _)] at this
    rw [← a.mul_inv_cancel_right (_ * P), mul_assoc _ P, this, smul_mul_assoc, one_mul]
  have e2 : fB _ ((Q *ᵥ (iB _ ∘ Ψ 1 ∘ x)) i) = (((p : B0 p) * tB p _) ^ h • (a⁻¹.val *ᵥ y)) i := by
    rw [RingHom.map_mulVec, ← smul_mulVec, ← e1, ← mulVec_mulVec, ← hy]
    congr 1
    exact funext fun j => (mor_i _ _).trans (congrArg _ (φΨ _))
  have := R.mu1 h _ (by
    rw [e2, mul_pow]; exact (dvd_mul_left _ _).mul_right _)
  rw [i_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul, map_pow]
  refine (t_mu.trans (mu_assoc.map (iB ℤ_[p]))).pow_pow.dvd.trans ?_
  rw [map_mul, mul_pow, mul_comm]
  exact mul_dvd_mul_left _ this

theorem cols {Z : Matrix (Fin N) (Fin N) (Ainf p)} (g : ∀ x ∈ PeriodIntersectionModule P, ∃ a, x = Z *ᵥ a)
    (V : Matrix (Fin N) (Fin N) (Ainf p)) (hV : ∀ j, (fun i => V i j) ∈ PeriodIntersectionModule P) : ∃ c, V = Z * c := by
  choose a ha using fun j => g _ (hV j)
  exact ⟨Matrix.of fun i j => a j i, Matrix.ext fun i j => congrFun (ha j) i⟩
theorem col_mem {V : Matrix (Fin N) (Fin N) (Ainf p)} {W} (e : V.map (iB _) = P * W) (j) :
    (fun i => V i j) ∈ PeriodIntersectionModule P := ⟨fun i => W i j, funext fun i => congrFun (congrFun e i) j⟩

theorem _root_.BreuilKisin.farguesModuleFree_of_Rg (hR : T.PeriodRingPropertiesAll p) : T.FarguesModuleFree p := by
  intro N h P Q a e ha
  have R := hR _ coef_padicInt₂
  obtain ⟨c, hc⟩ := bound R e
  obtain ⟨Z₀, W₀, h₀, u₀⟩ := start R e
  obtain ⟨Z, W, h1, g⟩ := gen c hc Z₀ W₀ h₀ u₀
  have e' := mul_comm_of_smul t_pow_padicInt_mem_nonZeroDivisors e
  obtain ⟨d, hd⟩ := cols g Z₀ (col_mem h₀)
  have e1 : W₀ = W * d.map (iB _) := smul_cancel (t_pow_padicInt_mem_nonZeroDivisors (h := h)) (by
    have := congrArg (Q * ·) h₀
    simp only [hd, Matrix.map_mul, h1, ← mul_assoc, e', smul_mul_assoc, one_mul] at this
    exact this.symm)
  rw [e1, det_mul] at u₀
  obtain ⟨X, rfl⟩ := (isUnit_iff_isUnit_det W).2 (isUnit_of_mul_isUnit_left u₀)
  obtain ⟨u, hu⟩ := (t_mu (p := p) (A := ℤ_[p])).pow_pow (n := h)
  obtain ⟨Y, hY⟩ := cols g (mu p ^ h • 1) (col_mem (W := u.val • Q) (by
    rw [Matrix.mul_smul, e, smul_smul, mul_comm u.val, hu, map_smul_one, map_pow,
      Matrix.map_one _ (map_zero _) (map_one _)]; rfl))
  obtain ⟨𝒜, h𝒜⟩ := cols g (Z.map φA) (col_mem (W := a.val * X.val.map (fB _)) (by
    rw [← mul_assoc, ← ha, ← Matrix.map_mul, ← h1]
    exact Matrix.ext fun i j => (mor_i (mφ p _) _).symm))
  obtain ⟨ℬ, hℬ⟩ := cols g (xi p ^ h • Z.map (Ψ 1)) fun j => height R e a ha (col_mem h1 j)
  have m0 : mu p ^ h ∈ nonZeroDivisors (Ainf p) := mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero _ fun e => mu_c0 (p := p) (by rw [e, map_zero]))
  refine ⟨⟨Z, X⁻¹, Y, 𝒜, ℬ.map φA, by rw [h1, Units.mul_inv_cancel_right], g, hY.symm, h𝒜, smul_cancel m0 ?_⟩⟩
  have e2 : Z * (𝒜 * ℬ.map φA) = φA (xi p) ^ h • Z := by
    rw [← mul_assoc, ← h𝒜, ← Matrix.map_mul, ← hℬ]
    ext1 i j
    simp [φΨ]
  have := congrArg (Y * ·) e2
  simp only [← mul_assoc, Matrix.mul_smul, mul_comm_of_smul m0 hY.symm, smul_mul_assoc, one_mul] at this
  rw [this, smul_comm]
end
end BreuilKisin.FreenessAndGeneration
end
section

open PadicHodge Ideal

namespace BreuilKisin.CoefficientPeriodRings
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem Φ_J {N : ℕ} {a : Ainf p} (h : Φ 1 a ∈ J0 p ^ (p * N)) : a ∈ J0 p ^ N := by
  have h1 : Ψ 1 (Φ 1 a) ∈ (span {tm (rt 1 (pb p))} ⊔ span {(p : Ainf p)}) ^ (p * N) :=
    map_mem_pow (Ψ 1) (fun x hx => by
      rw [J0_eq, mem_span_pair] at hx
      obtain ⟨a, b, rfl⟩ := hx
      rw [map_add, map_mul, map_mul, iterFrobeniusInv_teichmuller, map_natCast]
      exact add_mem (mem_sup_right (mem_span_singleton.2 (dvd_mul_left _ _)))
        (mem_sup_left (mem_span_singleton.2 (dvd_mul_left _ _)))) h
  rw [ΨΦ, pow_mul] at h1
  refine Ideal.pow_right_mono (fun x hx => ?_) N h1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  obtain ⟨y, z, -, rfl⟩ := sup_pow_dec (k := k) (x := x) (by convert hx using 2; exact hk.symm)
  refine add_mem (mul_mem_right _ _ ?_) (mul_mem_right _ _ p_mem_J)
  rw [← tiltTeichmuller_pow, ← Nat.succ_eq_add_one, ← hk, tiltRoot_succ_pow, tiltRoot_zero]
  exact tm_pb_mem_J0
theorem mem_ideal_pow_of_frobenius_mem (hA : Coef p A) {N : ℕ} {r : AinfWithCoefficients p A} (h : (mφ p A).R r ∈ CompletedAinfIdeal p A ^ (p * N)) :
    r ∈ CompletedAinfIdeal p A ^ N := by
  obtain ⟨I, _, G, hG, -⟩ := coord_ex hA
  refine (hG.mem _ _).2 fun i => Φ_J ?_
  rw [← co_φ hG, pow_one]
  exact (hG.mem _ _).1 h i
theorem φM_inj (hA : Coef p A) (z : AmaxWithCoefficients p A) (h : (mφ p A).M z = 0) : z = 0 := M_haus fun k => by
  obtain ⟨y, z', e1⟩ := M_dense z k
  obtain ⟨n, hn⟩ := M0_rep y
  obtain ⟨j, -, e2⟩ := hn n le_rfl
  obtain ⟨r, w, e3⟩ := decP (n + k) z'
  have e4 := congrArg (m0 p A) e2
  simp only [map_mul, map_pow, map_natCast, m0_a0] at e4
  have e5 : (p : AmaxWithCoefficients p A) ^ k * (p ^ n * z) =
      p ^ k * (aM p A (j + r) + aM p A (iR p A (tm (pb p))) ^ (n + k) * w) := by
    rw [map_add]; linear_combination p ^ k * e4 + p ^ (k + n) * e1 + p ^ k * e3
  have e6 := amax_p_pow_mul_cancel e5
  have e7 := congrArg (mφ p A).M e6
  rw [map_mul, h, mul_zero, map_add, map_mul, map_pow, φM_i, Mor.M_alg, frobenius_teichmuller_ainf₂, tiltTeichmuller_pow] at e7
  have hb : ∀ N, (p : AmaxWithCoefficients p A) ^ N ∣ aM p A (iR p A (tm (pb p))) ^ N := fun N =>
    pow_dvd_pow_of_dvd (iM_dvd tm_pb_mem_J0) N
  have h1 := aM_dvd' (mem_ideal_pow_of_frobenius_mem hA (N := n + k) (r := j + r) (aM_dvd hA (by
    rw [eq_neg_of_add_eq_zero_left e7.symm, dvd_neg, map_pow, map_pow, ← pow_mul]
    exact (hb _).mul_right _)))
  obtain ⟨u, hu⟩ := dvd_add h1 ((hb (n + k)).mul_right w)
  exact ⟨u, amax_p_pow_mul_cancel (n := n) (by rw [e6, hu]; ring)⟩
theorem phi_inj (hA : Coef p A) : Function.Injective (fB (p := p) A) :=
  (injective_iff_map_eq_zero _).2 fun b h => by
    obtain ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB b
    have := congrArg (fB A) e
    rw [map_mul, h, mul_zero, Mor.B_alg] at this
    rw [φM_inj hA z (amax_to_bmaxPlus_injective (by rw [map_zero]; exact this.symm)), map_zero] at e
    exact eq_of_prime_pow_mul_eq (n := n) (by rw [e, mul_zero])
theorem surjR (hA : Coef p A) (h : ℕ) (r : AinfWithCoefficients p A) : ∃ w, (mφ p A).R w - p ^ h * w = r := by
  obtain ⟨I, c, hc⟩ := exists_completedAinf_tilt_coordinates hA (p : A) dvd_rfl
  have := isAdicComplete_span_p (p := p) (A := A)
  obtain ⟨w, hw⟩ := solve_iter (p : AinfWithCoefficients p A)
    ((mφ p A).R.toAddMonoidHom - AddMonoidHom.mulLeft ((p : AinfWithCoefficients p A) ^ h))
    (fun x => by simp [mul_sub, mul_left_comm]) (fun _ => True) (fun a _ => by
      suffices ∃ b, c ((mφ p A).R b - p ^ h * b - a) = 0 by
        obtain ⟨b, hb⟩ := this
        obtain ⟨a', e⟩ := (hc.ker _).1 hb
        refine ⟨b, -a', trivial, ?_⟩
        rw [map_natCast] at e
        change a = (mφ p A).R b - p ^ h * b + _
        linear_combination -e
      rcases h with _ | h
      · obtain ⟨K, hK⟩ := z_as (q := (1 : Fl p)) one_ne_zero
        choose v h1 h2 using hK
        obtain ⟨b, hb⟩ := hc.surj (fun i => v (c a i)) fun k =>
          (hc.null a (K + k)).subset fun i hi h => hi (h2 _ _ h)
        refine ⟨b, funext fun i => ?_⟩
        rw [pow_zero, one_mul, map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, hc.phi, hb, h1]
        simp
      · obtain ⟨b, hb⟩ := hc.surj (fun i => rt 1 (c a i)) fun k =>
          (hc.null a (k * p ^ 1)).subset fun i hi h => hi (by
            have := map_dvd (rt 1) h
            rwa [pow_mul, tiltRoot_apply_pow] at this)
        refine ⟨b, funext fun i => ?_⟩
        have h0 : c (p ^ (h + 1) * b) = 0 := (hc.ker _).2 (by
          rw [map_natCast]; exact (dvd_pow_self _ h.succ_ne_zero).mul_right _)
        rw [map_sub, map_sub, h0, sub_zero, Pi.sub_apply, hc.phi, hb, tiltRoot_succ_pow, tiltRoot_zero]
        simp) r trivial
  exact ⟨w, hw.symm⟩
theorem exists_frobenius_sub_pow_mul_eq_pow_mul (hA : Coef p A) (h : ℕ) (z : AmaxWithCoefficients p A) :
    ∃ w, (mφ p A).M w - p ^ h * w = p ^ (2 * h + 1) * z := by
  obtain ⟨r, u, e⟩ := decP (h + 1) z
  obtain ⟨w, hw⟩ := surjR hA h (p ^ h * r)
  obtain ⟨X, hX⟩ := ex_X (A := A) (tm_pb_mem_J0 (p := p))
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := Nat.exists_eq_add_of_le' (Fact.out : p.Prime).two_le
  have := isAdicComplete_MA_span_p (p := p) (A := A)
  set α := (X * (p * X) ^ k) ^ (h + 1)
  obtain ⟨v, hv⟩ := solve_iter (p : AmaxWithCoefficients p A)
    ((AddMonoidHom.mulLeft (p * α)).comp (mφ p A).M.toAddMonoidHom - AddMonoidHom.id _)
    (fun x => by simp [mul_sub, mul_left_comm]) (fun _ => True)
    (fun a _ => ⟨-a, α * (mφ p A).M a, trivial, by simp [mul_assoc]⟩) u trivial
  change u = p * α * (mφ p A).M v - v at hv
  refine ⟨aM p A w + aM p A (iR p A (tm (pb p))) ^ (h + 1) * v, ?_⟩
  have e1 := congrArg (aM p A) hw
  simp only [map_sub, map_mul, map_pow, map_natCast] at e1
  have e2 : ((p * X) ^ p) ^ (h + 1) = (p * X) ^ (h + 1) * p ^ h * (p * α) := by
    rw [show (p * X) ^ p = (p * X) * p * (X * (p * X) ^ k) from (congrArg (fun n : ℕ => (p * X) ^ n) hk).trans (by ring), mul_pow, mul_pow]
    ring
  rw [map_add, map_mul, map_pow, φM_i, Mor.M_alg, frobenius_teichmuller_ainf₂, tiltTeichmuller_pow, map_pow, map_pow, ← hX, e2]
  rw [← hX] at e
  linear_combination e1 - p ^ h * e - (p * X) ^ (h + 1) * p ^ h * hv
theorem surj (hA : Coef p A) (h : ℕ) : ∃ c, ∀ b, IsPowMultipleOfAmax p A c b → ∃ w, IsPowMultipleOfAmax p A 0 w ∧
    xiD p A ^ h ∣ io hA w ∧ fB A w - (p : BmaxPlusWithCoefficients p A) ^ h * w = b := by
  obtain ⟨c, hc⟩ := exists_frobenius_eigenvector_amax_xi_pow_dvd_sub hA h
  refine ⟨c + h + (2 * h + 1), ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := exists_frobenius_sub_pow_mul_eq_pow_mul hA h z
  obtain ⟨r, w', e⟩ := M_decP h w
  obtain ⟨y, h1, h2⟩ := hc r
  refine ⟨mB p A (p ^ c * (p ^ h * w) - y), ⟨_, by rw [pow_zero, one_mul]⟩, ?_, ?_⟩
  · rw [e]
    simp only [map_sub, map_mul, map_add, map_pow, map_natCast, io_mB_aM_eq_rD]
    change xiD p A ^ h ∣ _ * (_ + xiD p A ^ h * _) - _
    convert dvd_sub (dvd_mul_right _ (p ^ c * io hA (mB p A w'))) h2 using 1; ring
  · have := congrArg (mB p A) hw
    rw [Mor.B_alg]
    simp only [map_sub, map_mul, map_pow, map_natCast, h1] at this ⊢
    linear_combination p ^ (c + h) * this
end
end BreuilKisin.CoefficientPeriodRings

namespace BreuilKisin
open CoefficientPeriodRings
theorem rg (p : ℕ) [Fact p.Prime] : T.PeriodRingPropertiesAll p := fun A _ _ hA =>
  { dec := dec, tdiv := tdiv hA, mu_int := mu_int hA
    tcrit := fun h b e => t_pow_dvd_of_xi_pow_dvd_frobenius hA h b fun m => by rw [coe_bmaxToDeRham_eq_iota, RingHom.coe_pow]; exact e m
    mu1 := CoefficientPeriodRings.mu1 hA, dvdOfTeichmullerDvd := teichmuller_dvd_of_dvd_image hA, bdd := bdd hA, phi_inj := phi_inj hA,
    xi_div := xi_div hA, loss := loss hA, loss' := loss' hA
    surj := fun h => by simpa only [coe_bmaxToDeRham_eq_iota] using surj hA h }
end BreuilKisin
end
section

open PadicHodge Ideal
open scoped TensorProduct Classical

namespace BreuilKisin.CoefficientPeriodRings
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem coord_of (hA : Coef p A) {I : Type} (e : I → A) (lam : I → A →ₗ[ℤ_[p]] ℤ_[p])
    (h1 : ∀ i j, lam i (e j) = if j = i then 1 else 0)
    (h2 : ∀ k a, ∃ f : I →₀ ℤ_[p], (p : A) ^ k ∣ a - Finsupp.linearCombination ℤ_[p] e f) :
    ∃ c : AinfWithCoefficients p A →+ I → Ainf p, T.IsCoord p A e c := by
  have := A_complete (p := p)
  have := (isCpl_algebraMap_JA_JR (p := p) (A := A)).complete
  let l : I → A →ₗ[ℤ_[p]] Ainf p := fun i => (Algebra.linearMap _ _).comp (lam i)
  have hl : ∀ i j, l i (e j) = if j = i then 1 else 0 := fun i j => by
    simp [l, h1, apply_ite (algebraMap ℤ_[p] (Ainf p))]
  obtain ⟨G, hG⟩ := ex_G l (AlgHom.id _ _) (J0 p) fun _ h => h
  have D : ∀ r k, ∃ s, r - algebraMap _ _ (cE e s) ∈ CompletedAinfIdeal p A ^ k ∧ ∀ i, G r i - s i ∈ J0 p ^ k := by
    intro r k
    obtain ⟨x, hx⟩ := isCpl_algebraMap_JA_JR.dense r k
    obtain ⟨s, y, rfl⟩ := exists_eq_cE_add_tmul_mul e _ (h2 k) x
    have h : r - algebraMap _ _ (cE e s) ∈ CompletedAinfIdeal p A ^ k := by
      rw [map_add, map_mul, alg_tmul, map_one, mul_one, map_pow, map_natCast] at hx
      convert add_mem hx (mul_mem_right (algebraMap _ _ y) _ (pow_mem_pow p_mem_completedAinfIdeal k)) using 1; ring
    exact ⟨s, h, fun i => by simpa [cT_cE_of_dual_family e l _ hl] using hG i k r _ h⟩
  have mem : ∀ r k, r ∈ CompletedAinfIdeal p A ^ k ↔ ∀ i, G r i ∈ J0 p ^ k := fun r k => ⟨hG.mem, fun h => by
    obtain ⟨s, a, b⟩ := D r k
    convert add_mem a (algebraMap_cE_mem_JR_pow e (s := s) fun i => by simpa using sub_mem (h i) (b i)) using 1; ring⟩
  have inj : Function.Injective G := (injective_iff_map_eq_zero G).2 fun r h =>
    haus_eq (CompletedAinfIdeal p A) fun k => (mem r k).2 fun i => by simp [h]
  have Ga : ∀ a i, G (aR p A a) i = algebraMap _ _ (lam i a) := fun a i => by
    rw [coeffToCompletedAinf_eq_tmul_one, hG.alg, cT_tmul_eq_mul]; simp [l]
  have lL : ∀ i f, lam i (Finsupp.linearCombination ℤ_[p] e f) = f i := fun i f => by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g a b => simp [a, b]
    | single j z => simp [h1, Finsupp.single_apply]
  have lp : ∀ {k a} i, (p : A) ^ k ∣ a → (p : ℤ_[p]) ^ k ∣ lam i a := by
    rintro k _ i ⟨c, rfl⟩
    exact ⟨lam i c, by rw [← smul_eq_mul ((p : ℤ_[p]) ^ k), ← map_smul]; simp [Algebra.smul_def]⟩
  have Lp : ∀ {k} {f : I →₀ ℤ_[p]}, (∀ i, (p : ℤ_[p]) ^ k ∣ f i) →
      (p : A) ^ k ∣ Finsupp.linearCombination ℤ_[p] e f := fun h => by
    rw [Finsupp.linearCombination_apply]
    exact Finset.dvd_sum fun i _ => by
      simp only [Algebra.smul_def]; exact Dvd.dvd.mul_right (by simpa using map_dvd (algebraMap _ A) (h i)) _
  refine ⟨G, ⟨inj, hG.lin, fun m hm => hG.mor m hm m.f m.hf (fun i a => m.f.commutes _)
    fun _ => rfl, fun r k => ?_, fun b hb => (hG.surj e hl (fun _ h => h) b hb).imp fun _ => funext,
    fun i => ?_, fun r => ⟨fun h => ?_, ?_⟩, mem⟩⟩
  · obtain ⟨s, -, hs⟩ := D r k
    refine s.support.finite_toSet.subset fun i hi => ?_
    by_contra h
    exact hi (by simpa [Finsupp.notMem_support_iff.1 h] using hs i)
  · funext j
    rw [Ga, h1, Pi.single_apply]; simp [apply_ite (algebraMap ℤ_[p] (Ainf p)), eq_comm]
  · choose z hz using h
    have H : ∀ k, ∃ f : I →₀ ℤ_[p], ∀ i, (p : ℤ_[p]) ^ k ∣ z i - f i := fun k => by
      obtain ⟨s, -, hs⟩ := D r k
      refine ⟨Finsupp.onFinset s.support (fun i => if i ∈ s.support then z i else 0)
        fun i hi => by by_contra h; simp only [h, if_false, ne_eq, not_true] at hi, fun i => ?_⟩
      by_cases h : i ∈ s.support
      · simp only [Finsupp.onFinset_apply, h, if_true, sub_self, dvd_zero]
      · simp only [Finsupp.onFinset_apply, h, if_false, sub_zero]
        exact p_pow_dvd_of_algebraMap_mem_ainfIdeal_pow (by simpa [Finsupp.notMem_support_iff.1 h, hz] using hs i)
    choose f hf using H
    have := hA.2
    have := padicInt_isAdicComplete_span_p (p := p)
    obtain ⟨a, ha⟩ := prec_dvd (p : A) (fun k => Finsupp.linearCombination ℤ_[p] e (f k)) fun k => by
      rw [← map_sub]
      exact Lp fun i => by simpa using dvd_sub (hf k i) ((pow_dvd_pow _ k.le_succ).trans (hf _ i))
    refine ⟨a, inj (funext fun i => ?_)⟩
    rw [hz, Ga]
    refine congrArg _ (sub_eq_zero.1 (haus_dvd (p : ℤ_[p]) fun k => ?_))
    simpa [lL] using dvd_sub (hf k i) (lp i (ha k))
  · rintro ⟨a, rfl⟩ i
    exact ⟨_, Ga a i⟩
theorem isAdicComplete_of_finite_padicInt [Module.Finite ℤ_[p] A] : IsAdicComplete (span {(p : A)}) A := by
  have hs : ∀ (n : ℕ) (y : A), (p : A) ^ n * y = (p : ℤ_[p]) ^ n • y := fun n y => by
    simp [Algebra.smul_def]
  refine complete_of _ (fun x hx => ?_) fun x hx => ?_
  · refine (IsHausdorff.of_isLocalRing (span {(p : ℤ_[p])}) A (by
      rw [Ne, span_singleton_eq_top]; exact PadicInt.prime_p.not_isUnit)).haus x fun n => ?_
    obtain ⟨y, rfl⟩ := mem_span_singleton_pow_iff_pow_dvd.1 (hx n)
    rw [SModEq.zero, hs]
    exact Submodule.smul_mem_smul (pow_mem_pow (mem_span_singleton_self _) n) trivial
  · obtain ⟨k, T, hT⟩ := Module.Finite.exists_fin' ℤ_[p] A
    have := padicInt_isAdicComplete_span_p (p := p)
    have := z_pi (ι := Fin k) (p : ℤ_[p])
    choose d hd using fun n => mem_span_singleton_pow_iff_pow_dvd.1 (hx n (n + 1) n.le_succ)
    choose b hb using fun n => hT (d n)
    obtain ⟨L, hL⟩ := sum_lim (fun _ : Fin k => (p : ℤ_[p])) b
    have ht : ∀ (n : ℕ) y, T ((fun _ : Fin k => (p : ℤ_[p])) ^ n * y) = p ^ n * T y := fun n y => by
      rw [hs, ← map_smul]; rfl
    refine ⟨x 0 - T L, fun n => mem_span_singleton_pow_iff_pow_dvd.2 ?_⟩
    obtain ⟨c, hc⟩ := hL n
    refine ⟨T c, ?_⟩
    rw [hc, map_add, map_sum, ht]
    simp only [ht, hb, ← hd, Finset.sum_range_sub']
    ring
theorem coef_of_isFiniteFlatAlgebra (h : FF p A) : Coef p A := by
  obtain ⟨_, _⟩ := h
  refine ⟨fun a ha => ?_, isAdicComplete_of_finite_padicInt⟩
  have : (p : ℤ_[p]) • a = 0 := by simpa [Algebra.smul_def] using ha
  exact (smul_eq_zero.1 this).resolve_left PadicInt.prime_p.ne_zero
theorem isFiniteFlatAlgebra_of_basis {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A) : FF p A :=
  ⟨.of_basis e, .of_basis e⟩
theorem bas_coord {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A) : ∃ c, T.IsCoord p A e c :=
  coord_of (coef_of_isFiniteFlatAlgebra (isFiniteFlatAlgebra_of_basis e)) e e.coord (fun i j => by simp [Finsupp.single_apply])
    fun k a => ⟨e.repr a, by simp⟩
theorem exists_eq_iR₂ (r : AinfWithCoefficients p ℤ_[p]) : ∃ a, r = iR p _ a := by
  obtain ⟨I, e, c, h, -⟩ := coord_ex (G.coef_padicInt₂ (p := p))
  have := G.coord_fin h (Algebra.linearMap ℤ_[p] ℚ_[p]) Subtype.val_injective
  have := Fintype.ofFinite I
  refine ⟨∑ i, c r i * algebraMap _ _ (e i), (G.coord_sum h r).trans ?_⟩
  simp [← aR_alg]
section
variable {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
variable (A) in
abbrev integralPeriodBaseChange : AmaxWithCoefficients p ℤ_[p] →+* AmaxWithCoefficients p A := (mx (Algebra.ofId ℤ_[p] A)).M
variable (A) in
abbrev oB : BmaxPlusWithCoefficients p ℤ_[p] →+* BmaxPlusWithCoefficients p A := (mx (Algebra.ofId ℤ_[p] A)).B
def LatticeCoordinateMap : (Fin d → AmaxWithCoefficients p ℤ_[p]) →+ AmaxWithCoefficients p A where
  toFun b := ∑ i, aM p A (aR p A (e i)) * integralPeriodBaseChange A (b i)
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
theorem FM_eq_sum (b) : LatticeCoordinateMap e b = ∑ i, aM p A (aR p A (e i)) * integralPeriodBaseChange A (b i) := rfl
theorem FM_mul_left (x b) : LatticeCoordinateMap e (fun i => x * b i) = integralPeriodBaseChange A x * LatticeCoordinateMap e b := by
  simp [FM_eq_sum, Finset.mul_sum, mul_left_comm]
theorem oM_aM_iR (a) : integralPeriodBaseChange A (aM p _ (iR p _ a)) = aM p A (iR p A a) := by
  rw [Mor.M_alg, Mor.morphism_map_ainf]; rfl
theorem FM_aM_iR (a : Fin d → Ainf p) :
    LatticeCoordinateMap e (fun i => aM p _ (iR p _ (a i))) = aM p A (∑ i, iR p A (a i) * aR p A (e i)) := by
  simp [FM_eq_sum, oM_aM_iR, mul_comm]
theorem p_dvd_of_p_dvd_FM (b) (h : (p : AmaxWithCoefficients p A) ∣ LatticeCoordinateMap e b) (i) : (p : AmaxWithCoefficients p ℤ_[p]) ∣ b i := by
  obtain ⟨c, hc⟩ := bas_coord e
  choose y b' hy using fun i => M_dense (b i) 1
  choose n hn using fun i => M0_rep (y i)
  choose j _ hj using fun i => hn i (Finset.univ.sup n) (Finset.le_sup (Finset.mem_univ i))
  choose a ha using fun i => exists_eq_iR₂ (j i)
  set m := Finset.univ.sup n
  have e1 : LatticeCoordinateMap e (fun i => aM p _ (iR p _ (a i))) = p ^ m * (LatticeCoordinateMap e b - p * LatticeCoordinateMap e b') := by
    rw [← map_natCast (integralPeriodBaseChange A), ← FM_mul_left, ← map_sub, ← map_pow, ← FM_mul_left]
    refine congrArg _ (funext fun i => ?_)
    have := congrArg (m0 p _) (hj i)
    simp only [map_mul, map_pow, map_natCast, m0_a0] at this
    rw [← ha, ← this, Pi.sub_apply]
    linear_combination - p ^ m * hy i
  have h1 := (hc.mem _ _).1 (aM_dvd (coef_of_isFiniteFlatAlgebra (isFiniteFlatAlgebra_of_basis e)) (k := m + 1) (by
    rw [← FM_aM_iR, e1, pow_succ]; exact mul_dvd_mul_left _ (dvd_sub h (dvd_mul_right _ _)))) i
  rw [G.coord_c hc] at h1
  have h2 := map_dvd (m0 p _) (M0_dvd' (hj i) (ha i ▸ iR_mem_JR_pow h1))
  rw [pow_one, map_natCast] at h2
  rw [sub_eq_iff_eq_add.1 (hy i), pow_one]
  exact dvd_add (dvd_mul_right _ _) h2
theorem bijective_FM : Function.Bijective (LatticeCoordinateMap e) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => funext fun i => M_haus fun k => ?_, fun z => ?_⟩
  · induction k generalizing b with
    | zero => simp
    | succ k ih =>
      choose b' h using p_dvd_of_p_dvd_FM e b (hb ▸ dvd_zero _)
      rw [h, pow_succ']
      refine mul_dvd_mul_left _ (ih b' (amax_eq_zero_of_p_mul_eq_zero₃ _ ?_))
      rw [← map_natCast (integralPeriodBaseChange A), ← FM_mul_left, ← hb]
      exact congrArg _ (funext h).symm
  · obtain ⟨c, hc⟩ := bas_coord e
    have := isAdicComplete_MA_span_p (p := p) (A := A)
    have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
    have := z_pi (ι := Fin d) (p : AmaxWithCoefficients p ℤ_[p])
    have hT : integralPeriodBaseChange A (TM p _) = TM p A := amax_p_pow_mul_cancel (n := 1) (by
      rw [pow_one, p_mul_TM_eq_aM_xR, ← map_natCast (integralPeriodBaseChange A), ← map_mul, p_mul_TM_eq_aM_xR, oM_aM_iR])
    have h0 : ∀ r, ∃ b, aM p A r = LatticeCoordinateMap e b := fun r => ⟨_, by rw [FM_aM_iR, ← G.coord_sum hc]⟩
    obtain ⟨b, hb⟩ := z_surj (fun _ : Fin d => (p : AmaxWithCoefficients p ℤ_[p])) (p : AmaxWithCoefficients p A) (LatticeCoordinateMap e)
      (fun x => by rw [← map_natCast (integralPeriodBaseChange A), ← FM_mul_left]; rfl) (fun _ => True) (fun s _ => by
        obtain ⟨y, s', h⟩ := M_dense s 1
        obtain ⟨b, hb⟩ := M0_ind JR_eq_span_p_sup_span_xi p_mul_TM_eq_aM_xR (fun z => ∃ b, z = LatticeCoordinateMap e b) h0 (by
          rintro r _ ⟨b, rfl⟩
          obtain ⟨b', h⟩ := h0 r
          exact ⟨b' + fun i => TM p _ * b i, by rw [map_add, FM_mul_left, h, hT]⟩) y
        exact ⟨b, s', trivial, by rw [← hb]; linear_combination h⟩) z trivial
    exact ⟨b, hb.symm⟩
def PeriodRingCoordinateMap : (Fin d → BmaxPlusWithCoefficients p ℤ_[p]) →+ BmaxPlusWithCoefficients p A where
  toFun b := ∑ i, aB A (e i) * oB A (b i)
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
theorem FB_eq_sum (b) : PeriodRingCoordinateMap e b = ∑ i, aB A (e i) * oB A (b i) := rfl
theorem periodRingCoordinateMap_mul (x b) : PeriodRingCoordinateMap e (fun i => x * b i) = oB A x * PeriodRingCoordinateMap e b := by
  simp [FB_eq_sum, Finset.mul_sum, mul_left_comm]
theorem FB_mB (b) : PeriodRingCoordinateMap e (fun i => mB p _ (b i)) = mB p A (LatticeCoordinateMap e b) := by
  simp only [FB_eq_sum, FM_eq_sum, map_sum, map_mul, Mor.B_alg]; rfl
theorem bijective_FB : Function.Bijective (PeriodRingCoordinateMap e) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => funext fun i => ?_, fun y => ?_⟩
  · choose n z h using fun i => exists_p_pow_mul_eq_mB (b i)
    set m := Finset.univ.sup n
    have h1 : ∀ i, mB p ℤ_[p] ((p : AmaxWithCoefficients p ℤ_[p]) ^ (m - n i) * z i) = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ m * b i := fun i => by
      rw [map_mul, map_pow, map_natCast, ← h, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]
    have h2 := FB_mB e fun i => (p : AmaxWithCoefficients p ℤ_[p]) ^ (m - n i) * z i
    simp only [h1] at h2
    rw [periodRingCoordinateMap_mul, hb, mul_zero, ← map_zero (mB p A), ← map_zero (LatticeCoordinateMap e)] at h2
    have h3 := congrFun ((bijective_FM e).1 (amax_to_bmaxPlus_injective h2)) i
    exact eq_of_prime_pow_mul_eq (n := m) (by rw [← h1, ← h3]; simp)
  · obtain ⟨n, z, h⟩ := exists_p_pow_mul_eq_mB y
    obtain ⟨b, rfl⟩ := (bijective_FM e).2 z
    obtain ⟨u, hu⟩ := ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow n).exists_left_inv
    refine ⟨fun i => u * mB p _ (b i), ?_⟩
    have := congrArg (oB A) hu
    rw [map_mul, map_pow, map_natCast, map_one] at this
    rw [periodRingCoordinateMap_mul, FB_mB, ← h, ← mul_assoc, this, one_mul]
end
end
end BreuilKisin.CoefficientPeriodRings

namespace BreuilKisin
open CoefficientPeriodRings
theorem fn (p : ℕ) [Fact p.Prime] : T.Fn p := fun A _ _ h => ⟨coef_of_isFiniteFlatAlgebra h, fun d e => by
  obtain ⟨c, hc⟩ := bas_coord e
  refine ⟨⟨fun a b h => ?_, fun r => ⟨c r, ?_⟩⟩, bijective_FM e, bijective_FB e, ?_⟩
  · rw [← G.coord_c hc a, ← G.coord_c hc b]; simpa only [mul_comm] using congrArg c h
  · simpa only [mul_comm] using (G.coord_sum hc r).symm
  · have : (fun b : Fin d → BdRPlus p => ∑ i, coeffAinfToBdRPlus p A (aR p A (e i)) * jD p A (b i)) = G.cD e :=
      funext fun b => Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact this ▸ ⟨G.cD_injective hc (coef_of_isFiniteFlatAlgebra h), G.deRhamCoord_surjective hc⟩⟩
end BreuilKisin
end
section

open PadicHodge Ideal Matrix
open scoped TensorProduct Classical

namespace BreuilKisin.CoefficientPeriodRings
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem smul_cancel {B : Type} [CommRing B] {n m : Type} {t : B} (ht : t ∈ nonZeroDivisors B)
    {X Y : Matrix n m B} (h : t • X = t • Y) : X = Y := by
  ext i j
  exact (mul_cancel_left_mem_nonZeroDivisors ht).1 (congrFun (congrFun h i) j)
theorem mul_swap {B : Type} [CommRing B] {n : ℕ} {t : B} (ht : t ∈ nonZeroDivisors B)
    {P Q : Matrix (Fin n) (Fin n) B} (h : P * Q = t • (1 : Matrix _ _ _)) :
    Q * P = t • (1 : Matrix _ _ _) := by
  have hd : P.det ∈ nonZeroDivisors B := by
    have := congrArg det h
    rw [det_mul, det_smul, det_one, mul_one] at this
    exact (mul_mem_nonZeroDivisors.1 (this ▸ pow_mem ht _)).1
  refine smul_cancel hd ?_
  calc P.det • (Q * P) = P.adjugate * (P * Q) * P := by
        rw [← Matrix.mul_assoc, adjugate_mul]; simp
    _ = _ := by rw [h]; simp [adjugate_mul, smul_comm t]
theorem dual_abs {B : Type} [CommRing B] {n : ℕ} {t c c' : B} (ht : t ∈ nonZeroDivisors B)
    (σ : B →+* B) {P Q R R' : Matrix (Fin n) (Fin n) B} (h : P * Q = t • (1 : Matrix _ _ _))
    (hσ : σ t = c * t) (hc : c' * c = 1) (hR : R * R' = 1) (e : R * P.map σ = P) :
    (c' • R'ᵀ) * Qᵀ.map σ = Qᵀ := by
  have h1 : P.map σ * Q.map σ = (c * t) • (1 : Matrix _ _ _) := by
    rw [← Matrix.map_mul, h, ← hσ]; ext i j; simp [one_apply, apply_ite σ]
  have h2 : Q.map σ = c • (Q * R) := smul_cancel ht (by
    calc t • Q.map σ = Q * (R * P.map σ) * Q.map σ := by rw [e, mul_swap ht h]; simp
      _ = Q * R * (P.map σ * Q.map σ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp [smul_smul, mul_comm])
  rw [transpose_map, h2, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul,
    ← transpose_mul, Matrix.mul_assoc, hR, Matrix.mul_one]
theorem aB_alg (z : ℤ_[p]) : aB A (algebraMap _ _ z) = W.zB p A z := congrArg (rB p A) (aR_alg z)
theorem tw_val {n : ℕ} (a : ℤ) (ρ : Γ p → GL (Fin n) A) (g : Γ p) : (tw a ρ g).val.map (aB (p := p) A) =
    W.zB p A (cyclotomicCharacter (Qp p) p g.toRingEquiv ^ a).val • (ρ g).val.map (aB A) := by
  ext i j
  have : ∀ (u : Aˣ) (X : GL (Fin n) A), (GeneralLinearGroup.scalar _ u * X).val i j = u * X.val i j :=
    fun u X => by simp [GeneralLinearGroup.scalar]
  rw [map_apply, tw, this, map_mul, Matrix.smul_apply, ← aB_alg]; rfl
theorem dual (hA : Coef p A) {n h : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A}
    (e : IsCrystallineWithBasis H ρ h) : IsCrystallineWithBasis H (dualCyclotomicTwist h ρ) h := by
  obtain ⟨P, Q, h1, h2⟩ := e
  have ht : tB p A ^ h ∈ nonZeroDivisors _ := pow_mem (PadicHodge.max A hA).t_nzd h
  refine ⟨Qᵀ, Pᵀ, fun g hg => ?_, by rw [← transpose_mul, h2]; simp⟩
  rw [dualCyclotomicTwist, tw_val]
  refine dual_abs ht (gB A g) h2 (c := W.zB p A (chi g) ^ h) (R' := (ρ g)⁻¹.val.map (aB A))
    (by rw [map_pow, W.σ_t, mul_pow]) ?_ (W.map_inv_mul _ _) (h1 g hg)
  rw [← map_pow, ← map_mul, chi, ← Units.val_pow_eq_pow_val, ← Units.val_mul, _root_.zpow_neg, _root_.zpow_natCast,
    inv_mul_cancel, Units.val_one, map_one]

theorem res_abs {B B' : Type} [CommRing B] [CommRing B'] {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (o : B →+* B') (c : (J → B) ≃+ (I → B'))
    (hc : ∀ b y, c (b • y) = o b • c y) : ∃ r : Matrix I I B' →+* Matrix J J B,
      (∀ P y, c (r P *ᵥ y) = P *ᵥ c y) ∧
      ∀ P X, (∀ j, c (fun i => X i j) = P *ᵥ c (Pi.single j 1)) → r P = X := by
  let r (P : Matrix I I B') : Matrix J J B := of fun i j => c.symm (P *ᵥ c (Pi.single j 1)) i
  have h1 : ∀ P X, (∀ j, c (fun i => X i j) = P *ᵥ c (Pi.single j 1)) → r P = X := fun P X h => by
    ext i j; simp [r, ← h]
  have h2 : ∀ P y, c (r P *ᵥ y) = P *ᵥ c y := fun P y => by
    have e1 : r P *ᵥ y = ∑ j, y j • c.symm (P *ᵥ c (Pi.single j 1)) := by
      ext i; simp [r, mulVec, dotProduct, mul_comm]
    have e2 : y = ∑ j, y j • (Pi.single j 1 : J → B) := by
      ext i; simp [Pi.single_apply]
    rw [e1]; nth_rw 2 [e2]
    simp only [map_sum, hc, mulVec_sum, mulVec_smul, AddEquiv.apply_symm_apply]
  have h3 : ∀ (X : Matrix J J B) j, (fun i => X i j) = X *ᵥ Pi.single j 1 := fun X j => by
    ext i; simp
  refine ⟨⟨⟨⟨r, h1 _ _ fun j => ?_⟩, fun P Q => h1 _ _ fun j => ?_⟩, h1 _ _ fun j => ?_,
    fun P Q => h1 _ _ fun j => ?_⟩, h2, h1⟩
  · rw [h3, one_mulVec, one_mulVec]
  · rw [h3, ← mulVec_mulVec, h2, h2, mulVec_mulVec]
  · rw [h3, zero_mulVec, zero_mulVec, map_zero]
  · rw [h3, add_mulVec, map_add, h2, h2, add_mulVec]
theorem oB_aB (z : ℤ_[p]) : oB A (aB _ z) = aB (p := p) A (algebraMap _ _ z) := by
  rw [RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl
theorem aB_inj (hA : Coef p A) : Function.Injective (aB (p := p) A) := (completedAinf_to_bmaxPlus_injective hA).comp (coeffToCompletedAinf_injective hA)
def cu (n d : ℕ) (B : Type) [Add B] : (Fin (n * d) → B) ≃+ (Fin n → Fin d → B) where
  toFun y i k := y (finProdFinEquiv (i, k))
  invFun x j := x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  left_inv y := funext fun j => congrArg y (finProdFinEquiv.apply_symm_apply j)
  right_inv x := by funext i k; simp only [Equiv.symm_apply_apply]
  map_add' _ _ := rfl
theorem res (n d : ℕ) (e : Module.Basis (Fin d) ℤ_[p] A) :
    ∃ (r : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A) →+* Matrix (Fin (n * d)) (Fin (n * d)) (Z.B0 p))
      (r₀ : Matrix (Fin n) (Fin n) A →+* Matrix (Fin (n * d)) (Fin (n * d)) ℤ_[p])
      (c : (Fin (n * d) → Z.B0 p) ≃+ (Fin n → BmaxPlusWithCoefficients p A)),
      (∀ y i, c y i = ∑ k, aB A (e k) * (mx (Algebra.ofId ℤ_[p] A)).B (y (finProdFinEquiv (i, k)))) ∧
      (∀ P y, c (r P *ᵥ y) = P *ᵥ c y) ∧ (∀ a, r (a.map (aB A)) = (r₀ a).map (aB ℤ_[p])) ∧
      (∀ P g, r (P.map (gB A g)) = (r P).map (gB _ g)) ∧ (∀ P, r (P.map (fB A)) = (r P).map (fB _)) ∧
      ∀ b : Z.B0 p, r ((mx (Algebra.ofId ℤ_[p] A)).B b • (1 : Matrix _ _ _)) = b • 1 := by
  let c : (Fin (n * d) → Z.B0 p) ≃+ (Fin n → BmaxPlusWithCoefficients p A) :=
    (cu n d _).trans
      (AddEquiv.piCongrRight fun _ => AddEquiv.ofBijective (PeriodRingCoordinateMap e) (bijective_FB e))
  let c₀ : (Fin (n * d) → ℤ_[p]) ≃+ (Fin n → A) :=
    (cu n d _).trans
      (AddEquiv.piCongrRight fun _ => e.equivFun.symm.toAddEquiv)
  have hc : ∀ y i, c y i = ∑ k, aB A (e k) * oB A (y (finProdFinEquiv (i, k))) := fun _ _ => rfl
  have hc₀ : ∀ y i, c₀ y i = ∑ k, y (finProdFinEquiv (i, k)) • e k :=
    fun _ _ => e.equivFun_symm_apply _
  have hl : ∀ (b : Z.B0 p) y, c (b • y) = oB A b • c y := fun b y => by
    ext i; simp [hc, Finset.mul_sum, mul_left_comm]
  obtain ⟨r, h1, h2⟩ := res_abs (oB A) c hl
  obtain ⟨r₀, k1, -⟩ := res_abs (algebraMap ℤ_[p] A) c₀ fun b y => by
    ext i; simp [hc₀, Finset.mul_sum, Algebra.smul_def, mul_assoc]
  have h3 : ∀ {B : Type} [CommRing B] (X : Matrix (Fin (n * d)) (Fin (n * d)) B) j,
      (fun i => X i j) = X *ᵥ Pi.single j 1 := fun X j => by ext i; simp
  have hs : ∀ {B B' : Type} [CommRing B] [CommRing B'] (f : B →+* B') (j : Fin (n * d)),
      f ∘ (Pi.single j 1 : _ → B) = Pi.single j 1 := fun f j => by
    ext i; simp [Pi.single_apply, apply_ite f]
  have hm : ∀ (m : Mor p A A) (m' : Mor p ℤ_[p] ℤ_[p]), (∀ a, m.B (aB A a) = aB A a) →
      (∀ b, oB A (m'.B b) = m.B (oB A b)) → ∀ P, r (P.map m.B) = (r P).map m'.B := by
    intro m m' a b P
    have e1 : ∀ y, c (m'.B ∘ y) = m.B ∘ c y := fun y => by
      ext i; simp only [hc, Function.comp, map_sum, map_mul, a, b]
    refine h2 _ _ fun j => ?_
    change c (m'.B ∘ fun i => r P i j) = _
    rw [e1, h3, h1]
    conv_rhs => rw [← hs m'.B j, e1]
    ext i; exact RingHom.map_mulVec _ _ _ _
  refine ⟨r, r₀, c, hc, h1, fun a => h2 _ _ fun j => ?_,
    fun P g => hm _ _ (W.σ_a g) (coeffMap_galois_comm _ g) P, hm _ _ (fun a => ?_) (coeffMap_frobenius_comm _),
    fun b => h2 _ _ fun j => ?_⟩
  · have e1 : ∀ y, c (aB _ ∘ y) = aB A ∘ c₀ y := fun y => by
      ext i; simp only [hc, hc₀, Function.comp, oB_aB, map_sum, Algebra.smul_def, map_mul, mul_comm]
    change c (aB _ ∘ fun i => r₀ a i j) = _
    rw [e1, h3, k1, ← hs (aB (p := p) ℤ_[p]) j, e1]
    ext i; exact RingHom.map_mulVec _ _ _ _
  · rw [RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl
  · rw [h3, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec, hl]
end
end BreuilKisin.CoefficientPeriodRings
end
section

open PadicHodge Ideal Matrix
open scoped TensorProduct Classical

namespace BreuilKisin.CoefficientPeriodRings
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem loc_surj (s : Localization.Away (p : A)) :
    ∃ (n : ℕ) (a : A), (p : Localization.Away (p : A)) ^ n * s = algebraMap A _ a := by
  obtain ⟨⟨r, _, n, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers (p : A)) s
  exact ⟨n, r, by simpa [mul_comm] using e⟩
theorem loc_unit : IsUnit (p : Localization.Away (p : A)) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : A)) (p : A)
theorem isSemisimpleRing_localization_away_of_isReduced [Module.Finite ℤ_[p] A] [IsReduced A] : IsSemisimpleRing (Localization.Away (p : A)) := by
  set S := Localization.Away (p : A)
  let j : ℤ_[p] →+* S := (algebraMap A S).comp (algebraMap _ _)
  let q : ℚ_[p] →+* S := IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (g := j) fun y => by
    obtain ⟨n, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero y.2) PadicInt.irreducible_p
    rw [e, map_mul, map_pow, map_natCast]
    exact (u.isUnit.map j).mul (loc_unit.pow n)
  have hq : ∀ z : ℤ_[p], q (algebraMap _ _ z) = j z := IsLocalization.lift_eq _
  letI := q.toAlgebra
  obtain ⟨k, T, hT⟩ := Module.Finite.exists_fin' ℤ_[p] A
  have : Module.Finite ℚ_[p] S := ⟨⟨Finset.univ.image fun i => algebraMap A S (T (Pi.single i 1)),
    eq_top_iff.2 fun s _ => by
      obtain ⟨n, a, e⟩ := loc_surj s
      obtain ⟨y, rfl⟩ := hT a
      have hp : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      rw [← Submodule.smul_mem_iff _ hp, Algebra.smul_def, map_pow, map_natCast, e,
        pi_eq_sum_univ' y, map_sum, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, Algebra.smul_def, map_mul]
      change j (y i) * _ ∈ _
      rw [← hq]
      exact Submodule.smul_mem _ (algebraMap _ ℚ_[p] (y i)) (Submodule.subset_span
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))⟩⟩
  have := IsArtinianRing.of_finite ℚ_[p] S
  exact IsArtinianRing.isSemisimpleRing_of_isReduced S
theorem ex_ret {S F : Type} [CommRing S] [IsSemisimpleRing S] [CommRing F] (φ : S →+* F) {s : S}
    (h : φ s ≠ 0) : ∃ r : F →+ S, (∀ a y, r (φ a * y) = a * r y) ∧ s * r 1 ≠ 0 := by
  letI := φ.toAlgebra
  obtain ⟨K, hK⟩ := exists_isCompl (LinearMap.ker (Algebra.linearMap S F))
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property ((Algebra.linearMap S F).comp K.subtype)
    (by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ← Submodule.disjoint_iff_comap_eq_bot]
      exact hK.disjoint.symm) K.subtype
  refine ⟨r.toAddMonoidHom, fun a y => r.map_smul a y, fun e => h ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hK.sup_eq_top ▸ Submodule.mem_top (x := s))
  have h1 : φ a = 0 := ha
  have h2 : r (φ b) = b := LinearMap.congr_fun hr ⟨b, hb⟩
  have h3 : r (φ (a + b) * 1) = (a + b) * r 1 := r.map_smul (a + b) 1
  rw [mul_one, map_add, h1, zero_add, h2] at h3
  rw [map_add, h1, zero_add, h3.trans e, map_zero]
theorem ex_ψ {O : Type} [CommRing O] [Algebra ℤ_[p] O] {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] O)
    (x : A →ₐ[ℤ_[p]] O) (r : O →+ BmaxPlusWithCoefficients p A) (hr : ∀ a o, r (x a * o) = aB A a * r o)
    (hg : ∀ g o, gB A g (r o) = r o) : ∃ ψ : BmaxPlusWithCoefficients p O →+ BmaxPlusWithCoefficients p A, ψ 1 = r 1 ∧
      (∀ b y, ψ (oB O b * y) = oB A b * ψ y) ∧ (∀ a y, ψ (aB O (x a) * y) = aB A a * ψ y) ∧
      ∀ g y o, ψ (gB O g y * aB O o) = gB A g (ψ (y * aB O o)) := by
  let c := AddEquiv.ofBijective (PeriodRingCoordinateMap e) (bijective_FB e)
  let χ : (Fin d → BmaxPlusWithCoefficients p ℤ_[p]) →+ BmaxPlusWithCoefficients p A :=
    ⟨⟨fun b => ∑ k, r (e k) * oB A (b k), by simp⟩, fun a b => by simp [mul_add, Finset.sum_add_distrib]⟩
  let ψ := χ.comp c.symm.toAddMonoidHom
  have h0 : ∀ b, ψ (PeriodRingCoordinateMap e b) = ∑ k, r (e k) * oB A (b k) := fun b => congrArg χ (c.symm_apply_apply b)
  have h1 : ∀ b y, ψ (oB O b * y) = oB A b * ψ y := fun b y => by
    obtain ⟨b', rfl⟩ := (bijective_FB e).2 y
    rw [← periodRingCoordinateMap_mul, h0, h0]; simp [Finset.mul_sum, mul_left_comm]
  have h2 : ∀ o, ψ (aB O o) = r o := fun o => by
    have : aB O o = PeriodRingCoordinateMap e fun k => aB _ (e.repr o k) := by
      nth_rw 1 [← e.sum_repr o]
      simp only [FB_eq_sum, oB_aB, map_sum, Algebra.smul_def, map_mul, mul_comm]
    rw [this, h0]
    nth_rw 2 [← e.sum_repr o]
    simp only [oB_aB, map_sum, Algebra.smul_def, ← x.commutes, hr, mul_comm (r _)]
  have h3 : ∀ o b, ψ (aB O o * oB O b) = r o * oB A b := fun o b => by
    rw [mul_comm, h1, h2, mul_comm]
  refine ⟨ψ, by rw [← h2, map_one (aB O)], h1, fun a y => ?_, fun g y o => ?_⟩
  · obtain ⟨b', rfl⟩ := (bijective_FB e).2 y
    simp only [FB_eq_sum, Finset.mul_sum, map_sum, ← mul_assoc, ← map_mul (aB O), h3, hr]
  · obtain ⟨b', rfl⟩ := (bijective_FB e).2 y
    have ha : ∀ o, gB O g (aB O o) = aB O o := W.σ_a g
    simp only [FB_eq_sum, Finset.sum_mul, map_sum, map_mul (gB O g), ha, ← coeffMap_galois_comm,
      mul_right_comm _ _ (aB O o), ← map_mul (aB O), h3, map_mul (gB A g), hg]
theorem pts (n h : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A) (hA : FF p A)
    (hx : ∀ a : A, a ≠ 0 → ∃ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E),
      FiniteDimensional ℚ_[p] E ∧ x a ≠ 0 ∧ TPowMemSpanInvariants H (psh x.toRingHom ρ) h) : TPowMemSpanInvariants H ρ h := by
  have : IsReduced A := ⟨fun a ha => by
    by_contra h0
    obtain ⟨E, x, -, h1, -⟩ := hx a h0
    exact h1 (ha.map x).eq_zero⟩
  have := hA.1
  have := isSemisimpleRing_localization_away_of_isReduced (p := p) (A := A)
  set S := Localization.Away (p : A)
  let j : S →+* BmaxPlusWithCoefficients p A := IsLocalization.Away.lift (p : A) (g := aB A) (by simpa using isUnit_p_bmaxPlusWithCoefficients)
  have hj : ∀ a, j (algebraMap A S a) = aB A a := IsLocalization.Away.lift_eq _ _
  let V : Set (Fin n → BmaxPlusWithCoefficients p A) := {v | ∀ g ∈ H, (ρ g).val.map (aB A) *ᵥ (gB A g ∘ v) = v}
  let 𝔞 : Ideal S :=
    { carrier := {s | ∀ l, (j s * tB p A ^ h) • Pi.single l 1 ∈ Submodule.span (BmaxPlusWithCoefficients p A) V}
      zero_mem' := fun l => by simp
      add_mem' := fun a b l => by rw [map_add, add_mul, add_smul]; exact add_mem (a l) (b l)
      smul_mem' := fun c s a l => by
        rw [smul_eq_mul, map_mul, mul_assoc, mul_smul]; exact Submodule.smul_mem _ _ (a l) }
  have h1 : (1 : S) ∈ 𝔞 := by
    obtain ⟨𝔟, h𝔟⟩ := exists_isCompl 𝔞
    suffices 𝔟 = ⊥ by
      have e := h𝔟.sup_eq_top
      rw [this, sup_bot_eq] at e
      exact e ▸ Submodule.mem_top
    refine eq_bot_iff.2 fun s hs => ?_
    by_contra h0
    obtain ⟨m, a, e⟩ := loc_surj s
    obtain ⟨E, x, _, hxa, d, P, Q, hP, hQ⟩ := hx a fun h => h0 (by
      rw [h, map_zero] at e; exact (loc_unit.pow m).mul_right_eq_zero.1 e)
    let φ : S →+* Qp p := IsLocalization.Away.lift (p : A)
      (g := (OE E).val.toRingHom.comp x.toRingHom) (by simpa using G.natCast_p_ne_zero_algClosure)
    have hφ : ∀ a, φ (algebraMap A S a) = x a := IsLocalization.Away.lift_eq _ _
    obtain ⟨r, r1, r2⟩ := ex_ret φ (s := algebraMap A S a) (by rw [hφ]; simpa using hxa)
    refine r2 (h𝔟.disjoint.le_bot ⟨mul_mem_left _ _ fun l => ?_,
      mul_mem_right _ _ (e ▸ mul_mem_left _ _ hs)⟩)
    let b := Module.finBasis ℤ_[p] (OE E)
    obtain ⟨ψ, p1, p2, p3, p4⟩ := ex_ψ b x (j.toAddMonoidHom.comp (r.comp (OE E).val.toAddMonoidHom))
      (fun a o => by
        change j (r (x a * o)) = aB A a * j (r o)
        rw [← hφ, r1, map_mul, hj])
      (fun g o => by
        change gB A g (j (r o)) = j (r o)
        obtain ⟨k, c, e⟩ := loc_surj (r o)
        have e1 := congrArg j e
        rw [hj, map_mul, map_pow, map_natCast] at e1
        refine eq_of_prime_pow_mul_eq (n := k) ?_
        have e2 := congrArg (gB A g) e1
        rw [map_mul, map_pow, map_natCast] at e2
        rw [e1, e2]; exact W.σ_a g c)
    choose q hq using fun i => (bijective_FB b).2 (Q i l)
    have e1 : (j (r 1) * tB p A ^ h) • Pi.single l 1 =
        ∑ i, ∑ k, oB A (q i k) • fun m => ψ (P m i * aB _ (b k)) := by
      ext m
      have e2 := congrArg ψ (congrFun (congrFun hQ m) l)
      rw [Matrix.smul_apply, smul_eq_mul, ← coeffMap_period_t (Algebra.ofId _ _), ← map_pow, p2, map_pow, coeffMap_period_t,
        mul_apply] at e2
      simp only [← hq, FB_eq_sum, Finset.mul_sum, map_sum, ← mul_assoc] at e2
      simp only [mul_comm _ (oB (OE E) _), p2] at e2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e2, one_apply, Pi.single_apply]
      split_ifs
      · rw [p1, mul_one, mul_comm]; rfl
      · simp
    rw [e1]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span fun g hg => funext fun m => ?_)
    rw [← congrFun (congrFun (hP g hg) m) i, mul_apply, Finset.sum_mul, map_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [mul_assoc]
    exact (congrArg (aB A ((ρ g).val m m') * ·) (p4 g (P m' i) (b k)).symm).trans (p3 _ _).symm
  choose T h2 h3 using fun l => Submodule.mem_span_finite_of_mem_span (h1 l)
  let U := Finset.univ.biUnion T
  let v : Fin U.card → Fin n → BmaxPlusWithCoefficients p A := fun i => U.equivFin.symm i
  have h4 : ∀ l, ∃ c : Fin U.card → BmaxPlusWithCoefficients p A, ∑ i, c i • v i = tB p A ^ h • Pi.single l 1 := fun l => by
    rw [← Submodule.mem_span_range_iff_exists_fun]
    refine Submodule.span_mono (fun y hy => ?_) (by simpa using h3 l)
    exact ⟨U.equivFin ⟨y, Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hy⟩⟩, by simp [v]⟩
  choose c hc using h4
  refine ⟨U.card, of fun m i => v i m, of fun i l => c l i, fun g hg => ?_, ?_⟩
  · ext m i
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 (U.equivFin.symm i).2
    exact congrFun (h2 l hl g hg) m
  · ext m l
    simpa [mul_apply, mul_comm, one_apply, Pi.single_apply] using congrFun (hc l) m
end
end BreuilKisin.CoefficientPeriodRings

namespace BreuilKisin
open CoefficientPeriodRings
theorem ops (p : ℕ) [Fact p.Prime] : T.Ops p :=
  ⟨fun _ _ _ _ _ _ _ hA => dual hA, fun _ _ _ => res, fun _ _ _ => pts⟩
end BreuilKisin
end
section

open PadicHodge Ideal MvPolynomial
open scoped Classical

namespace BreuilKisin.CoefficientPeriodRings
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {m : ℕ}
variable (E m) in
abbrev τT : MvPolynomial (Fin m) (OE E) →+* Tate E m := algebraMap _ _
theorem completion_T : IsAdicCompletionMap (τT E m) (span {(p : MvPolynomial (Fin m) (OE E))}) (span {τT E m p}) :=
  isAdicCompletionMap_span _
theorem T_dense (a : Tate E m) (k : ℕ) : ∃ f, (p : Tate E m) ^ k ∣ a - τT E m f := by
  simpa [mem_span_singleton_pow_iff_pow_dvd] using completion_T.dense a k
theorem prime_cast_ne_zero_integers : (p : OE E) ≠ 0 := fun h => G.natCast_p_ne_zero_algClosure (p := p) (by
  rw [← map_natCast (OE E).val, h, map_zero])
theorem mvPolynomial_eq_zero_of_prime_mul_eq_zero {O : Type} [CommRing O] [IsDomain O] (h : (p : O) ≠ 0) (x : MvPolynomial (Fin m) O)
    (e : p * x = 0) : x = 0 := (mul_eq_zero.1 e).resolve_left (by rwa [← map_natCast C, C_eq_zero])
theorem krull {O B : Type} [CommRing O] [IsNoetherianRing O] [IsAdicComplete (span {(p : O)}) O]
    [CommRing B] [Algebra O B] (s : Set B) (hs : s.Finite) (x : B)
    (h : ∀ n : ℕ, ∃ y ∈ Submodule.span O s, x = p ^ n * y) : x = 0 := by
  have : Module.Finite O (Submodule.span O s) := .span_of_finite _ hs
  obtain ⟨y, hy, e⟩ := h 0
  rw [pow_zero, one_mul] at e
  subst e
  have := (IsHausdorff.of_le_jacobson (span {(p : O)}) (Submodule.span O s)
    (IsAdicComplete.le_jacobson_bot _)).haus ⟨_, hy⟩ fun n => by
      obtain ⟨z, hz, e⟩ := h n
      rw [SModEq.zero, show (⟨_, hy⟩ : Submodule.span O s) = (p : O) ^ n • ⟨_, hz⟩ from
        Subtype.ext (by simpa [Algebra.smul_def] using e)]
      exact Submodule.smul_mem_smul (pow_mem_pow (mem_span_singleton_self _) n) trivial
  exact congrArg Subtype.val this
theorem T_coef : Coef p (Tate E m) := by
  have h1 := (completion_T (E := E) (m := m)).nzd (mvPolynomial_eq_zero_of_prime_mul_eq_zero prime_cast_ne_zero_integers)
  have h2 := (completion_T (E := E) (m := m)).complete
  rw [map_natCast] at h1 h2
  exact ⟨h1, h2⟩
theorem T_ext {C : Type} [CommRing C] [IsAdicComplete (span {(p : C)}) C]
    (g : MvPolynomial (Fin m) (OE E) →+* C) : ∃ F : Tate E m →+* C, ∀ f, F (τT E m f) = g f := by
  obtain ⟨F, hF⟩ := ext_ring (τT E m) p g p T_dense fun n r h => by
    simpa using map_dvd g (mem_span_singleton_pow_iff_pow_dvd.1 (completion_T.mem r n (by simpa [mem_span_singleton_pow_iff_pow_dvd] using h)))
  exact ⟨F, fun f => sub_eq_zero.1 (haus_dvd (p : C) fun n => hF n _ _ (by simp))⟩
theorem oT_eq_tauT_C (a : OE E) : integersToTateAlgebra E m a = τT E m (C a) := rfl
theorem T_alg {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (c : Fin m → A)
    (hA : Coef p A) : ∃ F : Tate E m →ₐ[ℤ_[p]] A, F.comp (integersToTateAlgebra E m) = o ∧ (∀ i, F (sT E m i) = c i) ∧
      ∀ f, F (τT E m f) = eval₂Hom o.toRingHom c f := by
  have := hA.2
  obtain ⟨F, hF⟩ := T_ext (eval₂Hom o.toRingHom c)
  have h : ∀ a, F (integersToTateAlgebra E m a) = o a := fun a => by rw [oT_eq_tauT_C, hF]; simp
  exact ⟨⟨F, fun z => by rw [← (integersToTateAlgebra E m).commutes]; exact (h _).trans (o.commutes z)⟩,
    AlgHom.ext h, fun i => (hF _).trans (by simp), hF⟩
theorem T_nil [FiniteDimensional ℚ_[p] E] {B : Type} [CommRing B] (o : OE E →+* B) (b : Fin m → B)
    (hb : ∀ i, IsNilpotent (b i)) : ∃ F : Tate E m →+* B, F.comp (integersToTateAlgebra E m).toRingHom = o ∧
      (∀ i, F (sT E m i) = b i) ∧ Bdd o F := by
  let := o.toAlgebra
  let S := Algebra.adjoin (OE E) (Set.range b)
  have : Module.Finite (OE E) S := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range b) (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := hb i
    exact ⟨Polynomial.X ^ n, Polynomial.monic_X_pow n, by simpa using hn⟩)
  let : Algebra ℤ_[p] S := ((algebraMap (OE E) S).comp (algebraMap ℤ_[p] (OE E))).toAlgebra
  have : IsScalarTower ℤ_[p] (OE E) S := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite ℤ_[p] S := .trans (OE E) S
  have := isAdicComplete_of_finite_padicInt (p := p) (A := S)
  obtain ⟨F, hF⟩ := T_ext (eval₂Hom (algebraMap (OE E) S)
    fun i => ⟨b i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
  obtain ⟨k, T, hT⟩ := Module.Finite.exists_fin' (OE E) S
  refine ⟨S.val.toRingHom.comp F, RingHom.ext fun a => ?_, fun i => ?_, k,
    fun i => T (Pi.single i 1), fun a => ?_⟩
  · change (F (τT E m (C a)) : B) = _
    rw [hF, eval₂Hom_C]; rfl
  · change (F (τT E m (X i)) : B) = _
    rw [hF, eval₂Hom_X']
  · obtain ⟨c, hc⟩ := hT (F a)
    refine ⟨c, ?_⟩
    change (F a : B) = _
    rw [← hc]
    nth_rw 1 [pi_eq_sum_univ' c]
    simp only [map_sum, map_smul, AddSubmonoidClass.coe_finset_sum]
    rfl
theorem bounded_hom_ext_of_eq_on_generators [FiniteDimensional ℚ_[p] E] {B : Type} [CommRing B] (o : OE E →+* B)
    (F F' : Tate E m →+* B) (h : F.comp (integersToTateAlgebra E m).toRingHom = o) (h' : F'.comp (integersToTateAlgebra E m).toRingHom = o)
    (b : Bdd o F) (b' : Bdd o F') (e : ∀ i, F (sT E m i) = F' (sT E m i)) : F = F' := by
  let := o.toAlgebra
  obtain ⟨k, b, hb⟩ := b
  obtain ⟨k', b', hb'⟩ := b'
  let L := Submodule.span (OE E) (Set.range b ∪ Set.range b')
  have hL : ∀ a, F a - F' a ∈ L := fun a => by
    obtain ⟨c, hc⟩ := hb a
    obtain ⟨c', hc'⟩ := hb' a
    rw [hc, hc']
    exact sub_mem (Submodule.sum_mem _ fun i _ => L.smul_mem (c i) (Submodule.subset_span (.inl ⟨i, rfl⟩)))
      (Submodule.sum_mem _ fun i _ => L.smul_mem (c' i) (Submodule.subset_span (.inr ⟨i, rfl⟩)))
  have h1 : F.comp (τT E m) = F'.comp (τT E m) :=
    ringHom_ext (fun a => RingHom.congr_fun (h.trans h'.symm) a) e
  have : IsNoetherianRing (OE E) := .of_finite ℤ_[p] _
  have := (integers_isCoefficientRing E).2
  ext a
  refine sub_eq_zero.1 (krull (p := p) (O := OE E) _
    ((Set.finite_range b).union (Set.finite_range b')) _ fun n => ?_)
  obtain ⟨f, w, hw⟩ := T_dense a n
  refine ⟨_, hL w, ?_⟩
  have : F (τT E m f) = F' (τT E m f) := RingHom.congr_fun h1 f
  rw [sub_eq_iff_eq_add.1 hw]
  simp only [map_add, map_mul, map_pow, map_natCast, this]; ring
variable (p) in
def mZ : Ideal (OE (⊤ : PadicCoeffField p)) where
  carrier := {x | ‖(x : Qp p)‖ < 1}
  zero_mem' := by simp
  add_mem' := fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
  smul_mem' := fun c x h => by
    change ‖(c * x : Qp p)‖ < 1
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right c.2.2 (norm_nonneg _) h
instance : (mZ p).IsPrime where
  ne_top' := (ne_top_iff_one _).2 fun h => by
    have h1 : ‖(1 : Qp p)‖ < 1 := h
    simp at h1
  mem_or_mem' := fun {x y} h => by
    by_contra h'
    rw [not_or] at h'
    have h1 : ‖x.1 * y.1‖ < 1 := h
    rw [norm_mul] at h1
    exact h1.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.1 h'.1) (not_lt.1 h'.2))
instance : Infinite (OE (⊤ : PadicCoeffField p) ⧸ mZ p) := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have := Fintype.ofFinite (OE (⊤ : PadicCoeffField p) ⧸ mZ p)
  choose s hs using Ideal.Quotient.mk_surjective (I := mZ p)
  obtain ⟨v, h1, h2⟩ := generic1 (Finset.univ.image fun q => (s q : Qp p))
  have h3 : ‖v - s (Ideal.Quotient.mk _ ⟨v, trivial, h1⟩)‖ < 1 :=
    Ideal.Quotient.eq.1 (hs (Ideal.Quotient.mk _ ⟨v, trivial, h1⟩)).symm
  rw [h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))] at h3
  exact h3.not_ge (le_max_left _ _)
theorem ex_pt (f : MvPolynomial (Fin m) (OE E)) (hf : ¬ (p : MvPolynomial (Fin m) (OE E)) ∣ f) :
    ∃ c : Fin m → OE (⊤ : PadicCoeffField p), ‖(p : ℂ_[p])‖ < ‖eval₂Hom (OE E).val.toRingHom (fun i => c i) f‖ := by
  obtain ⟨d, hd, h1⟩ := f.support.exists_max_image (fun d => ‖(f.coeff d).1‖)
    (support_nonempty.2 fun h => hf (h ▸ dvd_zero _))
  have h2 : ∀ d', ‖(f.coeff d').1‖ ≤ ‖(f.coeff d).1‖ := fun d' => by
    by_cases h : d' ∈ f.support
    · exact h1 _ h
    · simp [notMem_support_iff.1 h]
  have h0 : f.coeff d ≠ 0 := mem_support_iff.1 hd
  have h0' : (f.coeff d).1 ≠ 0 := fun h => h0 (Subtype.ext h)
  have h3 : ‖(p : ℂ_[p])‖ < ‖(f.coeff d).1‖ := by
    by_contra! h
    refine hf ?_
    rw [← map_natCast C, C_dvd_iff_dvd_coeff]
    exact fun d' => by simpa using (p_pow_dvd_integers_iff_norm_le E 1 _).2 (by simpa using (h2 d').trans h)
  obtain ⟨g, hg⟩ := (C_dvd_iff_dvd_coeff (f.coeff d) f).2 fun d' =>
    ⟨⟨(f.coeff d').1 / (f.coeff d).1, div_mem (f.coeff d').2.1 (f.coeff d).2.1, by
      rw [norm_div]; exact div_le_one_of_le₀ (h2 d') (norm_nonneg _)⟩,
      Subtype.ext (by simp [mul_div_cancel₀ _ h0'])⟩
  have h4 : g.coeff d = 1 := by
    have := congrArg (·.coeff d) hg
    rw [coeff_C_mul] at this
    exact mul_left_cancel₀ h0 (by rw [← this, mul_one])
  let q := (Ideal.Quotient.mk (mZ p)).comp (inc (le_top : E ≤ ⊤)).toRingHom
  obtain ⟨x, hx⟩ : ∃ x, eval x (map q g) ≠ 0 := by
    by_contra! h
    have := congrArg (·.coeff d) (MvPolynomial.funext (q := 0) (by simpa using h) : map q g = 0)
    simp [coeff_map, h4] at this
  choose c hc using fun i => Ideal.Quotient.mk_surjective (x i)
  refine ⟨c, ?_⟩
  let ev := eval₂Hom (inc (le_top : E ≤ ⊤)).toRingHom c
  have e1 : (Ideal.Quotient.mk (mZ p)).comp ev = (eval x).comp (map q) :=
    ringHom_ext (fun a => by simp [ev, q]) fun i => by simp [ev, hc]
  have e2 : (OE ⊤).val.toRingHom.comp ev = eval₂Hom (OE E).val.toRingHom fun i => c i :=
    ringHom_ext (fun a => by simp [ev, inc]; rfl) fun i => by simp [ev]
  have h5 : ¬ ‖(ev g : Qp p)‖ < 1 := fun h => hx
    ((RingHom.congr_fun e1 g).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h))
  rw [hg, map_mul, eval₂Hom_C, ← e2, norm_mul]
  exact h3.trans_le (le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 h5))
theorem T_sep [FiniteDimensional ℚ_[p] E] : Sep (integersToTateAlgebra E m) fun _ _ => True := fun a ha => by
  have := (T_coef (E := E) (m := m)).2
  have h : ∃ N, ¬ (p : Tate E m) ^ (N + 1) ∣ a := by
    by_contra! h
    exact ha (haus_dvd (p : Tate E m) fun n => (pow_dvd_pow _ n.le_succ).trans (h n))
  obtain ⟨a', e⟩ : (p : Tate E m) ^ Nat.find h ∣ a := by
    rcases e : Nat.find h with _ | N
    · simp
    · exact not_not.1 (Nat.find_min h (m := N) (by omega))
  obtain ⟨f, w, hw⟩ := T_dense a' 1
  rw [pow_one, sub_eq_iff_eq_add] at hw
  obtain ⟨c, hc⟩ := ex_pt f fun h' => Nat.find_spec h (by
    rw [pow_succ]
    refine Dvd.dvd.trans (mul_dvd_mul_left _ ?_) e.symm.dvd
    exact hw ▸ dvd_add (dvd_mul_right _ _) (by simpa using map_dvd (τT E m) h'))
  let E' := E ⊔ IntermediateField.adjoin ℚ_[p] (Set.range fun i => (c i : Qp p))
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range fun i => (c i : Qp p))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have fin : FiniteDimensional ℚ_[p] E' := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨x, h1, -, h2⟩ := T_alg (m := m) (inc (le_sup_left : E ≤ E'))
    (fun i => ⟨c i, (le_sup_right : _ ≤ E') (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩), (c i).2.2⟩)
    (integers_isCoefficientRing E')
  refine ⟨E', le_sup_left, x, fin, h1, fun h0 => ?_, trivial⟩
  rw [e, map_mul, map_pow, map_natCast, hw, map_add, map_mul, map_natCast] at h0
  have h3 := (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ prime_cast_ne_zero_integers)
  have h4 := (p_pow_dvd_integers_iff_norm_le E' 1 (x (τT E m f))).1 ⟨-x w, by linear_combination h3⟩
  have e2 : (OE E').val.toRingHom.comp (x.toRingHom.comp (τT E m)) =
      eval₂Hom (OE E).val.toRingHom fun i => c i :=
    ringHom_ext (fun a => by simp [h2, inc]; rfl) fun i => by simp [h2]
  rw [← e2] at hc
  exact hc.not_ge (by simpa using h4)
end
end BreuilKisin.CoefficientPeriodRings

namespace BreuilKisin
open CoefficientPeriodRings
theorem tat (p : ℕ) [Fact p.Prime] : T.TateAlgebraProperties₃ p := fun _ _ _ =>
  ⟨T_coef, T_sep, fun _ _ o b _ h => T_nil o b h, fun _ _ o F F' _ => bounded_hom_ext_of_eq_on_generators o F F',
    fun _ _ _ o c h => let ⟨F, a, b, _⟩ := T_alg o c h; ⟨F, a, b⟩⟩
end BreuilKisin
end
