import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TwistClasses.Orthogonality
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.RootsOfUnity
noncomputable section
open Classical Matrix Filter Asymptotics
namespace PadicSections.G.PairingAsymptotics
open PadicSections.G.FunctionFieldLanglands HE LocalSystemEquidistribution FrobeniusDegreeDensity FrobeniusElementExistence₄ GenericPurity
def ExponentiallySmallSequences : Submodule ℤ (ℕ → ℂ) where
  carrier := {f | ∃ r : ℝ, 0 < r ∧ r < 1 ∧ f =O[atTop] fun n => r ^ n}
  zero_mem' := ⟨1 / 2, by norm_num, by norm_num, isBigO_zero _ _⟩
  add_mem' := fun ⟨r, a, b, c⟩ ⟨s, a', b', c'⟩ => by
    have k : ∀ u : ℝ, 0 < u → u ≤ max r s → (fun n : ℕ => u ^ n) =O[atTop] fun n => max r s ^ n := fun u h h' => .of_norm_le fun n => by
      rw [Real.norm_of_nonneg (by positivity)]; gcongr
    exact ⟨max r s, lt_max_of_lt_left a, max_lt b b', (c.trans (k r a (le_max_left _ _))).add (c'.trans (k s a' (le_max_right _ _)))⟩
  smul_mem' := fun m f ⟨r, a, b, c⟩ => ⟨r, a, b, c.const_smul_left m⟩
def UnitPowerSpanModSmall : Submodule ℤ (ℕ → ℂ) := Submodule.span ℤ ((fun (x : ℂ) (n : ℕ) => x ^ n) '' {x | ‖x‖ = 1}) ⊔ ExponentiallySmallSequences
theorem ap_pow {x : ℂ} (h : ‖x‖ ≤ 1) : (fun n : ℕ => x ^ n) ∈ UnitPowerSpanModSmall := by
  rcases h.eq_or_lt with e | e
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, e, rfl⟩)
  · refine Submodule.mem_sup_right ⟨max ‖x‖ (1 / 2), by positivity, max_lt e (by norm_num), .of_norm_le fun n => ?_⟩
    rw [norm_pow]; gcongr; exact le_max_left _ _
theorem ap_mul {w : ℂ} (h : ‖w‖ ≤ 1) {f} (hf : f ∈ UnitPowerSpanModSmall) : (fun n : ℕ => w ^ n * f n) ∈ UnitPowerSpanModSmall := by
  have : UnitPowerSpanModSmall ≤ UnitPowerSpanModSmall.comap (LinearMap.mulLeft ℤ fun n : ℕ => w ^ n) := by
    refine sup_le (Submodule.span_le.2 ?_) fun f ⟨r, a, b, c⟩ => Submodule.mem_sup_right ⟨r, a, b, .trans (isBigO_of_le _ ?_) c⟩
    · rintro _ ⟨x, hx, rfl⟩
      have := ap_pow (x := w * x) (by rw [norm_mul, hx, mul_one]; exact h)
      simp only [mul_pow] at this
      exact this
    · intro n
      show ‖w ^ n * f n‖ ≤ _
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)
  exact this hf
theorem ap_near {f g : ℕ → ℂ} (hg : g ∈ UnitPowerSpanModSmall) {C r : ℝ} (a : 0 < r) (b : r < 1) (h : ∀ n, 1 ≤ n → ‖f n - g n‖ ≤ C * r ^ n) : f ∈ UnitPowerSpanModSmall := by
  rw [← sub_add_cancel f g]
  refine add_mem (Submodule.mem_sup_right ⟨r, a, b, .of_bound C ?_⟩) hg
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity)]; exact h n hn
theorem ap_congr {f g : ℕ → ℂ} (hg : g ∈ UnitPowerSpanModSmall) (h : ∀ n, 1 ≤ n → f n = g n) : f ∈ UnitPowerSpanModSmall :=
  ap_near hg (C := 0) (r := 1 / 2) (by norm_num) (by norm_num) fun n hn => by simp [h n hn]
theorem ap_out {f} (hf : f ∈ UnitPowerSpanModSmall) {q : ℝ} (hq : 1 < q) : ∃ (C de : ℝ) (a : ℂ →₀ ℤ), 0 < de ∧ (∀ x ∈ a.support, ‖x‖ = 1) ∧
    ∀ n, ‖f n - a.sum fun x b => (b : ℂ) * x ^ n‖ ≤ C * (q ^ n) ^ (-de) := by
  obtain ⟨u, hu, v, ⟨r, r0, r1, hv⟩, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨a, ha, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 hu
  obtain ⟨C, -, hC⟩ := bound_of_isBigO_nat_atTop hv
  refine ⟨C, -Real.logb q r, a, neg_pos.2 (Real.logb_neg hq r0 r1), fun x hx => ha hx, fun n => ?_⟩
  have := hC (x := n) (by positivity)
  rw [neg_neg, ← Real.rpow_pow_comm (by positivity), Real.rpow_logb (by positivity) hq.ne' r0]
  rw [Real.norm_of_nonneg (by positivity)] at this
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
theorem ap_in {f : ℕ → ℂ} {q C de : ℝ} {a : ℂ →₀ ℤ} (hq : 1 < q) (h0 : 0 < de) (h1 : ∀ x ∈ a.support, ‖x‖ = 1)
    (h : ∀ n, 1 ≤ n → ‖f n - a.sum fun x b => (b : ℂ) * x ^ n‖ ≤ C * (q ^ n) ^ (-de)) : f ∈ UnitPowerSpanModSmall := by
  refine ap_near (sum_mem fun x hx => UnitPowerSpanModSmall.smul_mem (a x) (ap_pow (h1 x hx).le)) (C := C) (r := q ^ (-de)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos h0)) fun n hn => ?_
  rw [Real.rpow_pow_comm (by positivity)]
  simpa [Finsupp.sum] using h n hn
theorem ap_ps (B : Multiset ℂ) (h : ∀ x ∈ B, ‖x‖ = 1) : (fun n => psm B n) ∈ UnitPowerSpanModSmall := by
  induction B using Multiset.induction_on with
  | empty => exact ap_congr (zero_mem _) (by simp [psm])
  | cons x B ih => exact ap_congr (add_mem (ap_pow (h x (by simp)).le) (ih fun y hy => h y (by simp [hy]))) (by simp [psm])
theorem ap_div {c : ℕ} (hc : 1 ≤ c) (B : Multiset ℂ) (h : ∀ x ∈ B, ‖x‖ = 1) : (fun n => if c ∣ n then (c : ℂ) * psm B (n / c) else 0) ∈ UnitPowerSpanModSmall := by
  induction B using Multiset.induction_on with
  | empty => exact ap_congr (zero_mem _) (by simp [psm])
  | cons x B ih =>
    obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hc
    obtain ⟨R, -, -, -, -, r1, r2⟩ := MonodromyRootsOfUnity.roots hc
    have hy : ‖y‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 ((norm_pow y c).symm.trans (h _ (by simp)))
    refine ap_congr (add_mem (ap_mul hy.le (ap_ps R r1)) (ih fun y hy => h y (by simp [hy]))) fun n _ => ?_
    simp only [Pi.add_apply, r2]
    split_ifs with e
    · simp [psm, ← pow_mul, Nat.mul_div_cancel' e]; ring
    · simp
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
  {a : A} {io : PadicAlgCl l →+* ℂ} {d : ℕ} (hp : Pts) (hM : Mean) (hb : Base ka kb l) (h : Nice ka A a) (hd : Algebra.trdeg ka A = d)
include hp hM hb h hd
theorem one {X : LadicGaloisSystem l A} (u : X.Unr kb ka a) (p : X.Pure kb ka a io 0) :
    (fun n => (((Nat.card ka : ℂ) ^ n) ^ d)⁻¹ * ∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, io (X.tr n z)) ∈ UnitPowerSpanModSmall := by
  obtain ⟨c, r, U, C, de, c0, c1, hde, u1, u2, u3⟩ := hM ka kb l A a d X io hb h hd u p
  obtain ⟨F, hF⟩ := (c1 c c0).1 dvd_rfl
  have u5 : ∀ v, v ∈ X.cofix {g | Geo g} ↔ ∃ w, w ᵥ* U = v := fun v => by
    rw [← u2]; erw [← range_vecMulLinear U]; rfl
  have hst : ∀ v ∈ X.cofix {g | Geo g}, v ᵥ* GenericPurity.M X F⁻¹ ∈ X.cofix {g | Geo g} := fun v hv => mem_cofix_iff.2 fun g hg => by
    conv_rhs => rw [← mem_cofix_iff.1 hv _ (Subgroup.Normal.conj_mem' (H := G0 A) inferInstance _ hg F)]
    simp only [vecMul_vecMul, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
  choose N hN using fun i => (u5 _).1 (hst (U i) (u2 ▸ Submodule.subset_span ⟨i, rfl⟩))
  let M₁ : Matrix (Fin r) (Fin r) (PadicAlgCl l) := Matrix.of N
  have m1 : M₁ * U = U * GenericPurity.M X F⁻¹ := by ext1 i j; exact congrFun (hN i) j
  have mn : ∀ n, M₁ ^ n * U = U * GenericPurity.M X (F ^ n)⁻¹ := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, m1, pow_succ, _root_.mul_inv_rev, map_mul, Matrix.mul_assoc]
  have := hb.1
  have hq : (1 : ℝ) < Nat.card ka := by exact_mod_cast Finite.one_lt_card
  refine ap_near (ap_div c0 (ComplexPowerSumRoots.rt io M₁) fun x hx => ?_) (C := |C|) (r := (Nat.card ka : ℝ) ^ (-de)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hde)) fun n hn => ?_
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact (u3 c F M₁ c0 hF m1).1 y hy
  split_ifs with e
  · obtain ⟨k, rfl⟩ := e
    have h1 := (u3 _ (F ^ k) (M₁ ^ k) hn (deg_pow hF k) (mn k)).2
    have hQ : (0 : ℝ) < (Nat.card ka : ℝ) ^ (c * k) := by positivity
    have hQ' : ((Nat.card ka : ℂ) ^ (c * k)) ^ d ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
    rw [sub_eq_add_neg (d : ℝ), Real.rpow_add hQ, Real.rpow_natCast, mul_comm (c : ℂ), mul_assoc] at h1
    rw [Nat.mul_div_cancel_left _ c0, ComplexPowerSumRoots.powerSum_roots_eq_trace_pow io M₁ (Nat.pos_of_mul_pos_left hn), ← inv_mul_cancel_left₀ hQ' (c * io _), ← mul_sub, norm_mul, norm_inv, norm_pow, norm_pow,
      Complex.norm_natCast, inv_mul_le_iff₀ (by positivity), Real.rpow_pow_comm (by positivity), mul_left_comm _ |C|]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · have : RationalPointsOfBasicOpen ka kb a n = ∅ := Set.eq_empty_of_forall_notMem fun z hz => e ((c1 n hn).2 ((exists_Frb_of_mem_PQ hp hb h hz).imp fun g hg => deg_of hp hb h hz.1 hg))
    rw [this]; simp; positivity
omit hM hd in
theorem pair (ho : ∀ X : LadicGaloisSystem l A, X.Unr kb ka a → X.Pure kb ka a io 0 →
    (fun n => (((Nat.card ka : ℂ) ^ n) ^ d)⁻¹ * ∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, io (X.tr n z)) ∈ UnitPowerSpanModSmall) {X Y : LadicGaloisSystem l A} (x1 : X.Unr kb ka a) (x2 : X.Pure kb ka a io 0) (y1 : Y.Unr kb ka a) (y2 : Y.Pure kb ka a io 0) :
    (fun n => (((Nat.card ka : ℂ) ^ n) ^ d)⁻¹ * ∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, io (X.tr n z) * starRingEnd ℂ (io (Y.tr n z))) ∈ UnitPowerSpanModSmall := by
  have u : (tensorSystem X (dual Y)).Unr kb ka a := fun z hz g hg => M_one.2 (by
    rw [M_ten_eq_kr, M_one.1 (x1 z hz g hg), Ker.dual g (M_one.1 (y1 z hz g hg))]; exact finKronecker_one₄)
  have ev : ∀ n, ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, (tensorSystem X (dual Y)).ev n z = mm (X.ev n z) ((Y.ev n z).map (·⁻¹)) := fun n z hz => by
    obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
    rw [ev_eq hp hb h u hz.1 hg, ev_eq hp hb h x1 hz.1 hg, ev_eq hp hb h y1 hz.1 hg]
    exact (eigenvalues_tensorSystem _ _ _).trans (by rw [system_eigenvalues_dual, system_eigenvalues_inv Y]; rfl)
  simp only [LadicGaloisSystem.Pure, zero_mul, Real.rpow_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at x2 y2
  refine ap_congr (ho _ u ((VariableExtension.pure_iff hp hb h u io).2 fun n hn z hz g hg x hx => ?_)) fun n hn => ?_
  · rw [← ev_eq hp hb h u hz hg, ev n z ⟨hz, rat hg⟩, mem_pairwiseMul] at hx
    obtain ⟨x, hx, _, hy0, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy0
    simp [x2 n hn z hz x hx, y2 n hn z hz y hy]
  · congr 1
    refine finsum_mem_congr rfl fun z hz => ?_
    rw [LadicGaloisSystem.tr, LadicGaloisSystem.tr, LadicGaloisSystem.tr, ev n z hz, ← (TraceOrthogonality.cj io _ (y2 n hn z hz.1)).1, ← map_mul]
    simpa [ps] using congrArg io (powerSum_pairwiseMul _ _ 1).symm
end PadicSections.G.PairingAsymptotics
