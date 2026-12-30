import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
open Filter Topology
open scoped Nat
noncomputable section
namespace ArtinSoluble.L
open ArtinSoluble.L.Pow
open P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {ι G H A B C C' : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H]
  [TopologicalSpace H] [NormedCommRing A] [NormedCommRing B] [NormedField C] [NormedField C'] {r ε : ℝ}

def algebraLog (x : A) : A := limUnder atTop fun n : ℕ => (x ^ (n !) - 1) * Ring.inverse (n ! : A)
@[simp] theorem algebraLog_eq_padicLog : algebraLog (A := C) = padicLogarithm := by ext x; simp [algebraLog, padicLogarithm, div_eq_mul_inv]

variable (p) in
def HasLog (x : A) : Prop := ∃ n : ℕ, n ≠ 0 ∧ ‖x ^ n - 1‖ < (p : ℝ)⁻¹

def Recurrent (g : G) : Prop := ∀ s ∈ 𝓝 (1 : G), ∃ n : ℕ, n ≠ 0 ∧ g ^ n ∈ s
theorem Recurrent.of_compact [IsTopologicalGroup G] [CompactSpace G] (g : G) : Recurrent g := fun _ hs =>
  ((eventually_ne_atTop 0).and_frequently ((mapClusterPt_one_atTop_pow g).frequently hs)).exists
theorem Recurrent.map {g : G} (h : Recurrent g) (f : G →ₜ* H) : Recurrent (f g) := fun s hs => by
  simpa using h (f ⁻¹' s) ((map_continuous f).tendsto' 1 1 (map_one f) hs)
theorem Recurrent.of_mem {D : Subgroup G} [IsTopologicalGroup D] [CompactSpace D] {g : G} (h : g ∈ D) : Recurrent g :=
  (Recurrent.of_compact (⟨g, h⟩ : D)).map ⟨D.subtype, continuous_subtype_val⟩
variable (p) in
theorem Recurrent.of_norm [NormedAlgebra ℚ_[p] C] [Algebra.IsIntegral ℚ_[p] C] {u : Cˣ} (h : ‖(u : C)‖ = 1) : Recurrent u := by
  let K := IntermediateField.adjoin ℚ_[p] {(u : C)}
  have : FiniteDimensional ℚ_[p] K := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have := FiniteDimensional.proper ℚ_[p] K
  convert (Recurrent.of_compact (G := Metric.sphere (0 : K) 1)
    ⟨⟨u, IntermediateField.mem_adjoin_simple_self _ _⟩, mem_sphere_zero_iff_norm.2 h⟩).map
    (Chars.ofHom (C := C) ⟨⟨fun x => x.1.1, rfl⟩, fun _ _ => rfl⟩ (continuous_subtype_val.comp continuous_subtype_val))
  exact Units.ext rfl
variable (p) in
theorem Recurrent.hasLog {g : G} (h : Recurrent g) (χ : G →ₜ* Aˣ) : HasLog p (χ g : A) :=
  h.map χ _ ((Units.continuous_val.tendsto (1 : Aˣ)).eventually (eventually_norm_sub_lt _ (inv_p_pos p)))
variable (p) in
theorem HasLog.of_compact [IsTopologicalGroup G] [CompactSpace G] (χ : G →ₜ* Aˣ) (g : G) : HasLog p (χ g : A) :=
  (Recurrent.of_compact g).hasLog p χ
variable (p) in
theorem HasLog.of_norm [NormedAlgebra ℚ_[p] C] [Algebra.IsIntegral ℚ_[p] C] {x : C} (h : ‖x‖ = 1) : HasLog p x :=
  (Recurrent.of_norm p (u := .mk0 x (by rintro rfl; simp at h)) h).hasLog p (.id _)
theorem HasLog.of_finOrder {x : A} (h : IsOfFinOrder x) : HasLog p x :=
  h.exists_pow_eq_one.imp fun _ h => ⟨h.1.ne', by simp [h.2, hp.out.pos]⟩
theorem HasLog.one : HasLog p (1 : A) := by exact .of_finOrder .one
theorem algebraLog_eq_zero_of_isOfFinOrder {x : A} (h : IsOfFinOrder x) : algebraLog x = 0 :=
  (tendsto_const_nhds.congr' ((eventually_ge_atTop (orderOf x)).mono fun n hn => by
    simp [orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_factorial h.orderOf_pos hn)])).limUnder_eq
@[simp] theorem algebraLog_one : algebraLog (1 : A) = 0 := by exact algebraLog_eq_zero_of_isOfFinOrder .one
theorem padicLog_eq_zero_of_isOfFinOrder {x : C} (h : IsOfFinOrder x) : padicLogarithm x = 0 := by simpa using algebraLog_eq_zero_of_isOfFinOrder h
@[simp] theorem HasLog.padicLog_one₃ : padicLogarithm (1 : C) = 0 := by exact padicLog_eq_zero_of_isOfFinOrder .one

namespace HasLog
section Algebra
variable [IsUltrametricDist A] {x y : A}
theorem mul (h : HasLog p x) (k : HasLog p y) : HasLog p (x * y) := by
  obtain ⟨⟨m, hm, h⟩, n, hn, k⟩ := And.intro h k
  have h1 := ((max_lt h k).trans (inv_p_lt p)).le
  refine ⟨m * n, mul_ne_zero hm hn, lt_of_le_of_lt ?_ (max_lt h k)⟩
  rw [mul_pow, pow_mul x, pow_mul' y]
  exact mul_sub_one_le h1 (pow_sub_one_le h1 (le_max_left ..) _) (pow_sub_one_le h1 (le_max_right ..) _)
theorem pow (h : HasLog p x) (n : ℕ) : HasLog p (x ^ n) := by
  simpa using Finset.prod_induction (s := .range n) (fun _ => x) _ (fun _ _ => mul) one fun _ _ => h
theorem prod {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, HasLog p (x i)) : HasLog p (∏ i ∈ s, x i) :=
  Finset.prod_induction x _ (fun _ _ => mul) one h
variable [NormedAlgebra ℚ_[p] A]
variable (p) in
theorem of_lt (h : ‖x - 1‖ < 1) : HasLog p x := by
  obtain ⟨ε, h0, h1⟩ := exists_between (inv_p_pos p)
  obtain ⟨k, hk⟩ := (eventually_pow p A h h0).exists
  exact ⟨_, pow_ne_zero k hp.out.ne_zero, (hk x le_rfl).trans_lt h1⟩
variable [IndComplete p A]
variable (p) in
theorem tendsto_factorial : Tendsto (fun n : ℕ => (n ! : ℚ_[p])) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun r hr => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (Padic.norm_p_lt_one (p := p))
  refine ⟨p ^ k, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (pow_pos hp.out.pos k) hn
  rw [dist_zero_right, hc, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ c)).trans_lt hk
variable (p) in
def quot (n : ℕ) (x : A) : A := (n : ℚ_[p])⁻¹ • (x ^ n - 1)
theorem quot_sub {n N : ℕ} (hN : N ≠ 0) (d : n ∣ N) (h : ‖x ^ n - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖quot p N x - quot p n x‖ ≤ ‖(n : ℚ_[p])‖⁻¹ * (p * ‖x ^ n - 1‖ ^ 2) := by
  obtain ⟨c, rfl⟩ := d
  have c0 : (c : ℚ_[p]) ≠ 0 := mod_cast right_ne_zero_of_mul hN
  have : quot p (n * c) x - quot p n x = (n : ℚ_[p])⁻¹ • (c : ℚ_[p])⁻¹ • ((x ^ n) ^ c - 1 - c • (x ^ n - 1)) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_sub, inv_smul_smul₀ c0, smul_sub, smul_smul, ← mul_inv, ← pow_mul, ← Nat.cast_mul]; rfl
  grw [this, norm_smul, norm_smul, (pow_estimates p c h).2, norm_inv, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 c0)]
theorem quot_dist {m n N : ℕ} (hN : N ≠ 0) (d : n ∣ N) (e : m ∣ n) (h : ‖x ^ m - 1‖ ≤ (p : ℝ)⁻¹) :
    dist (quot p N x) (quot p n x) ≤ ‖(n : ℚ_[p])‖ / (p * ‖(m : ℚ_[p])‖ ^ 2) := by
  obtain ⟨c, rfl⟩ := e
  grw [dist_eq_norm, quot_sub hN d (pow_mul x m c ▸ pow_sub_one_le (inv_p_lt p).le h c), pow_mul, (pow_estimates p c h).1, h]
  exact le_of_eq (by rw [Nat.cast_mul, norm_mul]; field_simp)
variable (p) in
theorem eventually_factorial {m : ℕ} (hm : m ≠ 0) (M : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, m ∣ n ! ∧ ‖(n ! : ℚ_[p])‖ / M < ε :=
  ((eventually_ge_atTop m).mono fun _ => Nat.dvd_factorial (Nat.pos_of_ne_zero hm)).and
    (((tendsto_factorial p).norm.div_const M).eventually_lt_const (by simpa))
theorem algebraLog_eq_of_tendsto {F : Type} [FunLike F A B] [RingHomClass F A B] (f : F) (hf : Continuous f)
    (h : Tendsto (fun n : ℕ => quot p n ! x) atTop (𝓝 y)) : algebraLog (f x) = f y :=
  Tendsto.limUnder_eq <| ((hf.tendsto y).comp h).congr fun n => by
    have : (n ! : B) * f (algebraMap ℚ_[p] A (n ! : ℚ_[p])⁻¹) = 1 := by
      rw [← map_natCast f, ← map_natCast (algebraMap ℚ_[p] A), ← map_mul, ← map_mul, mul_inv_cancel₀ (mod_cast n.factorial_ne_zero)]; simp
    rw [show Ring.inverse (n ! : B) = f (algebraMap ℚ_[p] A (n ! : ℚ_[p])⁻¹) from Ring.inverse_unit (.mkOfMulEqOne _ _ this)]
    simp [quot, Algebra.smul_def, mul_comm]
theorem tendsto_quot {m : ℕ} (hm : m ≠ 0) (h : ‖x ^ m - 1‖ ≤ (p : ℝ)⁻¹) : Tendsto (fun n : ℕ => quot p n ! x) atTop (𝓝 (algebraLog x)) := by
  obtain ⟨S, hx, hS⟩ := IndComplete.out (p := p) x
  obtain ⟨y, -, t⟩ := cauchySeq_tendsto_of_isComplete hS (u := fun n : ℕ => quot p n ! x)
    (fun n => S.smul_mem (sub_mem (pow_mem hx _) (one_mem _)) _) <| Metric.cauchySeq_iff'.2 fun ε hε =>
      (eventually_factorial p hm _ hε).exists.imp fun n k N hN =>
        (quot_dist N.factorial_ne_zero (Nat.factorial_dvd_factorial hN) k.1 h).trans_lt k.2
  rwa [show algebraLog x = y from algebraLog_eq_of_tendsto (RingHom.id A) continuous_id t]
theorem dist_algebraLog_quot_le {m n : ℕ} (hn : n ≠ 0) (e : m ∣ n) (h : ‖x ^ m - 1‖ ≤ (p : ℝ)⁻¹) :
    dist (algebraLog x) (quot p n x) ≤ ‖(n : ℚ_[p])‖ / (p * ‖(m : ℚ_[p])‖ ^ 2) :=
  le_of_tendsto ((tendsto_quot (ne_zero_of_dvd_ne_zero hn e) h).dist tendsto_const_nhds)
    ((eventually_factorial p hn 0 one_pos).mono fun N k => quot_dist N.factorial_ne_zero k.1 e h)
theorem norm_of_close (h : ‖y‖ < (p : ℝ)⁻¹) (k : ‖x - y‖ ≤ p * ‖y‖ ^ 2) : ‖x‖ = ‖y‖ := by
  obtain rfl | e := eq_or_ne y 0
  · simpa using k
  replace k := k.trans_lt (sq_lt p (norm_pos_iff.2 e) h)
  simpa [k.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm k.ne
theorem estimate {n : ℕ} (hn : n ≠ 0) (h : ‖x ^ n - 1‖ ≤ (p : ℝ)⁻¹) : ‖n • algebraLog x - (x ^ n - 1)‖ ≤ p * ‖x ^ n - 1‖ ^ 2 := by
  have := le_of_tendsto ((tendsto_quot hn h).sub_const (quot p n x)).norm
    ((eventually_factorial p hn 0 one_pos).mono fun N k => quot_sub N.factorial_ne_zero k.1 h)
  rwa [le_inv_mul_iff₀ (by simpa), ← norm_smul, smul_sub, quot, smul_inv_smul₀ (by simpa), Nat.cast_smul_eq_nsmul] at this
variable (p A) in
theorem tendstoUniformlyOn {m : ℕ} (hm : m ≠ 0) : TendstoUniformlyOn (fun (n : ℕ) (x : A) => (n ! : ℚ_[p])⁻¹ • (x ^ (n !) - 1))
    algebraLog atTop {x | ‖x ^ m - 1‖ ≤ (p : ℝ)⁻¹} := Metric.tendstoUniformlyOn_iff.2 fun _ hε =>
  (eventually_factorial p hm _ hε).mono fun n k _ h => (dist_algebraLog_quot_le n.factorial_ne_zero k.1 h).trans_lt k.2
theorem tendsto_algebraLog (h : HasLog p x) : Tendsto (fun n : ℕ => (n ! : ℚ_[p])⁻¹ • (x ^ (n !) - 1)) atTop (𝓝 (algebraLog x)) :=
  h.elim fun _ h => tendsto_quot h.1 h.2.le
theorem tendsto_pow (h : HasLog p x) : Tendsto (fun n : ℕ => x ^ (n !)) atTop (𝓝 1) := by
  simpa [Nat.factorial_ne_zero] using ((tendsto_factorial p).smul h.tendsto_algebraLog).add_const 1
theorem map {F : Type} [FunLike F A B] [MonoidHomClass F A B] (h : HasLog p x) (f : F) (hf : Continuous f) : HasLog p (f x) := by
  obtain ⟨n, hn⟩ := (((hf.tendsto 1).comp h.tendsto_pow).eventually (eventually_norm_sub_lt _ (inv_p_pos p))).exists
  exact ⟨_, n.factorial_ne_zero, by simpa using hn⟩
theorem algebraLog_map {F : Type} [FunLike F A B] [RingHomClass F A B] (h : HasLog p x) (f : F) (hf : Continuous f) :
    algebraLog (f x) = f (algebraLog x) := algebraLog_eq_of_tendsto f hf h.tendsto_algebraLog
theorem algebraLog_mul (h : HasLog p x) (k : HasLog p y) : algebraLog (x * y) = algebraLog x + algebraLog y := by
  refine (tendsto_nhds_unique (h.mul k).tendsto_algebraLog
    ((h.tendsto_algebraLog.add (h.tendsto_pow.mul k.tendsto_algebraLog)).congr fun n => ?_)).trans (by rw [one_mul])
  simp only [Algebra.smul_def]; ring
theorem algebraLog_prod {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, HasLog p (x i)) : algebraLog (∏ i ∈ s, x i) = ∑ i ∈ s, algebraLog (x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.prod_cons, Finset.sum_cons, h.1.algebraLog_mul (prod h.2), ih h.2]
theorem algebraLog_pow (h : HasLog p x) (n : ℕ) : algebraLog (x ^ n) = n * algebraLog x := by simpa using algebraLog_prod (s := .range n) fun _ _ => h
theorem norm_algebraLog_sub_le (h : ‖x - 1‖ ≤ (p : ℝ)⁻¹) : ‖algebraLog x - (x - 1)‖ ≤ p * ‖x - 1‖ ^ 2 := by
  simpa using estimate (p := p) (x := x) one_ne_zero (by simpa)
theorem norm_algebraLog (h : ‖x - 1‖ < (p : ℝ)⁻¹) : ‖algebraLog x‖ = ‖x - 1‖ := norm_of_close h (norm_algebraLog_sub_le h.le)
theorem algebraLog_eq_zero_iff (h : HasLog p x) : algebraLog x = 0 ↔ IsOfFinOrder x :=
  ⟨fun e => isOfFinOrder_iff_pow_eq_one.2 (Exists.imp (fun n k => ⟨Nat.pos_of_ne_zero k.1, by
    simpa [h.algebraLog_pow, e, sub_eq_zero] using (norm_algebraLog k.2).symm⟩) h), algebraLog_eq_zero_of_isOfFinOrder⟩
theorem continuousAt_algebraLog (h : HasLog p x) : ContinuousAt algebraLog x := by
  obtain ⟨m, hm, h⟩ := h
  exact ((tendstoUniformlyOn p A hm).continuousOn (.of_forall fun n => by fun_prop)).continuousAt
    ((((continuous_pow m).tendsto x).sub_const 1).norm.eventually_le_const h)
theorem eq_of_algebraLog_eq (h : ‖x - 1‖ < (p : ℝ)⁻¹) (k : ‖y - 1‖ < (p : ℝ)⁻¹) (e : algebraLog x = algebraLog y) : x = y := by
  have hx := of_lt p (h.trans (inv_p_lt p))
  have hy := of_lt p (k.trans (inv_p_lt p))
  have h1 := ((max_lt h k).trans (inv_p_lt p)).le
  have := le_of_tendsto_of_tendsto' ((hy.tendsto_pow.const_mul x).sub_const y).norm
    ((tendsto_factorial p).smul_const (algebraLog y)).norm fun n => by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 n.factorial_pos
      have := norm_algebraLog ((mul_sub_one_le h1 (le_max_left ..) (pow_sub_one_le h1 (le_max_right ..) m)).trans_lt (max_lt h k))
      rw [hx.algebraLog_mul (hy.pow m), hy.algebraLog_pow, e] at this
      rw [hm, Nat.cast_smul_eq_nsmul, succ_nsmul', nsmul_eq_mul, show x * y ^ (m + 1) - y = y * (x * y ^ m - 1) by ring]
      exact unit_mul_le (k.trans (inv_p_lt p)).le this.ge
  simpa [sub_eq_zero] using this
variable (p) in
theorem norm_inv_factorial (n : ℕ) : ‖(n ! : ℚ_[p])⁻¹‖ ≤ (p : ℝ) ^ (n - 1) := by
  obtain rfl | h := eq_or_ne n 0
  · simp
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (mod_cast n.factorial_ne_zero), Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact pow_le_pow_right₀ (mod_cast hp.out.one_le) (Nat.le_sub_one_of_lt (padicValNat_factorial_lt_of_ne_zero p h))
section Exp
open NormedSpace
theorem mem_radius (h : ‖y‖ < (p : ℝ)⁻¹) : y ∈ Metric.eball 0 (expSeries ℚ_[p] A).radius := by
  refine lt_of_lt_of_le (by rw [edist_lt_coe, nndist_zero_right]; exact h)
    ((expSeries ℚ_[p] A).le_radius_of_bound (r := (p : NNReal)⁻¹) (max 1 ‖(1 : A)‖) fun n => ?_)
  have := (norm_inv_factorial p n).trans (pow_le_pow_right₀ (mod_cast hp.out.one_le) (n.sub_le 1))
  grw [expSeries, norm_smul, this, ContinuousMultilinearMap.norm_mkPiAlgebraFin_le, mul_right_comm]
  simp [hp.out.ne_zero]
variable [CompleteSpace A]
theorem norm_exp_sub (h : ‖y‖ < (p : ℝ)⁻¹) : ‖exp y - 1 - y‖ ≤ p * ‖y‖ ^ 2 := by
  have := ((hasSum_nat_add_iff' 2).2 (expSeries_hasSum_exp_of_mem_ball' y (mem_radius h))).tsum_eq
  rw [← show _ = exp y - 1 - y from this.trans (by simp [Finset.sum_range_succ, sub_sub])]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_
  grw [norm_smul, norm_inv_factorial, norm_pow_le' y (by omega), pow_add, pow_le_pow_left₀ (norm_nonneg y) h.le n]
  simp [pow_succ' _ n, mul_assoc, hp.out.ne_zero]
theorem norm_exp (h : ‖y‖ < (p : ℝ)⁻¹) : ‖exp y - 1‖ = ‖y‖ := norm_of_close h (norm_exp_sub h)
theorem of_exp (h : ‖y‖ < (p : ℝ)⁻¹) : HasLog p (exp y) := of_lt p (norm_exp h ▸ h.trans (inv_p_lt p))
theorem algebraLog_exp (h : ‖y‖ < (p : ℝ)⁻¹) : algebraLog (exp y) = y := by
  have hn (n : ℕ) : ‖n • y‖ < (p : ℝ)⁻¹ := (IsUltrametricDist.norm_nsmul_le y n).trans_lt h
  have e (n : ℕ) : exp y ^ n = exp (n • y) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, succ_nsmul, exp_add_of_mem_ball (mem_radius (hn n)) (mem_radius h)]
  refine tendsto_nhds_unique (of_exp h).tendsto_algebraLog (tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm
    (a := fun n => ‖(n ! : ℚ_[p])‖ * (p * ‖y‖ ^ 2)) (fun n => ?_) (by simpa using (tendsto_factorial p).norm.mul_const (p * ‖y‖ ^ 2)))
  have n0 : (n ! : ℚ_[p]) ≠ 0 := mod_cast n.factorial_ne_zero
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 n0)
  rw [← norm_smul, smul_sub, smul_inv_smul₀ n0, Nat.cast_smul_eq_nsmul, e]
  exact (norm_exp_sub (hn _)).trans_eq (by rw [Pow.norm_nsmul p]; ring)
end Exp
theorem exists_exp (h : ‖y‖ < (p : ℝ)⁻¹) : ∃ x : A, ‖x - 1‖ = ‖y‖ ∧ algebraLog x = y ∧ HasSum (fun n : ℕ => (n ! : ℚ_[p])⁻¹ • y ^ n) x := by
  obtain ⟨S, hy, hS⟩ := IndComplete.out (p := p) y
  have : CompleteSpace S := hS.completeSpace_coe
  lift y to S using hy
  change ‖y‖ < _ at h
  exact ⟨S.val (NormedSpace.exp y), norm_exp h, ((of_exp h).algebraLog_map S.val continuous_subtype_val).trans (congrArg _ (algebraLog_exp h)),
    (NormedSpace.expSeries_hasSum_exp_of_mem_ball' y (mem_radius h)).map S.val continuous_subtype_val⟩
theorem hasSum_exp_algebraLog (h : ‖x - 1‖ < (p : ℝ)⁻¹) : HasSum (fun n : ℕ => (n ! : ℚ_[p])⁻¹ • algebraLog x ^ n) x := by
  have k := (norm_algebraLog h).trans_lt h
  obtain ⟨y, a, b, c⟩ := exists_exp k
  rwa [eq_of_algebraLog_eq (a.trans_lt k) h b] at c
end Algebra

variable [IsUltrametricDist C] {x y : C}
theorem norm_eq (h : HasLog p x) : ‖x‖ = 1 := h.elim fun n h =>
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) h.1).1 (by rw [← norm_pow, norm_of_sub_one (h.2.trans (inv_p_lt p))])
theorem ne_zero (h : HasLog p x) : x ≠ 0 := by rintro rfl; simpa using h.norm_eq
theorem inv (h : HasLog p x) : HasLog p x⁻¹ :=
  Exists.imp (fun n h => by rwa [inv_pow, inv_sub_one (h.2.trans (inv_p_lt p))]) h
theorem zpow (h : HasLog p x) (n : ℤ) : HasLog p (x ^ n) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [h.pow n, (h.pow n).inv]
variable [NormedAlgebra ℚ_[p] C] [IndComplete p C]
theorem tendsto_padicLog (h : HasLog p x) : Tendsto (fun n : ℕ => (x ^ (n !) - 1) / (n ! : C)) atTop (𝓝 (padicLogarithm x)) := by
  simpa [Algebra.smul_def, inv_mul_eq_div] using h.tendsto_algebraLog
variable (p) in
theorem tendsto_pow_prime_pow_padicLog (h : ‖x - 1‖ < 1) : Tendsto (fun n : ℕ => (x ^ p ^ n - 1) / (p : C) ^ n) atTop (𝓝 (padicLogarithm x)) := by
  obtain ⟨k, hk⟩ := (eventually_pow p C h (inv_p_pos p)).exists
  have t (M : ℝ) := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).norm.div_const M
  simp only [norm_zero, zero_div, ← Nat.cast_pow] at t
  have := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_ge_atTop k).mono fun n hn =>
    (dist_comm _ _).trans_le (dist_algebraLog_quot_le (pow_ne_zero n hp.out.ne_zero) (pow_dvd_pow p hn) (hk x le_rfl))) (t _)
  simpa [quot, Algebra.smul_def, inv_mul_eq_div] using this
theorem padicLog_map {F : Type} [FunLike F C C'] [RingHomClass F C C'] (h : HasLog p x) (f : F) (hf : Continuous f) :
    padicLogarithm (f x) = f (padicLogarithm x) := by simpa using h.algebraLog_map f hf
theorem padicLog_mul (h : HasLog p x) (k : HasLog p y) : padicLogarithm (x * y) = padicLogarithm x + padicLogarithm y := by simpa using h.algebraLog_mul k
theorem padicLog_prod₂ {s : Finset ι} {x : ι → C} (h : ∀ i ∈ s, HasLog p (x i)) : padicLogarithm (∏ i ∈ s, x i) = ∑ i ∈ s, padicLogarithm (x i) := by
  simpa using algebraLog_prod h
theorem padicLog_pow (h : HasLog p x) (n : ℕ) : padicLogarithm (x ^ n) = n * padicLogarithm x := by simpa using h.algebraLog_pow n
theorem plog_inv (h : HasLog p x) : padicLogarithm x⁻¹ = -padicLogarithm x := by
  rw [eq_neg_iff_add_eq_zero, ← h.inv.padicLog_mul h, inv_mul_cancel₀ h.ne_zero, padicLog_one₃]
theorem padicLog_div (h : HasLog p x) (k : HasLog p y) : padicLogarithm (x / y) = padicLogarithm x - padicLogarithm y := by
  rw [div_eq_mul_inv, h.padicLog_mul k.inv, k.plog_inv, sub_eq_add_neg]
theorem padicLog_zpow₂ (h : HasLog p x) (n : ℤ) : padicLogarithm (x ^ n) = n * padicLogarithm x := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [h.padicLog_pow, (h.pow n).plog_inv]
theorem norm_padicLog_sub_le (h : ‖x - 1‖ ≤ (p : ℝ)⁻¹) : ‖padicLogarithm x - (x - 1)‖ ≤ p * ‖x - 1‖ ^ 2 := by simpa using norm_algebraLog_sub_le h
theorem norm_padicLog_eq₂ (h : ‖x - 1‖ < (p : ℝ)⁻¹) : ‖padicLogarithm x‖ = ‖x - 1‖ := by simpa using norm_algebraLog h
theorem padicLog_eq_zero_iff (h : HasLog p x) : padicLogarithm x = 0 ↔ IsOfFinOrder x := by simpa using h.algebraLog_eq_zero_iff
theorem continuousAt_padicLog (h : HasLog p x) : ContinuousAt padicLogarithm x := by simpa using h.continuousAt_algebraLog
theorem eq_of_padicLog_eq (h : ‖x - 1‖ < (p : ℝ)⁻¹) (k : ‖y - 1‖ < (p : ℝ)⁻¹) (e : padicLogarithm x = padicLogarithm y) : x = y := by
  exact eq_of_algebraLog_eq h k (by simpa)
theorem hasSum_exp_padicLog (h : ‖x - 1‖ < (p : ℝ)⁻¹) : HasSum (fun n : ℕ => padicLogarithm x ^ n / (n ! : C)) x := by
  simpa [Algebra.smul_def, inv_mul_eq_div] using hasSum_exp_algebraLog h
theorem exists_padicLog_eq_of_norm_lt (h : ‖y‖ < (p : ℝ)⁻¹) : ∃ x : C, ‖x - 1‖ = ‖y‖ ∧ padicLogarithm x = y :=
  (exists_exp h).imp fun _ h => ⟨h.1, by simpa using h.2.1⟩
variable (p) in
include p in
theorem exists_padicLog_eq_of_isAlgClosed [IsAlgClosed C] (y : C) : ∃ x : C, ‖x - 1‖ < 1 ∧ padicLogarithm x = y := by
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((norm_p p C).trans_lt (inv_p_lt p))).mul_const
    y).norm.eventually_lt_const (u := (p : ℝ)⁻¹) (by simp [hp.out.pos])).exists
  obtain ⟨x, a, e⟩ := exists_padicLog_eq_of_norm_lt hk
  obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos k)
  have h := lt_of_pow p (a.trans_lt (hk.trans (inv_p_lt p)))
  exact ⟨x, h, by simpa [(of_lt p h).padicLog_pow, norm_pos_iff.1 ((inv_p_pos p).trans_eq (norm_p p C).symm)] using e⟩
end HasLog

namespace Chars
@[simp] theorem logForm_single (g : G) (a : C) (χ : Chars G C) : logForm (.single g a) χ = a * padicLogarithm (χ g : C) := by simp [logForm]
theorem logForm_eq (c : G →₀ C) (χ : Chars G C) : logForm c χ = Finsupp.linearCombination C (fun g => padicLogarithm (χ g : C)) c := rfl
theorem logForm_comp (c : G →₀ C) (χ : Chars H C) (f : G →ₜ* H) : logForm c (χ.comp f) = logForm (c.mapDomain f) χ := by
  rw [logForm_eq, logForm_eq, Finsupp.linearCombination_mapDomain]; rfl
theorem logForm_of_finOrder (c : G →₀ C) {χ : Chars G C} (h : IsOfFinOrder χ) : logForm c χ = 0 :=
  Finset.sum_eq_zero fun g _ => mul_eq_zero_of_right _ (padicLog_eq_zero_of_isOfFinOrder (((Units.coeHom C).comp (evalAt g)).isOfFinOrder h))
@[simp] theorem logForm_one (c : G →₀ C) : logForm c 1 = 0 := by exact logForm_of_finOrder c .one
variable (p) [IsUltrametricDist C] [NormedAlgebra ℚ_[p] C] [IndComplete p C]
include p
theorem hol_padicLog_apply {g : G} (h : Recurrent g) : Hol fun χ : Chars G C => padicLogarithm (χ g : C) := fun U hU => by
  obtain ⟨m, hm, h⟩ := h _ (hU.equi _ (inv_p_pos p))
  have := ((HasLog.tendstoUniformlyOn p C hm).comp fun χ : Chars G C => (χ g : C)).mono (s' := U) fun χ hχ => by simpa using h χ hχ
  simp only [Function.comp_def, algebraLog_eq_padicLog, Algebra.smul_def] at this
  refine (UnifLim.of_tendsto (.of_forall fun n => ?_) this).approx
  refine (UnifLim.const _).mul hU.unif (UnifLim.sub ?_ (.const _))
  exact UnifLim.pow hU.unif (Approx.apply g).unif _
theorem hol_logForm' {c : G →₀ C} (h : ∀ g ∈ c.support, Recurrent g) : Hol (logForm c) :=
  Hol.sum _ fun g hg => (Hol.const _).mul (hol_padicLog_apply p (h g hg))
theorem exists_char_padicLog_eq_of_norm_lt [IsTopologicalGroup G] {l : G → C} (hc : Continuous l) (ha : ∀ g h, l (g * h) = l g + l h)
    (hs : ∀ g, ‖l g‖ < (p : ℝ)⁻¹) : ∃ χ : Chars G C, ∀ g, ‖(χ g : C) - 1‖ = ‖l g‖ ∧ padicLogarithm (χ g : C) = l g := by
  choose x hx e using fun g => HasLog.exists_padicLog_eq_of_norm_lt (hs g)
  have lt (g) := (hx g).trans_lt (hs g)
  have hl (g) := HasLog.of_lt p ((lt g).trans (inv_p_lt p))
  have l1 : l 1 = 0 := by simpa using ha 1 1
  let f : G →* C := ⟨⟨x, by simpa [l1, sub_eq_zero] using hx 1⟩, fun g h => HasLog.eq_of_padicLog_eq (lt _)
    ((mul_sub_one_le ((max_lt (lt g) (lt h)).trans (inv_p_lt p)).le (le_max_left ..) (le_max_right ..)).trans_lt (max_lt (lt g) (lt h)))
    (by simp only [(hl g).padicLog_mul (hl h), e, ha])⟩
  refine ⟨ofHom f (continuous_of_continuousAt_one f (tendsto_iff_norm_sub_tendsto_zero.2 ?_)), fun g => ⟨hx g, e g⟩⟩
  rw [map_one]; simpa [f, hx, l1] using (hc.tendsto 1).norm
section
variable [IsTopologicalGroup G] [CompactSpace G]
theorem hol_logForm (c : G →₀ C) : Hol (logForm c) := by exact hol_logForm' p fun g _ => .of_compact g
theorem logForm_mul (c : G →₀ C) (χ ψ : Chars G C) : logForm c (χ * ψ) = logForm c χ + logForm c ψ := by
  simp [logForm, (HasLog.of_compact p χ _).padicLog_mul (.of_compact p ψ _), mul_add]
theorem logForm_zpow (c : G →₀ C) (χ : Chars G C) (n : ℤ) : logForm c (χ ^ n) = n * logForm c χ := by
  simp [logForm, (HasLog.of_compact p χ _).padicLog_zpow₂, Finsupp.mul_sum, mul_left_comm]
theorem logForm_pow (c : G →₀ C) (χ : Chars G C) (n : ℕ) : logForm c (χ ^ n) = n * logForm c χ := by simpa using logForm_zpow p c χ n
theorem logForm_inv (c : G →₀ C) (χ : Chars G C) : logForm c χ⁻¹ = -logForm c χ := by simpa using logForm_zpow p c χ (-1)
theorem padicLog_char_apply_mul (χ : Chars G C) (g h : G) : padicLogarithm (χ (g * h) : C) = padicLogarithm (χ g : C) + padicLogarithm (χ h : C) := by
  rw [map_mul]; exact (HasLog.of_compact p χ g).padicLog_mul (.of_compact p χ h)
theorem continuous_padicLog_char (χ : Chars G C) : Continuous fun g => padicLogarithm (χ g : C) := continuous_iff_continuousAt.2 fun g =>
  Tendsto.comp (g := padicLogarithm) (HasLog.of_compact p χ g).continuousAt_padicLog ((continuous_val χ).tendsto g)
theorem isOfFinOrder_of_padicLog_eq_zero {χ : Chars G C} (h : ∀ g, padicLogarithm (χ g : C) = 0) : IsOfFinOrder χ :=
  isOfFinOrder_of_eventually <| (((continuous_val χ).tendsto' 1 1 (by simp)).eventually (eventually_norm_sub_lt _ (inv_p_pos p))).mono
    fun g k => by simpa [h, sub_eq_zero] using (HasLog.norm_padicLog_eq₂ k).symm
theorem exists_additive [Finite ι] {c : ι → G →₀ C} (h : LinearIndependent C fun i => logForm (c i)) (w : ι → C) :
    ∃ l : G → C, Continuous l ∧ (∀ g h, l (g * h) = l g + l h) ∧ ∀ i, ((c i).sum fun g a => a * l g) = w i := by
  have hw := (span_flip_eq_top_iff_linearIndependent.2 h).ge (Submodule.mem_top (x := w))
  induction hw using Submodule.span_induction with
  | mem w h => obtain ⟨χ, rfl⟩ := h; exact ⟨_, continuous_padicLog_char p χ, padicLog_char_apply_mul p χ, fun _ => rfl⟩
  | zero => exact ⟨fun _ => 0, continuous_const, by simp, by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨⟨l, a, b, e⟩, l', a', b', e'⟩ := And.intro h k
    exact ⟨l + l', a.add a', by simp [b, b', add_add_add_comm], by simp [mul_add, e, e']⟩
  | smul t _ _ h =>
    obtain ⟨l, a, b, e⟩ := h
    exact ⟨t • l, a.const_smul t, by simp [b, mul_add], by simp [← e, Finsupp.mul_sum, mul_left_comm]⟩
theorem eventually_logForm_eq [Finite ι] {c : ι → G →₀ C} (h : LinearIndependent C fun i => logForm (c i)) (hr : 0 < r) :
    ∀ᶠ w : ι → C in 𝓝 0, ∃ χ ∈ ball C .univ r, ∀ i, logForm (c i) χ = w i := by
  classical
  have := Fintype.ofFinite ι
  choose l a b e using fun j => exists_additive p h (Pi.single j 1)
  let L (w : ι → C) : C(G, C) := ∑ j, w j • ⟨l j, a j⟩
  have hL (w g) : L w g = ∑ j, l j g * w j := by simp [L, mul_comm]
  filter_upwards [((show Continuous L by fun_prop).tendsto' 0 0 (by simp [L])).norm.eventually_lt_const
    (norm_zero.trans_lt (lt_min hr (inv_p_pos p)))] with w hw
  replace hw (g) := lt_min_iff.1 (((L w).norm_coe_le_norm g).trans_lt hw)
  obtain ⟨χ, hχ⟩ := exists_char_padicLog_eq_of_norm_lt p (L w).continuous (by simp [hL, b, add_mul, Finset.sum_add_distrib]) fun g => (hw g).2
  refine ⟨χ, fun g _ => (hχ g).1.trans_le (hw g).1.le, fun i => ?_⟩
  simp only [logForm, (hχ _).2, hL, Finset.mul_sum, Finsupp.sum, ← mul_assoc] at e ⊢
  rw [Finset.sum_comm]; simp [← Finset.sum_mul, e, Pi.single_apply]
end
variable {p}
theorem additive_padicInt (l : ℤ_[p] →+ C) (hc : Continuous l) (a : ℤ_[p]) : l a = algebraMap ℚ_[p] C a * l 1 :=
  PadicInt.denseRange_natCast.induction_on a (isClosed_eq hc
    (((continuous_algebraMap ℚ_[p] C).comp continuous_subtype_val).mul continuous_const)) fun n => by simpa using map_nsmul l n 1
theorem additive_pi [Fintype ι] [DecidableEq ι] {l : Multiplicative (ι → ℤ_[p]) → C} (hc : Continuous l)
    (ha : ∀ g h, l (g * h) = l g + l h) (a : ι → ℤ_[p]) : l (.ofAdd a) = ∑ i, algebraMap ℚ_[p] C (a i) * l (.ofAdd (Pi.single i 1)) := by
  let L : (ι → ℤ_[p]) →+ C := .mk' (fun g => l (.ofAdd g)) fun _ _ => ha _ _
  refine ((congrArg L (Finset.univ_sum_single a)).symm.trans (map_sum ..)).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact additive_padicInt (L.comp (AddMonoidHom.single (fun _ => ℤ_[p]) i))
    (hc.comp (continuous_ofAdd.comp (continuous_single (A := fun _ => ℤ_[p]) i))) (a i)
theorem padicLog_char_padicInt (χ : Chars (Multiplicative ℤ_[p]) C) (a : ℤ_[p]) :
    padicLogarithm (χ (.ofAdd a) : C) = algebraMap ℚ_[p] C a * padicLogarithm (χ (.ofAdd 1) : C) :=
  additive_padicInt (.mk' (fun a => padicLogarithm (χ (.ofAdd a) : C)) fun _ _ => padicLog_char_apply_mul p χ _ _) (continuous_padicLog_char p χ) a
theorem padicLog_char_pi [Fintype ι] [DecidableEq ι] (χ : Chars (Multiplicative (ι → ℤ_[p])) C) (a : ι → ℤ_[p]) :
    padicLogarithm (χ (.ofAdd a) : C) = ∑ i, algebraMap ℚ_[p] C (a i) * padicLogarithm (χ (.ofAdd (Pi.single i 1)) : C) :=
  additive_pi (continuous_padicLog_char p χ) (padicLog_char_apply_mul p χ) a
variable [IsFiniteZpModule p G] [IsAlgClosed C]
theorem exists_char_padicLog_eq {l : G → C} (hc : Continuous l) (ha : ∀ g h, l (g * h) = l g + l h) :
    ∃ χ : Chars G C, ∀ g, padicLogarithm (χ g : C) = l g ∧ (l g = 0 → χ g = 1) := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  let f : G →* Multiplicative C := .mk' (fun g => .ofAdd (l g)) ha
  have : IsClosed (f.ker : Set G) := show IsClosed {g | l g = 0} from isClosed_eq hc continuous_const
  let π : G →ₜ* G ⧸ f.ker := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩
  let F := QuotientGroup.kerLift f
  have hF : Continuous F := continuous_quot_lift _ hc
  obtain ⟨n, q, s, hs, hq⟩ := IsFiniteZpModule.exists_torus (p := p) (G ⧸ f.ker)
  choose b hb e using fun i => HasLog.exists_padicLog_eq_of_isAlgClosed p (F (s (.ofAdd (Pi.single i 1)))).toAdd
  obtain ⟨χ, hχ, -⟩ := exists_of_free (IsFreeFamily.of_hom (p := p) (.id _) (g := fun i : Fin n => .ofAdd (Pi.single i 1)) fun _ => rfl) b hb
  have key (a) : padicLogarithm (χ (.ofAdd a) : C) = (F (s (.ofAdd a))).toAdd := by
    rw [padicLog_char_pi, additive_pi (l := fun a => (F (s a)).toAdd) (continuous_toAdd.comp (hF.comp s.continuous)) (by simp)]
    simp only [hχ, e]
  refine ⟨χ.comp (q.comp π), fun g => ⟨(key (q (π g)).toAdd).trans ?_, fun h => ?_⟩⟩
  · have := (F.isOfFinOrder ((hq (s (q (π g)) / π g)).2 (by simp [hs]))).eq_one'
    rw [map_div, div_eq_one] at this; exact this
  · simp [show π g = 1 from (QuotientGroup.eq_one_iff g).2 h]
theorem exists_logForm_eq [Finite ι] {c : ι → G →₀ C} (h : LinearIndependent C fun i => logForm (c i)) (w : ι → C) :
    ∃ χ : Chars G C, ∀ i, logForm (c i) χ = w i := by
  obtain ⟨l, a, b, e⟩ := exists_additive p h w
  exact (exists_char_padicLog_eq (p := p) a b).imp fun χ k i => by simp only [logForm, (k _).1, e]
end Chars
end ArtinSoluble.L
