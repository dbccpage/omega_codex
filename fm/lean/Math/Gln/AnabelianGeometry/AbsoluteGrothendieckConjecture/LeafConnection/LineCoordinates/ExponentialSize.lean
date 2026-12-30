import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.ProductCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
open Filter Topology AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pow_prime_le_div_of_le_expConvergenceRadius {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ expConvergenceRadius p) : s ^ p ≤ s / p := by
  have h1 : s ^ (p - 1) ≤ (p : ℝ)⁻¹ := by
    rw [← padicExpRadius_pow]; exact pow_le_pow_left₀ h0 h _
  rw [pow_prime_eq_pow_pred_mul (p := p) s, div_eq_mul_inv, mul_comm s]
  exact mul_le_mul_of_nonneg_right h1 h0

theorem div_lt_pow_prime_of_expConvergenceRadius_lt {s : ℝ} (h : expConvergenceRadius p < s) : s / p < s ^ p := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have h1 : (p : ℝ)⁻¹ < s ^ (p - 1) := by
    rw [← padicExpRadius_pow]
    exact pow_lt_pow_left₀ h hom.le (by have := (Fact.out : p.Prime).two_le; omega)
  rw [pow_prime_eq_pow_pred_mul (p := p) s, div_eq_mul_inv, mul_comm s]
  exact mul_lt_mul_of_pos_right h1 (hom.trans h)

structure isCharacterSizeSequence (p : ℕ) (φ : ℕ → ℝ) (x : ℝ) : Prop where
  nn : ∀ k, 0 ≤ φ k
  up : ∀ k, φ (k + 1) ≤ max (φ k ^ p) (φ k / p)
  lo : ∀ k, φ k ^ p ≤ max (φ (k + 1)) (φ k / p)
  sm : ∀ k, x / p ^ k < expConvergenceRadius p → φ k = x / p ^ k
  gen : ∀ k, x / p ^ k ≠ expConvergenceRadius p

theorem c1_small (x : ℝ) (k : ℕ) : ∃ j, x / (p : ℝ) ^ (k + j) < expConvergenceRadius p := by
  have hp := c1_p_one (p := p)
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (x / expConvergenceRadius p) hp
  refine ⟨j, ?_⟩
  rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hom]
  exact hj.trans_le (pow_le_pow_right₀ hp.le (by omega))

theorem c1_seq_le {φ : ℕ → ℝ} {x t : ℝ} (S : isCharacterSizeSequence p φ x) {k : ℕ} (h : φ k ≤ t) (ht : t ≤ expConvergenceRadius p) :
    x / p ^ k ≤ t := by
  have hp := c1_p_one (p := p)
  have t0 := (S.nn k).trans h
  have key : ∀ j, φ (k + j) ≤ t / p ^ j := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have h1 : φ (k + j) ≤ expConvergenceRadius p := ih.trans ((div_le_self t0 (one_le_pow₀ hp.le)).trans ht)
      refine (S.up (k + j)).trans ((max_le (pow_prime_le_div_of_le_expConvergenceRadius (S.nn _) h1) le_rfl).trans ?_)
      rw [pow_succ, ← div_div]; gcongr
  obtain ⟨j, hj⟩ := c1_small (p := p) x k
  have := key j
  rwa [S.sm _ hj, pow_add, ← div_div, div_le_div_iff_of_pos_right (by positivity)] at this

theorem c1_seq_lt {φ φ' : ℕ → ℝ} {x x' : ℝ} (S : isCharacterSizeSequence p φ x) (S' : isCharacterSizeSequence p φ' x') (h : x' < x) :
    φ' 0 < φ 0 := by
  have hp := c1_p_one (p := p)
  have hk : ∀ k : ℕ, x' / (p : ℝ) ^ k < x / p ^ k := fun k => by gcongr
  have key : ∀ j k, x / (p : ℝ) ^ (k + j) < expConvergenceRadius p → φ' k < φ k := fun j => by
    induction j with
    | zero => intro k h0; rw [S.sm k h0, S'.sm k ((hk k).trans h0)]; exact hk k
    | succ j ih =>
      intro k h0
      have h1 := ih (k + 1) (by rwa [add_right_comm, add_assoc])
      by_contra hc
      rw [not_lt] at hc
      rcases le_or_gt (φ' k) (expConvergenceRadius p) with h2 | h2
      · have h3 := c1_seq_le S hc h2
        rw [S'.sm k (lt_of_le_of_ne (c1_seq_le S' h2 le_rfl) (S'.gen k))] at h3
        exact absurd (hk k) h3.not_gt
      · have h3 := div_lt_pow_prime_of_expConvergenceRadius_lt h2
        have h4 : φ' k ^ p ≤ φ' (k + 1) := (le_max_iff.1 (S'.lo k)).resolve_right h3.not_ge
        have h5 : φ (k + 1) ≤ φ' k ^ p := (S.up k).trans (max_le (pow_le_pow_left₀ (S.nn k) hc p)
          (le_trans (by gcongr) h3.le))
        exact absurd h1 (h5.trans h4).not_gt
  obtain ⟨j, hj⟩ := c1_small (p := p) x 0
  exact key j 0 hj

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ} {r ρ : Fin (m + 1) → ℝ}

theorem c1_Le_g {f : PS m CC} (hf : MvPowerSeries.IsRestricted r f) : HasGaussNormLe r f (polyradiusGaussNorm r f) :=
  ⟨hf, fun I => by rw [← finsupp_prod_pow_eq_prod]; exact norm_coeff_mul_le_polyradiusGaussNorm hf I⟩

theorem c1_g_le (hr : ∀ i, 0 ≤ r i) {f : PS m CC} {K : ℝ} (hf : HasGaussNormLe r f K) : polyradiusGaussNorm r f ≤ K :=
  polyradiusGaussNorm_le_of_forall_le (Le_nonneg hr hf) fun t => by rw [finsupp_prod_pow_eq_prod]; exact hf.2 t

def c1O (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] (hρ : ∀ i, 0 ≤ ρ i) : Subring (PS m CC) where
  carrier := {f | HasGaussNormLe ρ f 1}
  mul_mem' hf hg := by simpa using gaussLe_mul hρ hf hg
  one_mem' := gaussLe_one₂ ρ
  add_mem' hf hg := by simpa using gaussLe_add hρ hf hg
  zero_mem' := gaussLe_zero ρ zero_le_one
  neg_mem' hf := gaussLe_neg hf

theorem c1_binom (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hρ : ∀ i, 0 < ρ i) {F : PS m CC} (hF : HasGaussNormLe ρ F 1) (n : ℕ) :
    polyradiusGaussNorm ρ (F ^ p ^ n - 1) ≤ max (polyradiusGaussNorm ρ (F - 1) ^ p ^ n) (polyradiusGaussNorm ρ (F - 1) / p) ∧
    polyradiusGaussNorm ρ (F - 1) ^ p ^ n ≤ max (polyradiusGaussNorm ρ (F ^ p ^ n - 1)) (polyradiusGaussNorm ρ (F - 1) / p) := by
  have hn := fun i => (hρ i).le
  have hu : F - 1 ∈ c1O CC hn := sub_mem hF (one_mem _)
  obtain ⟨w, hw⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (⟨F - 1, hu⟩ : c1O CC hn) 1 n
  have e := congrArg Subtype.val hw
  push_cast at e
  rw [sub_add_cancel, one_pow, mul_one, ← map_natCast (MvPowerSeries.C : CC →+* PS m CC)] at e
  have hg := c1_Le_g (r := ρ) hu.1
  have h1 := gaussLe_mul hn (gaussLe_mul hn (gaussLe_C (p : CC)) hg) w.2
  rw [mul_one, hp, mul_comm (p : ℝ)⁻¹, ← div_eq_mul_inv] at h1
  have h2 : F ^ p ^ n - 1 ∈ c1O CC hn := sub_mem (pow_mem hF _) (one_mem _)
  refine ⟨c1_g_le hn ?_, ?_⟩
  · have := gaussLe_add hn (c1_Le_pow hn hg (p ^ n)) h1
    rwa [show (F - 1) ^ p ^ n + MvPowerSeries.C (p : CC) * (F - 1) * w.1 = F ^ p ^ n - 1 by rw [e]; ring] at this
  · have hpw : ∀ k : ℕ, polyradiusGaussNorm ρ ((F - 1) ^ k) = polyradiusGaussNorm ρ (F - 1) ^ k := fun k => by
      induction k with
      | zero => simpa using polyradiusGaussNorm_C ρ (1 : CC)
      | succ k ih => rw [pow_succ, pow_succ, polyradiusGaussNorm_mul hρ (c1_Le_pow hn hg k).1 hu.1, ih]
    rw [← hpw]
    have := gaussLe_sub hn (c1_Le_g (r := ρ) h2.1) h1
    rw [show F ^ p ^ n - 1 - MvPowerSeries.C (p : CC) * (F - 1) * w.1 = (F - 1) ^ p ^ n by rw [e]; ring] at this
    exact c1_g_le hn this

variable [CharZero CC] {h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}

theorem c1_ex_small (hL : Lin io β) (hr : ∀ i, 0 ≤ r i) {z : Fin (m + 1) → CC} {x : ℝ}
    (hz : ∀ i, r i * ‖z i‖ ≤ x) (hx : x < expConvergenceRadius p) : HasGaussNormLe r (ex z - 1 : PS m CC) x := by
  classical
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have x0 : 0 ≤ x := (mul_nonneg (hr 0) (norm_nonneg _)).trans (hz 0)
  have x1 : x ≤ 1 := hx.le.trans padicExpRadius_le_one
  have h1 : ∀ i, HasGaussNormLe r (inV i (es (z i)) - 1 : PS m CC) x := fun i => by
    rw [← substCoordinateAlgHom_eq_inVariable, ← map_one (substCoordinateAlgHom i), ← map_sub, substCoordinateAlgHom_eq_inVariable, polydiscBound_inVariable_iff, c1_le_iff]
    have hi : Lin io (fun _ : Fin (0 + 1) => β i) := ⟨hL.1, fun _ => hL.2 i⟩
    refine ⟨?_, fun n => ?_⟩
    · rw [sub_eq_add_neg]
      exact PowerSeries.isRestricted.add _ (c1_le_iff.1 (boundedOnClosedDisc_expSeries hi (hr i) ((hz i).trans_lt hx))).1
        (PowerSeries.isRestricted.neg _ (PowerSeries.isRestricted_one _))
    · rcases n with _ | n
      · rw [map_sub, coeff_expSeries_eq_pow_div_factorial₃]; simpa using x0
      rw [map_sub, PowerSeries.coeff_one, if_neg n.succ_ne_zero, sub_zero, coeff_expSeries_eq_pow_div_factorial₃]
      have := hr i
      refine (mul_le_mul_of_nonneg_right (norm_pow_div_factorial_le_div_radius_pow_pred (W71.Fn.fn_padic io hL.1) (z i) (n + 1))
        (by positivity)).trans ?_
      rw [Nat.add_sub_cancel, div_mul_eq_mul_div, ← mul_pow, mul_comm ‖z i‖, pow_succ, mul_div_right_comm, ← div_pow]
      refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) ?_)).trans (hz i)
      exact (div_le_one hom).2 ((hz i).trans hx.le)
  rw [c1_ex_prod]
  refine Finset.prod_induction _ (fun f => HasGaussNormLe r (f - 1) x) (fun a b ha hb => ?_)
    (by simpa using gaussLe_zero r x0) fun i _ => h1 i
  have := gaussLe_add hr (gaussLe_mono (gaussLe_mul hr ha hb) (mul_le_of_le_one_left x0 x1)) (gaussLe_add hr ha hb)
  rwa [max_self, max_self, show (a - 1) * (b - 1) + (a - 1 + (b - 1)) = a * b - 1 by ring] at this

theorem linearExponent_prime_pow_smul (hL : Lin io β) (i : Fin (m + 1)) (a : Fin h → ℤ_[p]) (k : ℕ) :
    β i (p ^ k • a) = (p : CC) ^ k * β i a := by
  rw [(hL.2 i).2 (p ^ k • a), (hL.2 i).2 a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by simp [mul_assoc]

theorem radius_mul_norm_exponent_prime_pow_smul (hL : Lin io β) (i : Fin (m + 1)) (a : Fin h → ℤ_[p]) (k : ℕ) :
    r i * ‖β i (p ^ k • a)‖ = r i * ‖β i a‖ / p ^ k := by
  have hi : Lin io (fun _ : Fin (0 + 1) => β i) := ⟨hL.1, fun _ => hL.2 i⟩
  rw [linearExponent_prime_pow_smul hL, norm_mul, norm_pow, c1_norm_p hi, inv_pow]; ring

theorem c1_nu_pow (Q : DiscCoordinates β) (hL : Lin io β) (hr : Gen β r) (y : Fin (m + 1) → Fin h → ℤ_[p]) (n : ℕ) :
    Q.nu r (ex (fun i => β i (y i)) - 1) ≤ 1 ∧
    Q.nu r (ex (fun i => β i (p ^ n • y i)) - 1) ≤
      max (Q.nu r (ex (fun i => β i (y i)) - 1) ^ p ^ n) (Q.nu r (ex (fun i => β i (y i)) - 1) / p) ∧
    Q.nu r (ex (fun i => β i (y i)) - 1) ^ p ^ n ≤
      max (Q.nu r (ex (fun i => β i (p ^ n • y i)) - 1)) (Q.nu r (ex (fun i => β i (y i)) - 1) / p) := by
  have hi : Lin io (fun _ : Fin (0 + 1) => β 0) := ⟨hL.1, fun _ => hL.2 0⟩
  have hρ := fun i => (Q.ρ_pos i (r i) (hr i)).1
  have hF := Q.up r hr _ 1 zero_le_one (HLe_ex_one y)
  have e : (fun i => β i (p ^ n • y i)) = p ^ n • fun i => β i (y i) := by
    funext i; rw [linearExponent_prime_pow_smul hL]; simp
  simp only [DiscCoordinates.nu, e, OpenSubgroupModule.GaussPointLeaf.expSeries_nsmul, coordSubst_sub Q.l_zero, coordSubst_pow Q.l_zero, coordSubst_one Q.l_zero]
  refine ⟨c1_g_le (fun i => (hρ i).le) ?_, c1_binom (c1_norm_p hi) hρ hF n⟩
  simpa using gaussLe_sub (fun i => (hρ i).le) hF (gaussLe_one₂ _)

theorem c1_seq (Q : DiscCoordinates β) (hL : Lin io β) (hr : Gen β r)
    (h1 : ∀ f, MvPowerSeries.IsRestricted r f → Q.nu r f = polyradiusGaussNorm r f)
    (y : Fin (m + 1) → Fin h → ℤ_[p]) (j : Fin (m + 1)) (hj : ∀ i, r i * ‖β i (y i)‖ ≤ r j * ‖β j (y j)‖) :
    isCharacterSizeSequence p (fun k => Q.nu r (ex (fun i => β i (p ^ k • y i)) - 1)) (r j * ‖β j (y j)‖) := by
  have hp := c1_p_one (p := p)
  have hn := fun i => (hr i).1.le
  have st := fun k => (c1_nu_pow Q hL hr (fun i => p ^ k • y i) 1).2
  simp only [smul_smul, pow_one, ← pow_succ'] at st
  refine ⟨fun k => polyradiusGaussNorm_nonneg _ _, fun k => (st k).1, fun k => (st k).2, fun k hk => ?_, fun k => ?_⟩
  · have hs := c1_ex_small hL hn (z := fun i => β i (p ^ k • y i))
      (fun i => by rw [radius_mul_norm_exponent_prime_pow_smul hL]; exact div_le_div_of_nonneg_right (hj i) (by positivity)) hk
    refine (h1 _ hs.1).trans (le_antisymm (c1_g_le hn hs) ?_)
    have := (c1_Le_g hs.1).2 (Finsupp.single j 1)
    rw [c1_prod_single, map_sub, OpenSubgroupModule.GaussPointLeaf.coeff_expSeries, MvPowerSeries.coeff_one, if_neg (by simp),
      Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)] at this
    rw [← radius_mul_norm_exponent_prime_pow_smul hL, mul_comm]
    simpa using this
  · rw [← radius_mul_norm_exponent_prime_pow_smul hL]; exact (hr j).2.2 _

theorem c1_nu_lt (Q : DiscCoordinates β) (hL : Lin io β) (hr : Gen β r)
    (h1 : ∀ f, MvPowerSeries.IsRestricted r f → Q.nu r f = polyradiusGaussNorm r f)
    (y y' : Fin (m + 1) → Fin h → ℤ_[p]) (i0 : Fin (m + 1))
    (hy : ∀ i, r i * ‖β i (y' i)‖ < r i0 * ‖β i0 (y i0)‖) :
    Q.nu r (ex (fun i => β i (y' i)) - 1) < Q.nu r (ex (Pi.single i0 (β i0 (y i0))) - 1) := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => r i * ‖β i (y' i)‖
  have e : (fun i => β i ((Pi.single i0 (y i0) : Fin (m + 1) → Fin h → ℤ_[p]) i)) = Pi.single i0 (β i0 (y i0)) := by
    funext i
    by_cases hi : i = i0
    · subst hi; simp
    · simp [hi, additiveForm_apply_zero (beta_add_of_lin io fun i => (hL.2 i).2)]
  have S := c1_seq Q hL hr h1 (Pi.single i0 (y i0)) i0 fun i => by
    rw [congrFun e i, congrFun e i0]
    by_cases hi : i = i0
    · rw [hi]
    · simpa [hi] using mul_nonneg (hr i0).1.le (norm_nonneg _)
  have := c1_seq_lt S (c1_seq Q hL hr h1 y' j hj) (by simpa using hy j)
  simpa only [pow_zero, one_smul, e] using this

theorem c1_nu_rho (Q : DiscCoordinates β) (hL : Lin io β) (hr : Gen β r) (y : Fin (m + 1) → Fin h → ℤ_[p]) (k : ℕ)
    (hy : ∀ i, r i * ‖β i (y i)‖ ≤ (p : ℝ) ^ k) :
    Q.nu r (ex (fun i => β i (y i)) - 1) ≤ AbsoluteGrothendieck.SenDataFromTilt.Stmt.torsionPointRadius p (k + 1) := by
  have hp := c1_p_one (p := p)
  have hn := fun i => (hr i).1.le
  obtain ⟨a1, -, a2⟩ := c1_nu_pow Q hL hr y (k + 2)
  have hlt : (p : ℝ) ^ k / p ^ (k + 2) < (p : ℝ)⁻¹ := by
    rw [div_lt_iff₀ (by positivity), ← div_eq_inv_mul, lt_div_iff₀ (by positivity), ← pow_succ]
    exact pow_lt_pow_right₀ hp (by omega)
  have hs := c1_ex_small hL hn (z := fun i => β i (p ^ (k + 2) • y i))
    (fun i => by rw [radius_mul_norm_exponent_prime_pow_smul hL]; exact div_le_div_of_nonneg_right (hy i) (by positivity)) (hlt.trans_le inv_prime_le_expConvergenceRadius₃)
  have a3 := c1_g_le (fun i => (Q.ρ_pos i (r i) (hr i)).1.le) (Q.up r hr _ _ (by positivity)
    (HLe_of_Le (additiveForm_apply_zero (beta_add_of_lin io fun i => (hL.2 i).2)) hs))
  have a4 := (a2.trans (max_le (a3.trans hlt.le) (by rw [inv_eq_one_div]; gcongr))).trans inv_prime_le_expConvergenceRadius₃
  have e : AbsoluteGrothendieck.SenDataFromTilt.Stmt.torsionPointRadius p (k + 1) ^ p ^ (k + 2) = expConvergenceRadius p := by
    rw [AbsoluteGrothendieck.SenDataFromTilt.Stmt.torsionPointRadius, expConvergenceRadius, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    push_cast; field_simp
  rw [← e] at a4
  exact (pow_le_pow_iff_left₀ (polyradiusGaussNorm_nonneg _ _) (Real.rpow_nonneg (by positivity) _)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 a4

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
