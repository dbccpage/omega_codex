import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.MajorArcs.WhittakerUnfolding

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (cv)
namespace MajorArcGeometricSide
variable {r : ℕ} {S : Finset (Pl ℚ)} {K : Cut r} {c : Coef} {𝒯 : Set (Class r)} {R t L : ℝ} {A : (Fin r → Ad ℚ) → Fn r}

theorem scale (hr : 1 ≤ r) {y g} {u B M : ℝ} (v : ∀ f, Test 𝒯 f → (∀ h, ‖f h‖ ≤ 1) → (∀ h, f h ≠ 0 → |lnd h + u| ≤ 1) → ‖zeta S K c (twist y g f) 0‖ ≤ B)
    {f : Fn r} (hf : Test 𝒯 f) (M0 : 0 < M) (b : ∀ h, ‖f h‖ ≤ M) (s : ∀ h, f h ≠ 0 → |lnd h + u| ≤ 1) : ‖zeta S K c (twist y g f) 0‖ ≤ M * B := by
  have b' h : ‖((M⁻¹ : ℝ) : ℂ) * f h‖ ≤ 1 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 M0.le)]; exact (inv_mul_le_one₀ M0).2 (b h)
  have k := v _ (test_mul hr hf (ρ := fun _ => ((M⁻¹ : ℝ) : ℂ)) continuous_const b') b' fun h e => s h (right_ne_zero_of_mul e)
  have e : zeta S K c (twist y g fun h => ((M⁻¹ : ℝ) : ℂ) * f h) 0 = ((M⁻¹ : ℝ) : ℂ) * zeta S K c (twist y g f) 0 := by
    simp only [zeta, twist, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun h => by ring)
  rwa [e, norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 M0.le), inv_mul_le_iff₀ M0] at k

def wt (S : Finset (Pl ℚ)) (R C₀ x : ℝ) : (Fin r → Ad ℚ) → ℝ := {y | Within S R y}.indicator fun y => C₀ ^ rowOmega S y * den S y ^ (-((r + 1) * x))
theorem den_pos (y : Fin r → Ad ℚ) : 0 < den S y := one_pos.trans_le (one_le_den y)
theorem wt_nonneg {C₀ : ℝ} (h : 1 ≤ C₀) (x : ℝ) (y : Fin r → Ad ℚ) : 0 ≤ wt S R C₀ x y :=
  Set.indicator_nonneg (fun y _ => mul_nonneg (pow_nonneg (zero_le_one.trans h) _) (Real.rpow_nonneg (den_pos y).le _)) _

theorem dom {C₀ : ℝ} (hC : 1 ≤ C₀) (t0 : 0 ≤ t) (bA : ∀ y h, ‖A y h‖ ≤ L) (sA : ∀ y h, A y h ≠ 0 → Within S R y ∧ t + (r + 1) * Real.log (den S y) ≤ -lnd h)
    {τ : ℝ} (y) {g : G ℚ r} (hg : -lnd g ≤ τ) : ‖A y g‖ ≤ L * Real.exp (2 * τ) * wt S R C₀ 2 y := by
  have L0 : 0 ≤ L := (norm_nonneg _).trans (bA y g)
  by_cases z : A y g = 0
  · rw [z, norm_zero]; exact mul_nonneg (by positivity) (wt_nonneg hC _ _)
  · have := trade (n := r) (A := 0) (u := τ) (den_pos (S := S) y) zero_le_two (by linarith [(sA y g z).2])
    rw [mul_zero, pow_zero, Nat.cast_zero, zero_add] at this
    rw [wt, Set.indicator_of_mem (show y ∈ {y | Within S R y} from (sA y g z).1), mul_assoc, mul_left_comm (Real.exp _)]
    exact (bA y g).trans (le_mul_of_one_le_right L0 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) this))

def cut (r j : ℕ) (s : ℂ) (x : ℝ) : ℂ := cexp ((s + r / 2) * x) * tent j (-x)
theorem cut_cont (j : ℕ) (s : ℂ) : Continuous (cut r j s) :=
  (continuous_const.mul continuous_ofReal).cexp.mul (continuous_ofReal.comp ((continuous_tent₂ j).comp continuous_neg))
theorem cut_supp {j : ℕ} {s : ℂ} {x : ℝ} (h : cut r j s x ≠ 0) : j - 1 ≤ -x ∧ -x ≤ j + 1 := mem_Icc_of_tent_ne_zero (right_ne_zero_of_mul h)
theorem cut_le (j : ℕ) {s : ℂ} (hs : 0 ≤ s.re) (x : ℝ) : ‖cut r j s x‖ ≤ Real.exp ((s.re + r / 2) * (1 - j)) := by
  by_cases z : cut r j s x = 0
  · rw [z, norm_zero]; positivity
  · have e : ((s + r / 2) * x).re = (s.re + r / 2) * x := by simp
    rw [cut, norm_mul, norm_exp, e]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (norm_tent_le_one _ _)).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [(cut_supp z).1]) (by positivity)

theorem arc (hr : 1 ≤ r) {C₀ C a x : ℝ} {N j : ℕ} {s : ℂ} {g : G ℚ r} (hC : 1 ≤ C₀) (C0 : 0 ≤ C) (t0 : 0 ≤ t) (aN : a ≤ N) (hx : x ∈ Set.Ioc (1 : ℝ) 2) (hs : x ≤ s.re)
    (v : ∀ y, Within S R y → ∀ (t : ℝ) f, Test 𝒯 f → (∀ h, ‖f h‖ ≤ 1) → (∀ h, f h ≠ 0 → |lnd h + t| ≤ 1) →
      ‖zeta S K c (twist y g f) 0‖ ≤ C * C₀ ^ rowOmega S y * den S y ^ ((r + 1) * N) * Real.exp ((r / 2 - N) * t))
    (tA : ∀ y, Test 𝒯 (A y)) (bA : ∀ y h, ‖A y h‖ ≤ L) (sA : ∀ y h, A y h ≠ 0 → Within S R y ∧ t + (r + 1) * Real.log (den S y) ≤ -lnd h) (y) :
    ‖zeta S K c (twist (-y) g fun h => cut r j s (lnd h) * A y h) 0‖ ≤
      C * L * Real.exp (r / 2 + N + 2 + -(a * t) + s.re + -((s.re - x) * j)) * wt S R C₀ x y := by
  have L0 : 0 ≤ L := (norm_nonneg _).trans (bA y g)
  by_cases z : ∀ h, cut r j s (lnd h) * A y h = 0
  · simp only [zeta, twist, z, mul_zero, integral_zero, norm_zero]
    exact mul_nonneg (by positivity) (wt_nonneg hC _ _)
  obtain ⟨h₀, z⟩ := not_forall.1 z
  have s₀ := sA y h₀ (right_ne_zero_of_mul z)
  have Lp : 0 < L := (norm_pos_iff.2 (right_ne_zero_of_mul z)).trans_le (bA y h₀)
  have b h : ‖cut r j s (lnd h) * A y h‖ ≤ Real.exp ((s.re + r / 2) * (1 - j)) * L := by
    rw [norm_mul]; exact mul_le_mul (cut_le j (by linarith [hx.1]) _) (bA y h) (norm_nonneg _) (Real.exp_pos _).le
  refine (scale hr (v _ (within_neg s₀.1) j) (test_mul hr (tA y) (cut_cont j s) b) (by positivity) b fun h e => ?_).trans ?_
  · have := cut_supp (left_ne_zero_of_mul e)
    exact abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩
  have k := trade (n := r) (A := N) (x := x) (u := j + 1 - t) (den_pos (S := S) y) (by linarith [hx.1]) (by linarith [s₀.2, (cut_supp (left_ne_zero_of_mul z)).2])
  have p : 0 ≤ C₀ ^ rowOmega S y := pow_nonneg (zero_le_one.trans hC) _
  have p' : 0 ≤ den S y ^ (-((r + 1) * x)) := Real.rpow_nonneg (den_pos y).le _
  rw [wt, Set.indicator_of_mem (show y ∈ {y | Within S R y} from s₀.1), (den_neg y).1, (den_neg y).2]
  calc _ ≤ Real.exp ((s.re + r / 2) * (1 - j)) * L * (C * C₀ ^ rowOmega S y * (Real.exp ((N + x) * (j + 1 - t)) * den S y ^ (-((r + 1) * x))) * Real.exp ((r / 2 - N) * j)) := by gcongr
    _ = C * L * Real.exp ((s.re + r / 2) * (1 - j) + (N + x) * (j + 1 - t) + (r / 2 - N) * j) * (C₀ ^ rowOmega S y * den S y ^ (-((r + 1) * x))) := by
      rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg C0 L0)) (mul_nonneg p p')
      nlinarith [hx.1, hx.2, mul_nonneg t0 (show 0 ≤ N + x - a by linarith [hx.1])]

theorem swap {F : Fn r} {ρ : ℝ → ℂ} {g : G ℚ r} {τ : ℝ} {b : (Fin r → Ad ℚ) → ℝ} (og : Good g) (cA : Continuous (Function.uncurry A))
    (ck : Continuous fun h => ker S K c h * ρ (lnd h)) (ik : Integrable (fun h => ker S K c h * ρ (lnd h)) Measure.haar) (sρ : ∀ x, ρ x ≠ 0 → -x ≤ τ)
    (ib : Integrable b (muP ℚ (Fin r))) (hb : ∀ y h, -lnd h ≤ τ → ‖A y h‖ ≤ b y)
    (e : ∀ h, F h = Real.exp (lnd h) * ∫ y, psi (lastRow₄ h ⬝ᵥ (-y)) * A y h ∂muP ℚ (Fin r)) :
    ∫ h, ker S K c h * ρ (lnd h) * Real.exp (-lnd h) * F (g * h) ∂Measure.haar = ∫ y, zeta S K c (twist (-y) g fun h => ρ (lnd h) * A y h) 0 ∂muP ℚ (Fin r) := by
  have := (adelicAnalysis_average_holds ℚ (Fin r)).haar
  have i : Integrable (Function.uncurry fun h y => ker S K c h * ρ (lnd h) * (psi (lastRow₄ h ⬝ᵥ (-y)) * A y (g * h))) (Measure.haar.prod (muP ℚ (Fin r))) := by
    refine (ik.norm.mul_prod ib).mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun p => ?_)
    · exact (ck.comp continuous_fst).mul ((psi_cont.comp ((continuous_lastRow₉.comp continuous_fst).dotProduct continuous_snd.neg)).mul
        (cA.comp (continuous_snd.prodMk (continuous_const.mul continuous_fst))))
    · simp only [Function.uncurry]
      rw [norm_mul, norm_mul (psi _), psi_norm, one_mul]
      by_cases z : ρ (lnd p.1) = 0
      · simp [z]
      · exact mul_le_mul_of_nonneg_left (hb _ _ (by rw [(og _).1]; exact sρ _ z)) (norm_nonneg _)
  refine Eq.trans ?_ ((integral_integral_swap i).trans ?_)
  · refine integral_congr_ae (.of_forall fun h => ?_)
    simp only [integral_const_mul, e, (og _).1, (og _).2]
    rw [mul_assoc, ← mul_assoc ((Real.exp (-lnd h) : ℝ) : ℂ), ← ofReal_mul, ← Real.exp_add]
    simp
  · refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun h => ?_))
    simp only [twist, (og _).1, zero_mul, exp_zero]
    ring

end MajorArcGeometricSide
open MajorArcGeometricSide

theorem s_geometric (H : HilbertPeterssonConvolutionStatement) (Kr : St_ker) : St_geometric := by
  rintro r hr S c 𝒯 hc ⟨C₀, hC, V⟩
  obtain ⟨k, D⟩ := s_denom r hr S C₀ hC
  refine ⟨k + 1, fun K R a => ?_⟩
  obtain ⟨D, hD⟩ := D R
  obtain ⟨Ω, cΩ, oΩ, hΩ⟩ := exists_compact_bound_fourierCoeff hr (r - 1 - 0)
  obtain ⟨N, ⟨C, hV⟩, aN⟩ := ((V K Ω R cΩ).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop a)).exists
  obtain ⟨ck, -, -, pk, ik⟩ := Kr r hr S K c hc
  have iw x (hx : x ∈ Set.Ioc (1 : ℝ) 2) : Integrable (wt S R C₀ x) (muP ℚ (Fin r)) := (integrable_indicator_iff within_meas).2 (hD x hx).1
  have lw x (hx : x ∈ Set.Ioc (1 : ℝ) 2) : ∫ y, wt S R C₀ x y ∂muP ℚ (Fin r) ≤ |D| * (x - 1)⁻¹ ^ k := by
    rw [wt, integral_indicator within_meas]
    exact (hD x hx).2.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (pow_nonneg (inv_nonneg.2 (sub_nonneg.2 hx.1.le)) _))
  refine ⟨|C| * |D| * Real.exp (r / 2 + N + 2) * (Real.exp 2 * 2 ^ k * 4), ?_⟩
  rintro t t0 L Φ hΦ ⟨A, cA, tA, bA, sA, eA⟩
  have L0 : 0 ≤ L := (norm_nonneg _).trans (bA 0 1)
  have bF := boundedContinuous_firstStep hΦ.toBc
  have bW : Bc (whittakerFunction (firstStep Φ)) := boundedContinuous_coF bF _
  have i2 τ := (iw 2 ⟨one_lt_two, le_rfl⟩).const_mul (L * Real.exp (2 * τ))
  have eF h : firstStep Φ h = Real.exp (lnd h) * ∫ y, psi (lastRow₄ h ⬝ᵥ (-y)) * A y h ∂muP ℚ (Fin r) := by
    have ca : Continuous fun y => A y h := cA.comp (continuous_id.prodMk continuous_const)
    exact first_eq hr ca ((i2 _).mono' ca.aestronglyMeasurable (.of_forall fun y => dom hC t0 bA sA y le_rfl)) fun y => eA y h
  have sW h (z : whittakerFunction (firstStep Φ) h ≠ 0) : 0 ≤ -lnd h := not_lt.1 fun l => z (norm_le_zero_iff.1 (hΩ _ 0 h fun g hg => by
    have z y : A y (g * h) = 0 := not_not.1 fun e => by
      have := (sA _ _ e).2
      have p : 0 ≤ (r + 1) * Real.log (den S y) := mul_nonneg (by positivity) (Real.log_nonneg (one_le_den y))
      rw [(oΩ g hg h).1] at this
      linarith
    simp [eF, z]))
  have cl : Continuous fun h : G ℚ r => (lnd h : ℂ) := continuous_ofReal.comp continuous_logDet₄
  have cs (ρ : ℝ → ℂ) (j : ℕ) (hρ : ∀ x, ρ x ≠ 0 → -x ≤ j + 1) : HasCompactSupport fun h => ker S K c h * ρ (lnd h) := by
    obtain ⟨Ω', c', h'⟩ := pk (-(j + 1))
    exact .intro c' fun h hh => not_not.1 fun e => hh (h' h (left_ne_zero_of_mul e) (neg_le.1 (hρ _ (right_ne_zero_of_mul e))))
  set J : ℕ → ℂ → ℂ := fun j s => ∫ h, ker S K c h * cexp ((s - 1 + r / 2) * lnd h) * whittakerFunction (firstStep Φ) h * tent j (-lnd h) ∂Measure.haar with hJ
  have h1 j : Differentiable ℂ (J j) := by
    have := (entire (μ := Measure.haar) ((ck.mul (continuous_ofReal.comp ((continuous_tent₂ j).comp continuous_logDet₄.neg))).mul bW.cont)
      (cs (fun x => tent j (-x)) j fun x e => (mem_Icc_of_tent_ne_zero e).2).mul_right cl).comp (f := fun s : ℂ => s - 1 + r / 2) (by fun_prop)
    refine Eq.mpr (congrArg (Differentiable ℂ) (funext fun s => ?_)) this
    exact integral_congr_ae (.of_forall fun h => by simp only [Pi.mul_apply, Pi.neg_apply, Function.comp]; ring)
  have h2 (j : ℕ) x (hx : x ∈ Set.Ioc (1 : ℝ) 2) (s : ℂ) (hs : x ≤ s.re) : ‖J j s‖ ≤
      |C| * |D| * Real.exp (r / 2 + N + 2) * L * Real.exp (-(a * t)) * Real.exp s.re * (x - 1)⁻¹ ^ k * Real.exp (-((s.re - x) * j)) := by
    have c1 : Continuous fun h => ker S K c h * cut r j s (lnd h) := ck.mul ((cut_cont j s).comp continuous_logDet₄)
    have s1 := cs (cut r j s) j fun x e => (cut_supp e).2
    set κ : G ℚ r → ℂ := fun h => ker S K c h * cut r j s (lnd h) * Real.exp (-lnd h) with hκ
    have iκ : Integrable κ Measure.haar :=
      (c1.mul (continuous_ofReal.comp (Real.continuous_exp.comp continuous_logDet₄.neg))).integrable_of_hasCompactSupport s1.mul_right
    have O := (H r hr).op Set.univ _ (cv Measure.haar κ id) ⟨_, _, _, κ, id, inferInstance, iκ, measurable_id, fun _ _ => trivial, le_rfl, rfl⟩
    have e : J j s = whittakerFunction (cv Measure.haar κ id (firstStep Φ)) 1 := by
      rw [O.whittakerFunctionComm _ bF]
      refine integral_congr_ae (.of_forall fun h => ?_)
      have : cexp ((s - 1 + r / 2) * lnd h) = cexp ((s + r / 2) * lnd h) * Real.exp (-lnd h) := by
        rw [ofReal_exp, ← exp_add]; congr 1; push_cast; ring
      simp only [hκ, cut, id, one_mul, this]
      ring
    rw [e]
    refine hΩ _ _ _ fun g hg => ?_
    rw [mul_one, cv]
    simp only [hκ, id]
    rw [MajorArcGeometricSide.swap (oΩ g hg) cA c1 (c1.integrable_of_hasCompactSupport s1) (fun x e => (cut_supp e).2) (i2 _) (fun y h e => dom hC t0 bA sA y e) eF]
    refine (norm_integral_le_of_norm_le ((iw x hx).const_mul _) (.of_forall (arc hr hC (abs_nonneg C) t0 aN hx hs (fun y hy u f f1 f2 f3 => ?_) tA bA sA))).trans ?_
    · have p : 0 ≤ C₀ ^ rowOmega S y := pow_nonneg (zero_le_one.trans hC) _
      have := den_pos (S := S) y
      refine (hV y hy g hg u f f1 f2 f3).trans ?_
      gcongr
      exact le_abs_self C
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (lw x hx) (by positivity)).trans (le_of_eq ?_)
      rw [Real.exp_add, Real.exp_add, Real.exp_add]
      ring
  obtain ⟨g1, g2, g3⟩ := glue h1 (by positivity) h2
  refine ⟨_, ⟨g1, r + 2, fun s hs => ?_⟩, fun s hs => (g3 s hs).trans (le_of_eq (by ring))⟩
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨M, hM⟩ := bW.bdd
  simp only [zI, zeta, whittaker_up_eq_whittaker_firstStep hr]
  exact tents ((ik (s - 1 + r / 2) (by simp; linarith)).mul_bdd bW.cont.aestronglyMeasurable (.of_forall hM)) continuous_logDet₄.neg.measurable
    (fun h e => sW h (right_ne_zero_of_mul e)) (g2 s (by linarith))

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
