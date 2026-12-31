import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Gap.CurvesWithNodes
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Gap.LevelEstimates
import Gln.AbcConjecture.Foundations.Places.HeightLaws
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

open Filter Topology Matrix Fintype MeasureTheory
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap.Crv
open AbcFoundations HCone HarderNarasimhan Classical
open JetTheory hiding boxSum
variable {A : Arith} {d : Degree A} {C : ℝ}

theorem D_le {y : A.M.F} (f : A.Fin' y) {R h : ℝ} (r : InRange y R) (b : ∀ a, -d.deg (y.step a) ≤ h) : d.D y ≤ 2 * R * h := by
  rw [Degree.D, ← integral_neg]
  exact Fil.Within.integral_le ⟨fun _ a => top_le_iff.1 (r.1.ge.trans (y.anti a)), r.2⟩ (r.zero_le (mass_arith A)) f.1
    (fun S => -d.deg S) (by rw [d.deg_bot, neg_zero]) (by rw [d.deg_top, neg_zero]) b
theorem step_le {y : A.M.F} (f : A.Fin' y) {R : ℕ} (m : IsIntegerLabel y R) (a) : -d.deg (y.step a) ≤ d.D y := by
  rw [Degree.D, ← integral_neg]
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := Set.Ioc (⌈a⌉ - 1 : ℝ) ⌈a⌉) (d.integrable_deg f).neg
    (.of_forall fun b => neg_nonneg.2 (d.nonpos _ (f.2 b))))
  rw [setIntegral_congr_fun (g := fun _ => -d.deg (y.step a)) measurableSet_Ioc fun b e => by
    simp only [Pi.neg_apply]; rw [m.1 b, Int.ceil_eq_iff.2 e, ← m.1 a], setIntegral_const,
    Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
  ring
theorem inR {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {y : M.F} {R : ℕ} (m : IsIntegerLabel y R) : Fil.Within y R :=
  IntegerSteps.IntStep.within m.1 m.2.1 m.2.2
structure LinePointsAtPrime (p : ℕ) [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} (a k : ℕ) (F : OnePoint (ZMod p) → M.F) : Prop where
  cv : ∀ (N : Finset _) (s : ZMod p), 4 ≤ N.card →
    dist (hR p N (fun v => (a : ℝ≥0) • F v) s) (((N.card * a : ℕ) : ℝ≥0) • F s) ≤ 3 * a
  cl : ∀ s : ZMod p, dist (F s) ((F s).clip k) ≤ 4 / k ∧ nrm (F s) ≤ 1
  ip : ip (F (1 : ZMod p)) (F (0 : ZMod p)) ≤ 0
theorem loc {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} (hM : M.mass = 1) {a k : ℕ} {F : OnePoint (ZMod p) → M.F} (h : LinePointsAtPrime p a k F)
    (k4 : 4 ≤ k) (ka : k ≤ a) (hk) (y : Fin k → M.F) (hy : ∀ v, dist (y v) (F ((-(v + 1) : ℤ) : ZMod p)) ≤ 1 / k) (s : ℤ) :
    dist ((dat hk (fun v => (a : ℝ≥0) • y v) (a * k)).hn.fib (s, 1)) (((k * a : ℕ) : ℝ≥0) • F (s : ZMod p)) ≤ 9 * a := by
  have k0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have ka' : (k : ℝ) ≤ a := by exact_mod_cast ka
  have a0 : (0 : ℝ) < a := k0.trans_le ka'
  have an : (a : ℝ≥0) ≠ 0 := by exact_mod_cast a0.ne'
  let nd : Fin k ↪ OnePoint (ZMod p) := ⟨fun v => ((-(v + 1) : ℤ) : ZMod p), fun v w e => hk v w (by
    simpa using congrArg (algebraMap (ZMod p) (Kb p)) (OnePoint.coe_injective e))⟩
  set D := dat hk (fun v => (a : ℝ≥0) • y v) (a * k)
  have e := hInf_eq_fib p ((Finset.univ.map nd).map (rat p)) (fun v => Function.extend nd D.z 0 (Function.invFun (rat p) v))
    (rat p (s : ZMod p)) D (fun v => rat p (nd v)) (fun v => by simp) (fun v => (lin_eq (fun _ => rfl) v _).trans (by simp))
    fun v => by rw [Function.leftInverse_invFun (rat p).injective, nd.injective.extend_apply]
  have b1 := HeightLimitLattices.Nm.hR_lip (Finset.univ.map nd) (Function.extend nd D.z 0) (fun v => (a : ℝ≥0) • F v) (s : ZMod p)
    (c := 1 + a * (5 / k)) fun v hv => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hv
      rw [nd.injective.extend_apply]
      have b0 := mul_le_mul_of_nonneg_left (h.cl ((-(v + 1) : ℤ) : ZMod p)).1 a0.le
      have b1 := HCone.dist_smul (a : ℝ≥0) (F (nd v)) ((F (nd v)).clip k)
      rw [← Fil.smul_clip an, ← Nat.cast_mul] at b1
      have b2 := (Fil.lipschitzWith_one_clip (a * k : ℕ)).dist_le_mul ((a : ℝ≥0) • y v) ((a : ℝ≥0) • F (nd v))
      have b3 : dist (((a : ℝ≥0) • y v).clip (a * k : ℕ)) (D.z v) ≤ 1 * √M.mass := Fil.dist_round one_pos _
      rw [hM, Real.sqrt_one, dist_comm] at b3
      have b4 := dist_triangle4 (D.z v) (((a : ℝ≥0) • y v).clip (a * k : ℕ)) (((a : ℝ≥0) • F (nd v)).clip (a * k : ℕ))
        ((a : ℝ≥0) • F (nd v))
      have b5 := mul_le_mul_of_nonneg_left (hy v) a0.le
      rw [HCone.dist_smul, NNReal.coe_one, one_mul] at b2
      rw [dist_comm] at b1
      change _ * dist _ (F (nd v)) ≤ _ at b5
      change _ * dist (F (nd v)) ((F (nd v)).clip k) ≤ _ at b0
      simp only [NNReal.coe_natCast, div_eq_mul_inv] at *
      linarith
  have b2 := h.cv (Finset.univ.map nd) s (by simpa using k4)
  rw [Finset.card_map, Finset.card_fin] at b1 b2
  rw [show (k : ℝ) * (1 + a * (5 / k)) = k + 5 * a by field_simp, hR, e,
    show pt (rat (K := Kb p) p (s : ZMod p)) = ((s : Kb p), 1) from Prod.ext (map_intCast (algebraMap (ZMod p) (Kb p)) s) rfl] at b1
  linarith [dist_triangle (D.hn.fib (s, 1)) (hR p (Finset.univ.map nd) (fun v => (a : ℝ≥0) • F v) (s : ZMod p))
    (((k * a : ℕ) : ℝ≥0) • F (s : ZMod p))]

theorem pick {Q : Finset Nat.Primes} (hQ : ∀ p ∈ Q, 3 ≤ p.1) {bad : ℤ → Finset ℕ} (S : Finset ℤ) {β x : ℝ} (hb : ∀ s ∈ S, (bad s).card ≤ β)
    (G : Nat.Primes → ℝ) (hG : ∀ T : Finset Nat.Primes, ∑ p ∈ T, G p * Real.log (p : ℕ) ≤ x) (h : x + S.card * β < Q.card) :
    ∃ p ∈ Q, G p ≤ 1 ∧ ∀ s ∈ S, p.1 ∉ bad s := by
  by_contra! k
  have a := Finset.card_filter_add_card_filter_not (s := Q) fun p => p.1 ∈ S.biUnion bad
  have b : (Q.filter fun p => p.1 ∈ S.biUnion bad).card ≤ ∑ s ∈ S, (bad s).card := le_trans (Finset.card_le_card_of_injOn (·.1)
    (fun p a => (Finset.mem_filter.1 a).2) fun _ _ _ _ => Subtype.ext) Finset.card_biUnion_le
  have c := (Finset.card_nsmul_le_sum (Q.filter fun p => p.1 ∉ S.biUnion bad) _ 1 fun p a => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 a
    have : (3 : ℝ) ≤ p.1 := by exact_mod_cast hQ p a
    exact one_le_mul_of_one_le_of_one_le (not_le.1 fun l => b (Finset.mem_biUnion.2 (k p a l))).le
      ((Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9]))).trans (hG _)
  have e := Finset.sum_le_card_nsmul S _ β hb
  rw [← a] at h
  rw [← Nat.cast_le (α := ℝ)] at b
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_sum] at *
  linarith

def cv (g : ℤ → A.M.F) (a k : ℕ) : Data A.M k :=
  dat (fun _ _ e => Fin.ext (Nat.cast_injective e)) (fun v => (a : ℝ≥0) • g (-(v + 1))) (a * k)
theorem curve_parameter_eq_mul (g : ℤ → A.M.F) (a k : ℕ) : (cv g a k).RR = k * (a * k) := by simp [Data.RR, cv, dat]
theorem curve_step_eq_top_or_bot_or_step (g : ℤ → A.M.F) {a k : ℕ} (a0 : a ≠ 0) (v b) : ((cv g a k).z v).step b = ⊤ ∨ ((cv g a k).z v).step b = ⊥ ∨
    ∃ c, (g (-(v + 1))).step c = ((cv g a k).z v).step b := by
  simp only [cv, dat, intPart, Fil.round_step, Fil.step_clip_eq_ite, Fil.smul_step (Nat.cast_ne_zero.2 a0)]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
theorem isIntegerLabel_curve_fibre (g : ℤ → A.M.F) (a k s : ℕ) : IsIntegerLabel ((cv g a k).fib (s, 1)) (k * (a * k)) := by
  rw [← curve_parameter_eq_mul g, ← Data.hnCurve_fiber_of_off _ (off (fun _ => rfl) s)]
  exact Data.intLab_fib _ (by simp)
theorem glob (hA : HeightLaws d C) (g : ℤ → A.M.F) {k a T : ℕ} {U ρ L β : ℝ} (Q : Finset Nat.Primes) (bad : ℤ → Finset ℕ)
    (k4 : 4 ≤ k) (ka : k ≤ a) (kT : k ≤ T) (U0 : 100 ≤ U) (h₁ : (k * (a * k) : ℕ) ≤ U) (h₂ : (k * a : ℕ) * ρ ≤ U)
    (L1 : 1 ≤ L) (L2 : Real.log T ≤ L) (L3 : Real.log (2 * k * (k * (a * k) : ℕ)) ≤ L) (L4 : 2 + L + C * L ≤ U)
    (hQ : U ^ 6 + (2 * k + 2) * β < Q.card) (β0 : 0 ≤ β)
    (hg : ∀ s : ℤ, |s| ≤ T → A.Fin' (g s) ∧ (g s).mean = 0 ∧ InRange (g s) ρ ∧ (∀ b, -d.deg ((g s).step b) ≤ U) ∧ (bad s).card ≤ β)
    (hp : ∀ p ∈ Q, 2 * T < p.1 ∧ ∃ F, LinePointsAtPrime p.1 a k F ∧ ∀ s : ℤ, |s| ≤ T → p.1 ∉ bad s → dist (A.reduceFiltration p (g s)) (F (s : ZMod p.1)) ≤ 1 / k) :
    (∀ s ≤ T, (∀ b, -d.deg (((cv g a k).fib (s, 1)).step b) ≤ U ^ 3) ∧
      dist ((cv g a k).fib (s, 1)) (((k * a : ℕ) : ℝ≥0) • g s) ≤ 31 * a) ∧
    ip ((cv g a k).fib ((1 : ℕ), 1)) ((cv g a k).fib ((0 : ℕ), 1)) ≤ 400 * (k * a : ℕ) * a := by
  have k0 : (4 : ℝ) ≤ k := by exact_mod_cast k4
  have ka' : (k : ℝ) ≤ a := by exact_mod_cast ka
  have C0 := hA.nonneg
  have nv : ∀ v : Fin k, |(-(v + 1) : ℤ)| ≤ T := fun v => abs_le.2 ⟨by omega, by omega⟩
  let E : Arith.IntegerNodeData A k := ⟨cv g a k, fun v => gz v, fun _ => rfl, fun v => by simp [gz, det_fin_two],
    fun v => (hg _ (nv v)).1.of_steps (curve_step_eq_top_or_bot_or_step g (by omega) v), k, fun v => Finset.sup_le fun x _ => by
      have := v.2
      obtain ⟨i, j⟩ := x
      fin_cases i <;> fin_cases j <;> simp [gz] <;> omega⟩
  have RR : (E.RR : ℝ) = (k * (a * k) : ℕ) := congrArg _ (curve_parameter_eq_mul g a k)
  have sD : ∑ v, d.D (E.z v) ≤ 2 * U ^ 2 := (Finset.sum_le_card_nsmul _ _ (2 * (a * k : ℕ) * U) fun v _ =>
    D_le (E.fin v) ⟨(inR (E.int v)).low _ le_rfl, (inR (E.int v)).high⟩ fun b => by
      rcases curve_step_eq_top_or_bot_or_step g (show a ≠ 0 by omega) v b with e | e | ⟨c, e⟩
      · exact (congrArg (fun S => -d.deg S) e).trans_le (by simp only [d.deg_top]; linarith)
      · exact (congrArg (fun S => -d.deg S) e).trans_le (by simp only [d.deg_bot]; linarith)
      · exact (congrArg (fun S => -d.deg S) e).ge.trans ((hg _ (nv v)).2.2.2.1 c)).trans (by
    rw [Finset.card_fin, nsmul_eq_mul]; push_cast at h₁ ⊢; nlinarith)
  generalize hr : ((k * (a * k) : ℕ) : ℝ) = r at *
  have r0 : 0 ≤ r := hr ▸ Nat.cast_nonneg _
  have r2 : r ^ 2 ≤ U ^ 2 := by gcongr
  have r3 : C * r ^ 2 * Real.log (2 * k * r) ≤ C * U ^ 2 * L := (mul_le_mul_of_nonneg_left L3 (by positivity)).trans (by gcongr)
  have U3 := mul_le_mul_of_nonneg_left L4 (sq_nonneg U)
  have UL : 0 ≤ U ^ 2 * L := by positivity
  obtain ⟨ex, e0, e1, e2⟩ := hA.goodReduction E
  have p3 : ∀ p ∈ Q, 3 ≤ p.1 := fun p a => by have := (hp p a).1; omega
  have κ0 : (0 : ℝ) ≤ (k * a : ℕ) := Nat.cast_nonneg _
  have key : ∀ s ≤ T, (∀ b, -d.deg (((cv g a k).fib (s, 1)).step b) ≤ U ^ 3) ∧
      dist ((cv g a k).fib (s, 1)) (((k * a : ℕ) : ℝ≥0) • g s) ≤ 31 * a := fun s l => by
    have q : qq (s, 1) = ((s : ℚ), 1) := by simp [qq]
    have o := off (D := cv g a k) (fun _ => rfl) s
    have fi := (hA.node E (s, 1) isCoprime_one_right).1
    have D1 := hA.fiberHeight E (s, 1) isCoprime_one_right (q ▸ o)
    rw [q] at fi D1
    rw [Data.h, Data.hnCurve_fiber_of_off _ o] at fi
    have ht' : ht (s, 1) ≤ L := le_trans (Real.log_le_log (by simp) (by simp [l]; omega)) L2
    have D2 : d.D ((cv g a k).fib (s, 1)) ≤ U ^ 3 := by
      rw [RR] at D1
      have := (mul_le_mul_of_nonneg_left ht' (sq_nonneg r)).trans (mul_le_mul_of_nonneg_right r2 (by linarith))
      exact D1.trans (by linarith)
    have it := isIntegerLabel_curve_fibre g a k s
    refine ⟨fun b => (step_le fi it b).trans D2, ?_⟩
    have sT : |(s : ℤ)| ≤ T := by simpa using l
    obtain ⟨g1, g2, g3, g4, -⟩ := hg s sT
    have ir : InRange ((cv g a k).fib (s, 1)) r := hr ▸ ⟨(inR it).low _ le_rfl, (inR it).high⟩
    have Rz := IsRat.smul hA ⟨g1, g2, g3, D_le g1 g3 g4⟩ (k * a : ℕ)
    have e3 := fun p E' a => (e2 p E' a).2 (s, 1)
    rw [q] at e3
    change ∀ p E' _, _ → dist (A.reduceFiltration p ((cv g a k).fib (s, 1))) _ ^ 2 ≤ _ at e3
    change A.Fin' ((cv g a k).fib (s, 1)) at fi
    generalize (cv g a k).fib (s, 1) = y at *
    obtain ⟨y', z', f, n1, n2, -, -, -, -, f1, f2⟩ := round_pair (S := 3 * U) hA ((IsRat.ctr hA fi ir).mono le_rfl D2)
      (Rz.mono h₂ (B' := 2 * U ^ 2) (by rw [NNReal.coe_natCast]; nlinarith)) one_pos
      (by linarith [(ir.nrm_le (mass_arith A)).2]) (by linarith)
    obtain ⟨p, pQ, p1, p2⟩ := pick p3 (insert (s : ℤ) (Finset.univ.image fun v : Fin k => -(v + 1 : ℤ))) (β := β) (x := U ^ 6)
      (by simp only [Finset.forall_mem_insert, Finset.forall_mem_image]
          exact ⟨(hg _ sT).2.2.2.2, fun v _ => (hg _ (nv v)).2.2.2.2⟩) (fun p => 8 * (3 * U) * f p + 4 * r * ex p) (fun t => by
        have a1 := mul_le_mul_of_nonneg_left (f1 t) (show 0 ≤ 8 * (3 * U) by linarith)
        have a2 := mul_le_mul_of_nonneg_left ((e1 t).trans (mul_le_mul_of_nonneg_left (show _ ≤ U ^ 3 by
          rw [RR]; change _ + _ * Real.log (2 * k * r) ≤ _; linarith) (by positivity))) (show 0 ≤ 4 * r by linarith)
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc _ (f _), mul_assoc _ (ex _), ← Finset.mul_sum]
        rw [RR] at a2
        have CU : C ≤ U := by nlinarith
        have u3 : 0 ≤ U ^ 3 := by positivity
        have a3 := mul_le_mul_of_nonneg_left CU u3
        have a4 := mul_le_mul_of_nonneg_left r2 u3
        have a5 := mul_le_mul_of_nonneg_left U0 u3
        have a6 := mul_le_mul_of_nonneg_left U0 (show 0 ≤ U ^ 4 by positivity)
        have a7 := mul_le_mul_of_nonneg_left U0 (show 0 ≤ U ^ 5 by positivity)
        linarith) (lt_of_le_of_lt (by
        gcongr
        exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans (by
          rw [Finset.card_fin]; omega)))) hQ)
    simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at p2
    obtain ⟨pT, F, hF, nF⟩ := hp p pQ
    have hk : ∀ v w : Fin k, ((v : ℕ) : Kb p.1) = (w : ℕ) → v = w := fun v w e =>
      Fin.ext (CharP.natCast_injOn_Iio _ p.1 (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) e)
    have b1 := loc (A.res p).mass hF k4 ka hk (fun v => A.reduceFiltration p (g (-(v + 1)))) (fun v => nF _ (nv v) (p2.2 (Finset.mem_univ _))) s
    have o' : (dat hk (fun v => (a : ℝ≥0) • A.reduceFiltration p (g (-(v + 1)))) (a * k)).Off ((s : ℤ), 1) := ⟨by simp, fun v => by
      rw [lin_eq fun _ => rfl]
      have := _root_.mt (CharP.cast_eq_zero_iff (Kb p.1) p.1 (s + (v + 1))).1 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      simpa using this⟩
    have b2 := e3 p (dat hk (fun v => (a : ℝ≥0) • A.reduceFiltration p (g (-(v + 1)))) (a * k)) ⟨fun _ => rfl, fun v =>
      congrArg (Fil.round 1 0 one_pos) ((Arith.reduceFil_clip p _ _).trans (congrArg _ (Arith.reduceFil_smul p _ _))).symm, rfl⟩
      (by simpa only [Int.cast_one] using o')
    simp only [Int.cast_one] at b2
    rw [Data.hnCurve_fiber_of_off _ o'] at b1
    have b3 := mul_le_mul_of_nonneg_left (nF s sT p2.1) κ0
    rw [← NNReal.coe_natCast, ← HCone.dist_smul, ← Arith.reduceFil_smul, NNReal.coe_natCast,
      show ((k * a : ℕ) : ℝ) * (1 / k) = a by push_cast; field_simp, dist_comm] at b3
    have x1 := mul_nonneg r0 (e0 p)
    have x2 := (sq_nonneg _).trans (f2 p).1
    rw [RR] at b2
    have b4 := (dist_triangle4 _ _ _ _).trans (add_le_add_three (abs_le_of_sq_le_sq' (b2.trans (by linarith)) zero_le_one).2 b1 b3)
    obtain ⟨c1, c2⟩ := dist_centered_le (L := (A.res p).M.Sub Unit) (A.res p).mass (A.reduceFiltration p y) ((Arith.reduceFil_mean p _).trans Rz.mean)
    rw [Fil.ctr, Arith.reduceFil_mean, ← Arith.reduceFil_addConst, ← Fil.ctr] at c1
    rw [Arith.reduceFil_mean] at c2
    have c3 := Fil.dist_addConst_self (mass_arith A) y (-y.mean)
    rw [abs_neg, ← Fil.ctr] at c3
    generalize ((k * a : ℕ) : ℝ≥0) • g s = z at *
    have c4 : dist y' z' ≤ dist (A.reduceFiltration p y') (A.reduceFiltration p z') + 1 := (abs_le_of_sq_le_sq' ((f2 p).2.trans (by
      linarith [dist_nonneg (x := A.reduceFiltration p y') (y := A.reduceFiltration p z')])) (by positivity)).2
    linarith [lipschitz_dist_reduction_le p y' y.ctr, lipschitz_dist_reduction_le p z' z, dist_triangle4_left y' z' y.ctr z, dist_triangle_left y z y.ctr,
      dist_triangle4_right (A.reduceFiltration p y') (A.reduceFiltration p z') (A.reduceFiltration p y.ctr) (A.reduceFiltration p z)]
  refine ⟨key, ?_⟩
  have T1 : |(1 : ℤ)| ≤ T := by rw [abs_one]; omega
  have T0 : |(0 : ℤ)| ≤ T := by simp
  obtain ⟨p, pQ, -, p2⟩ := pick p3 {1, 0} (β := β) (x := U ^ 6) (by simpa using ⟨(hg _ T1).2.2.2.2, (hg _ T0).2.2.2.2⟩) 0
    (fun t => by simp; positivity) (lt_of_le_of_lt (by gcongr; simp) hQ)
  obtain ⟨-, F, hF, nF⟩ := hp p pQ
  have a1 := nF 1 T1 (p2 _ (by simp))
  have a0 := nF 0 T0 (p2 _ (by simp))
  rw [Int.cast_one] at a1
  rw [Int.cast_zero] at a0
  have two : ∀ {X : Type} [MetricSpace X] [HCone X] [Hadamard X] (x y x' y' : X) {c e : ℝ}, dist x x' ≤ e → dist y y' ≤ e →
      nrm x' ≤ c → nrm y' ≤ c → nrm x ≤ c + e ∧ nrm y ≤ c + e ∧ ip x y ≤ ip x' y' + (2 * c + e) * e := fun x y x' y' c e a b s t => by
    have n1 : nrm x ≤ c + e := (dist_triangle x x' 0).trans (add_comm c e ▸ add_le_add a s)
    have := (product_sub_product_le x y y').trans (mul_le_mul n1 b dist_nonneg ((nrm_nonneg _).trans n1))
    have u := (product_sub_product_le y' x x').trans (mul_le_mul t a dist_nonneg ((nrm_nonneg _).trans t))
    rw [coneInner_comm y', coneInner_comm y'] at u
    exact ⟨n1, (dist_triangle y y' 0).trans (add_comm c e ▸ add_le_add b t), by linarith⟩
  obtain ⟨n1, n0, i1⟩ := two _ _ _ _ a1 a0 (hF.cl _).2 (hF.cl _).2
  rw [Arith.norm_reduceFil] at n1 n0
  have ik : 1 / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have i2 : ip (g 1) (g 0) ≤ 3 * (1 / k) := by
    have := mul_le_mul_of_nonneg_right ik (show 0 ≤ 1 / (k : ℝ) by positivity)
    linarith [Arith.inner_le_inner_reduceFil p (g 1) (g 0), hF.ip]
  have i3 := (two _ _ _ _ (c := (k * a : ℕ) * 2) (key 1 (by omega)).2 (key 0 (by omega)).2
    ((nrm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (n1.trans (by linarith)) κ0))
    ((nrm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (n0.trans (by linarith)) κ0))).2.2
  have i4 := mul_le_mul_of_nonneg_left i2 (mul_nonneg κ0 κ0)
  rw [show ((k * a : ℕ) : ℝ) * (k * a : ℕ) * (3 * (1 / k)) = 3 * (k * a : ℕ) * a by push_cast; field_simp] at i4
  rw [coneInner_smul_smul] at i3
  have := mul_le_mul_of_nonneg_right k0 (mul_self_nonneg (a : ℝ))
  push_cast at i3 i4 ⊢
  nlinarith

end PeriodBoundJetGap.Gap.Crv
