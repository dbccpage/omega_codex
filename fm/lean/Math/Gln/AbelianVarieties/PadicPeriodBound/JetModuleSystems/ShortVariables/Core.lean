import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.DisjointSums

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables Sh
set_option maxHeartbeats 1600000 in
theorem shortVariables_core_estimate (hT : BasicLawsStatement) (hK : OneLevelLawsStatement) (hF : JetLimitLawsStatement) (hD : LowPointNearlyNearest) : ShortVariableCoreStatement := fun {A} dg => by
  obtain ⟨C₁, k⟩ := hK dg
  obtain ⟨C₂, D⟩ := hD dg
  have C9 : (3 * 3 : ℝ) ≤ ((C₁ + 2) * C₂ + C₁ + 15 * C₂ + 115 : ℕ) := by exact_mod_cast (by omega)
  refine ⟨(C₁ + 2) * C₂ + C₁ + 15 * C₂ + 115, fun 𝒬 p j J ν N κ β b c x H R B η ι _ _ z b2 h₁ h₂ J0 JN N3 η0 η1 ηN ηB ηκ BR νp νq νH hQ lo hB e₀ e₁ nz mz X hX => ?_⟩
  have Z := hF _ (A.res p)
  have p0 := p.2.pos
  have p2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
  have η2 : η ^ 2 ≤ η := by nlinarith only [η0, η1]
  have B0 : 0 < B := by by_contra! n; linarith only [ηB, mul_nonneg (sq_nonneg η) (neg_nonneg.2 n)]
  have εB : η ^ 2 * B ≤ η * B := by gcongr
  have εB' : η * B ≤ B := mul_le_of_le_one_left B0.le η1
  have N3' : (3 : ℝ) ≤ N := by exact_mod_cast N3
  have B1 : 1 ≤ B := ηB.trans (εB.trans εB')
  have NR : (N : ℝ) ≤ R := (le_mul_of_one_le_left N.cast_nonneg B1).trans BR
  have R1 : 1 ≤ R := by linarith
  have Ri : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ R1
  have l1 : 1 ≤ Real.log (2 * p.1) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have ν0 : (0 : ℝ) ≤ ν := ν.cast_nonneg
  have H1 : 1 ≤ H := (one_le_mul_of_one_le_of_one_le (by linarith only [ν0]) l1).trans νH
  rw [pow_succ'] at h₁ h₂
  have β0 : 0 < β := lt_of_lt_of_le (by positivity) h₁
  haveI : NeZero β := ⟨β0.ne'⟩
  have up : ∀ a a' : ℕ, a ≤ a' → R ^ a * H ≤ R ^ a' * H := fun a a' l => by gcongr
  obtain ⟨P, P1, -, P2, f, P3, P4⟩ := k.lo_sum (c.all J) H R (J + 1) x (by linarith) (le_trans (by exact_mod_cast JN) NR) H1 fun i l =>
    k.lo_mono _ _ _ _ _ _ _ (c.sub (Nat.le_of_lt_succ l)) le_rfl le_rfl (lo i (Nat.le_of_lt_succ l)).1
  have lX : Loc c.X := ⟨_, c.dX⟩
  have lY : Loc (pair c.X (c.lo J (p.1 ^ j))) := (c.iXY J).1.pair ((c.iXY J).2.1.comp fun y i => (((y i).val : ℤ) : ZMod (p.1 ^ j)))
  have HY : JetTheory.H (pair c.X (c.lo J (p.1 ^ j))) ≤ B ^ 2 := by
    have := H_card lY
    rw [card_prod, card_fun, ZMod.card, ZMod.card, Fintype.card_fin, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Nat.cast_pow,
      Real.log_pow, Real.log_pow] at this
    linarith
  obtain ⟨S1, S2⟩ := f2 p Z c.disj (n := J + 1) (fun i l => ⟨k.lo_on _ _ _ _ (lo i (Nat.le_of_lt_succ l)).1, (lo i (Nat.le_of_lt_succ l)).2⟩)
    (Z := fun i ω => match i with | 0 => (c.X ω).val | i + 1 => ((c.B i).Y ω).val % p.1 ^ j) (Y := pair c.X (c.lo J (p.1 ^ j)))
    (by rintro (_ | i) _ _ e; exacts [congrArg ZMod.val (c.dX e), congrArg (·.val % _) (c.companion_dependsOn i e)]) J.succ_pos B0 (εB.trans εB')
    (by
      rintro (_ | i) l <;> push_cast
      · refine le_trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (red_lip p _ _)) (by positivity)) e₀
        rw [reduction_varFiltration p lX]; exact congrArg _ (fz_congr (fun _ _ e => congrArg ZMod.val e) fun _ _ e => ZMod.val_injective _ e)
      · exact le_trans (le_of_eq (congrArg (_ * dist _ ·) (fz_congr (fun _ _ => (residue_eq_iff_val_mod_eq _ _ _).1) fun _ _ => (residue_eq_iff_val_mod_eq _ _ _).2))) (e₁ i (by omega)))
    (fun _ _ e => Prod.ext (ZMod.val_injective _ (congrFun e 0)) (funext fun i => (residue_eq_iff_val_mod_eq _ _ _).2 (congrFun e i.succ)))
    (by rintro (_ | i) l _ _ e; exacts [congrArg ZMod.val (Prod.ext_iff.1 e).1, (residue_eq_iff_val_mod_eq _ _ _).1 (congrFun (Prod.ext_iff.1 e).2 ⟨i, by omega⟩)]) HY
  have H' : H ≤ R ^ (C₁ * N) * H := le_mul_of_one_le_left (by linarith) (one_le_pow₀ R1)
  have eH : (R ^ (C₁ + 2)) ^ (C₂ * N) * (R ^ (C₁ * N) * H) ≤ R ^ (((C₁ + 2) * C₂ + C₁ + 15 * C₂ + 115) * N) * H :=
    (show _ = R ^ (((C₁ + 2) * C₂ + C₁) * N) * H by ring).trans_le (up _ _ (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨u, u1, u2, u3, u4⟩ := D 𝒬 (c.all J) (R ^ (C₁ * N) * H) (R ^ (C₁ + 2)) (3 * B) (η ^ 2 * B) N ι z P (by linarith)
    (le_trans (by linarith only [mul_le_mul (N3'.trans NR) BR (by positivity) (zero_le_one.trans R1)]) (pow_le_pow_right₀ R1 (Nat.le_add_left 2 C₁))) N3 (by linarith) (by positivity) (by linarith) (eH.trans hQ)
    (fun q l a => by linarith [nz q l a]) (k.lo_mono _ _ _ _ _ _ _ subset_rfl (up _ _ (Nat.mul_le_mul_left _ JN)) (pow_le_pow_right₀ R1 (by omega)) P1)
    (by linarith only [P2, Ri, B1, S1, show nrm P ≤ _ + nrm (JetTheory.boxSum x (J + 1)) from dist_triangle _ _ _])
  have C0 : (0 : ℝ) ≤ C₂ := C₂.cast_nonneg
  have mu : ∀ i < J, dist (A.reduceFiltration p u) ((c.B i).g p.1 • A.reduceFiltration p u) ≤ (3 * C₂ + 1) * (η * B) := fun i l => by
    have r := fun s => ((c.B i).ren s).mono ((c.bI i).trans (Finset.union_subset (c.sub J.zero_le) (c.sub l)))
    have := u4 { n := ν, g := fun e s => (c.B i).g (cond e s (p.1 + s)), t := fun e => vd ν (cond e 0 p.1), ren := fun _ _ => r _
                 ent := ⟨le_trans ?_ (νH.trans H'), fun e => entries_vandermonde_consecutive_le νp (by cases e <;> simp) (νH.trans H')⟩
                 bij := fun e q m => bijective_vandermonde_consecutive q.1 (νq q m) _ } (mz i l)
    · refine (at_p hT k p νp (c.B i).g_add u).trans (abs_le_of_sq_le_sq' (le_trans this ?_) (by positivity)).2
      have : (3 * B) ^ 2 / N ≤ 9 * (η * B) ^ 2 := by rw [div_le_iff₀ (by linarith)]; linarith only [mul_le_mul_of_nonneg_left ηN (sq_nonneg B)]
      linarith only [mul_le_mul_of_nonneg_left this C0, mul_nonneg (sq_nonneg (3 * (C₂ : ℝ) - 1)) (sq_nonneg (η * B))]
    · have : (ν : ℝ) + 1 ≤ p.1 := by exact_mod_cast νp
      rw [sq]
      exact mul_le_mul (Real.log_le_self (by linarith)) (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith)) (by linarith)
  obtain ⟨m, m1, m2, m3⟩ := endpoint_at_prime_inner_bound Z c J0 p0 (by positivity) b2 h₁ h₂
  have nY := (abs_le_of_sq_le_sq' ((Z.nrm _ lY).1.trans_le HY) B0.le).2
  generalize FZ (A.res p) (pair c.X (c.lo J (p.1 ^ j))) = Y at *
  have y1 : dist (A.reduceFiltration p P) Y ≤ 4 * (η * B) := by
    have : dist (A.reduceFiltration p (JetTheory.boxSum x (J + 1))) Y ≤ 3 * (η * B) := (abs_le_of_sq_le_sq' (S2.trans (by linarith only [sq_nonneg (η * B)])) (by positivity)).2
    linarith only [this, P2, Ri, ηB, εB, dist_triangle (A.reduceFiltration p P) (A.reduceFiltration p (JetTheory.boxSum x (J + 1))) Y, red_lip p P (JetTheory.boxSum x (J + 1))]
  have u0 := nrm_nonneg u
  have y2 := m3 (A.reduceFiltration p u) (ip u P - (3 * C₂ + 37) * (η * B ^ 2)) fun i l => by
    have a1 := product_sub_product_le (A.reduceFiltration p u) (A.reduceFiltration p P) Y
    have a2 := product_sub_product_le ((c.B i).g p.1 • Y) ((c.B i).g p.1 • A.reduceFiltration p u) (A.reduceFiltration p u)
    have a3 : nrm ((c.B i).g p.1 • Y) = nrm Y := by rw [nrm, nrm, ← _root_.dist_smul ((c.B i).g p.1) Y, g_zero]
    rw [inner_smul_invariant, a3, coneInner_comm Y, coneInner_comm (_ • Y), dist_comm] at a2
    rw [red_nrm] at a1
    linarith only [a1, a2, inner_le_inner_reduction p u P, mul_le_mul u2 y1 dist_nonneg (by positivity), mul_le_mul nY (mu i l) dist_nonneg B0.le]
  have y3 := mul_le_mul u2 (Real.sqrt_le_iff.2 ⟨by positivity, ηκ⟩) (Real.sqrt_nonneg _) (by positivity)
  have y4 := dist_sq_eq (A.reduceFiltration p u) m
  rw [red_nrm] at y2 y4
  have c1 := (up _ _ (show C₁ * (J + 1) ≤ _ from Nat.mul_le_mul (by omega) JN)).trans hQ
  have y5 := ex_le (f := fun q a => dist (A.reduceFiltration q P) (z q a) ^ 2) (g := fun q a => nrm (z q a) ^ 2 - 2 * ∑ i ∈ Finset.range (J + 1), ip (A.reduceFiltration q (x i)) (z q a))
    (φ := fun q => nrm P ^ 2 + 3 * B + B * f q ^ 2) (c := nrm P ^ 2 + 5 * B) (lt_of_lt_of_le (by positivity) c1) (fun q l a => by
      have a1 := JetTheory.sum_inner_le_inner_boxSum (z q a) (fun i => A.reduceFiltration q (x i)) (J + 1)
      have a2 := product_sub_product_le (z q a) (JetTheory.boxSum (fun i => A.reduceFiltration q (x i)) (J + 1)) (A.reduceFiltration q P)
      rw [dist_comm] at a2
      simp only [dist_sq_eq, red_nrm, coneInner_comm _ (z q a)]
      linarith only [a1, a2, mul_le_mul (nz q l a) (P4 q) dist_nonneg B0.le, mul_nonneg B0.le (sq_nonneg (f q - 1)), mul_le_mul_of_nonneg_left Ri B0.le]) (by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left ((mk_le P3 𝒬).trans (mul_le_mul_of_nonneg_left c1 zero_le_two)) B0.le])
  have y6 : C₂ * (3 * B) ^ 2 / √N ≤ 9 * C₂ * (η * B ^ 2) := by
    have : 1 ≤ η * √N := (abs_le_of_sq_le_sq' (by rwa [mul_pow, Real.sq_sqrt (by positivity), one_pow]) (by positivity)).2
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
    linarith only [mul_le_mul_of_nonneg_left this (show 0 ≤ C₂ * B ^ 2 by positivity)]
  have y7 : B ≤ η * B ^ 2 := by linarith only [mul_le_mul_of_nonneg_right (ηB.trans εB) B0.le]
  have y8 : (15 * C₂ + 115) * (η * B ^ 2) ≤ (((C₁ + 2) * C₂ + C₁ + 15 * C₂ + 115 : ℕ) : ℝ) * η * B ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
  rw [← pow_succ', Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_add_one] at m1
  have key : dist (A.reduceFiltration p u) m ^ 2 + MeanOverPrimesAndTests 𝒬 (fun q a => dist (A.reduceFiltration q u) (z q a) ^ 2) ≤ X := by linarith only [dist_sq_eq u P, y2, y3, y4, y5, y6, y7, y8, m1, u3, hX]
  have x0 : 0 ≤ MeanOverPrimesAndTests 𝒬 fun q a => dist (A.reduceFiltration q u) (z q a) ^ 2 := by unfold MeanOverPrimesAndTests; positivity
  refine ⟨u, k.lo_mono _ _ _ _ _ _ _ subset_rfl eH (by rw [← pow_mul]; exact pow_le_pow_right₀ R1 (by omega)) u1, u2.trans ?_,
    by linarith only [key, sq_nonneg (dist (A.reduceFiltration p u) m)], (dist_triangle _ (projLivesOn {nm β c.l} m) _).trans (add_le_add ((lipschitz_dist_projLivesOn_le _ _ _).trans (Real.le_sqrt_of_sq_le (by linarith only [key, x0]))) ?_)⟩
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right C9 B0.le
  · rwa [pow_succ']

end JetModuleSystems.U
