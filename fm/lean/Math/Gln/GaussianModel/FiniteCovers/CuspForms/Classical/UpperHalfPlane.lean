import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.Casimir
import Gln.GaussianModel.FiniteCovers.Statement.ClassicalModularForms
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.CuspDecay

noncomputable section
namespace FiniteCoverTheory.Rational
open Filter Topology Maass.Automorphic.Series CongruenceSubgroup Statement
open UpperHalfPlane hiding I
open Complex (I)
open scoped Laplacian MatrixGroups ModularForm
variable {k : ℤ} {F : ℂ → ℂ} {f : ℍ → ℂ} {g : Mat} {z μ s : ℂ} {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}

theorem turn_modular (γ : SL(2, ℤ)) (z : ℍ) : turn k F (toReal γ) z = F ↑(γ • z) / (γ 1 0 * z + γ 1 1) ^ k := by
  rw [coe_specialLinearGroup_apply]; simp [turn, act, den, div_eq_mul_inv]

theorem turn_slash (γ : SL(2, ℤ)) (z : ℍ) : turn k F (toReal γ) z = ((fun z : ℍ => F z) ∣[k] γ) z := by
  rw [turn_modular, ModularForm.SL_slash_apply, ModularGroup.denom_apply, zpow_neg]; rfl

theorem turn_upper (t : ℝ) : turn k F !![1, t; 0, 1] z = F (t + z) := by simp [turn, act, den, add_comm]

theorem norm_turn (p : 0 < g.det) : ‖turn k F g z‖ * √z.im ^ k = ‖F (act g z)‖ * √(act g z).im ^ k := by
  rw [turn, norm_mul, norm_zpow, mul_assoc, ← mul_zpow, act_im, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_mul p.le]
  simp [abs_of_nonneg, div_mul_eq_mul_div]

theorem root_ne (p : ℕ) [NeZero p] : ((√p : ℝ) : ℂ) ≠ 0 := by simp [NeZero.ne p]

theorem eq_root_mul (p : ℕ) : (p : ℂ) = (√p : ℝ) * (√p : ℝ) := by exact_mod_cast (Real.mul_self_sqrt p.cast_nonneg).symm

theorem sum_turn (p : ℕ) [NeZero p] (c : ℂ) : ∑ x : Option (ZMod p), x.elim c 1 * turn k F (toReal (coset x)) z =
    √p * (c * p ^ (k - 1) * F (p * z) + (∑ b ∈ .range p, F ((z + b) / p)) / p) / (√p : ℝ) ^ (k - 1) := by
  have r := root_ne p
  rw [← Finset.sum_nbij' (s := .univ) (ZMod.val (n := p)) Nat.cast (by simp [ZMod.val_lt]) (by simp) (by simp)
    (fun _ m => ZMod.val_cast_of_lt (Finset.mem_range.1 m)) fun _ _ => rfl]
  simp [Fintype.sum_option, turn, act, den, coset, ← Finset.sum_mul, -ZMod.natCast_val]
  generalize F (p * z) = A, ∑ b : ZMod p, F ((z + b.val) / p) = B
  simp only [eq_root_mul p, mul_zpow, div_zpow, zpow_sub_one₀ r]; field_simp

theorem onGroup (smooth : ∀ {z : ℂ}, 0 < z.im → ContDiffAt ℝ 2 (f ∘ ofComplex) z)
    (eigen : ∀ g : Mat, 0 < g.det → laplace k (turn k (f ∘ ofComplex) g) = (s ^ 2 - 1 / 4) * turn k (f ∘ ofComplex) g I)
    (modular : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * (γ 1 0 * z + γ 1 1) ^ k * f z) (ne : f ≠ 0)
    (bounded : ∃ C, ∀ z, ‖f z‖ * √z.im ^ k ≤ C) (cuspidal : ∀ (γ : SL(2, ℤ)) (z : ℍ), ∫ x in (0 : ℝ)..N, (f ∣[k] γ) (x +ᵥ z) = 0)
    (hecke : ∀ (p : ℕ) [Fact p.Prime], ¬p ∣ N → ∀ z : ℍ,
      χ p * p ^ (k - 1) * f (ofComplex (p * z)) + (∑ b ∈ .range p, f (ofComplex ((z + b) / p))) / p = a p * (√p : ℝ) ^ (k - 1) * f z) :
    OnGroup χ (turn k (f ∘ ofComplex) · I) s a := by
  have point {g : Mat} (p : 0 < g.det) : ∃ (z : ℍ) (c : ℂ), ∀ h, turn k (f ∘ ofComplex) (h * g) I = turn k (f ∘ ofComplex) h z * c :=
    ⟨⟨_, act_pos p I_pos⟩, _, fun _ => turn_mul p I_pos⟩
  refine ⟨smooth_turn smooth, fun p => ?_, fun _ => turn_smul, fun {γ g} m p => ?_, ?_, bounded.imp fun C b g p => ?_, fun γ _ p => ?_, fun q _ g n p => ?_⟩
  · rw [casimir_turn smooth p, eigen _ p]; ring
  · obtain ⟨z, c, e⟩ := point p
    have n : (γ 1 0 * z + γ 1 1 : ℂ) ≠ 0 := den_ne (g := toReal γ) (by simp) z.2
    rw [e, turn_modular, Function.comp, ofComplex_apply, modular γ m, ← one_mul g, e]
    simp [turn, act, den]; field_simp
  · obtain ⟨z, n⟩ := Function.ne_iff.1 ne
    have p : 0 < !![z.im, z.re; 0, 1].det := by simp [z.im_pos]
    exact ⟨_, p, mul_ne_zero (by simpa [act, den, (add_comm ..).trans z.re_add_im] using n) (zpow_ne_zero _ (factor_ne p I_pos))⟩
  · have := b ⟨_, act_pos p I_pos⟩
    simpa using (norm_turn (k := k) (F := f ∘ ofComplex) (z := I) p).trans_le (by rwa [Function.comp, ofComplex_apply_of_im_pos (act_pos p I_pos)])
  · obtain ⟨z, c, e⟩ := point p
    rw [← zero_mul c, ← cuspidal γ z, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← mul_assoc, e, turn_mul (by simp) z.2, turn_upper, ← coe_vadd, turn_slash]; simp
  · obtain ⟨z, c, e⟩ := point p
    have r := root_ne q
    simp only [e, ← mul_assoc, ← Finset.sum_mul, sum_turn, Function.comp_apply, hecke q n]
    rw [← one_mul g, e]; simp [turn, act, den]; field_simp

theorem exists_period (N : ℕ) (γ : SL(2, ℤ)) : ∃ δ ∈ Gamma1 N, γ * ModularGroup.T ^ (N : ℤ) = δ * γ :=
  have m := Gamma_mem.1 ((Gamma_normal N).conj_mem _ (ModularGroup_T_pow_mem_Gamma N N dvd_rfl) γ)
  ⟨_, (Gamma1_mem ..).2 ⟨m.1, m.2.2.2, m.2.2.1⟩, (inv_mul_cancel_right ..).symm⟩

variable [NeZero N]

theorem maass_bounded (h : IsMaassForm χ μ f) : ∃ C, ∀ z, ‖f z‖ ≤ C := by
  have e : HasEigenvalue μ f := ⟨h.smooth, h.laplace⟩
  have i (γ) (m : γ ∈ Gamma1 N) (z) : f (γ • z) = f z := by rw [h.modular γ (Gamma1_in_Gamma0 N m), ((Gamma1_mem ..).1 m).2.1, map_one, one_mul]
  suffices _ by simpa using ModularGroup.exists_bound_of_subgroup_invariant_of_isBigO e.continuous le_rfl this i
  intro γ
  obtain ⟨δ, m, q⟩ := exists_period N γ
  obtain ⟨κ, p, o⟩ := (e.comp_int γ).decay (W := N) (by simp [NeZero.pos]) (fun z => by
    rw [← i δ m (γ • z), ← mul_smul, ← q, mul_smul, modular_T_zpow_smul]; rfl) (h.growth γ).choose_spec (h.cuspidal γ)
  exact o.trans (.of_norm_le fun z => by simpa using (mul_pos p z.im_pos).le)

theorem maass_onGroup (h : IsMaassEigenform χ (1 / 4 - s ^ 2) f a) : OnGroup χ (turn 0 (f ∘ ofComplex) · I) s a := by
  have e : HasEigenvalue _ f := ⟨h.smooth, h.laplace⟩
  refine onGroup e.twice (fun g p => ?_) (by simpa only [zpow_zero, mul_one] using h.modular) h.ne_zero (by simpa using maass_bounded h.1)
    (by simpa only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one] using h.cuspidal) fun p P n z => ?_
  · let γ : GL (Fin 2) ℝ := .mkOfDetNeZero g p.ne'
    have q : turn 0 (f ∘ ofComplex) g =ᶠ[𝓝 I] (fun z => f (γ • z)) ∘ ofComplex := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds I_pos] with z y
      simp only [turn, zpow_zero, mul_one, Function.comp, ofComplex_apply_of_im_pos y, ofComplex_apply_of_im_pos (act_pos p y)]
      exact congrArg f (UpperHalfPlane.ext (coe_smul_of_det_pos (g := γ) p ⟨z, y⟩).symm)
    rw [laplace, (InnerProductSpace.laplacian_congr_nhds q).eq_of_nhds, (e.comp_gl (γ := γ) p).laplacian I_pos, q.eq_of_nhds]; simp
  · have r := root_ne p
    rw [mul_right_comm (a p), ← h.hecke p P.1 n z]
    generalize f (ofComplex (p * z)) = A, ∑ b ∈ .range p, f (ofComplex ((z + b) / p)) = B
    simp only [eq_root_mul p, zero_sub, zpow_neg_one]; field_simp

theorem analyticAt_turn (h : ∀ {z : ℂ}, 0 < z.im → AnalyticAt ℂ F z) (p : 0 < g.det) (y : 0 < z.im) : AnalyticAt ℂ (turn k F g) z :=
  ((h (act_pos p y)).comp (analyticAt_act p y)).mul (analyticAt_factor p y)

theorem cusp_bounded {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (f : CuspForm Γ k) : ∃ C, ∀ z, ‖f z‖ * √z.im ^ k ≤ C :=
  (CuspFormClass.exists_bound f).imp fun C b z => by
    have p := z.im_pos
    rw [← le_div_iff₀ (by positivity), ← Real.rpow_intCast, ← Real.rpow_div_two_eq_sqrt _ p.le]; exact b z

theorem cusp_integral (f : CuspForm (Gamma1 N) k) (γ : SL(2, ℤ)) (z : ℍ) : ∫ x in (0 : ℝ)..N, (⇑f ∣[k] γ) (x +ᵥ z) = 0 := by
  have n : (0 : ℝ) < N := by simp [NeZero.pos]
  have o := CuspFormClass.zero_at_infty_slash f γ
  have d := f.holo'.slash k γ
  change MDifferentiable _ _ (⇑f ∣[k] γ) at d
  have q (z : ℍ) : (⇑f ∣[k] γ) ((N : ℝ) +ᵥ z) = (⇑f ∣[k] γ) z := by
    obtain ⟨δ, m, q⟩ := exists_period N γ
    conv_rhs => rw [← show ⇑f ∣[k] δ = f from f.slash_action_eq' _ ⟨δ, m, rfl⟩, ← SlashAction.slash_mul, ← q, SlashAction.slash_mul,
      ModularForm.SL_slash_apply, modular_T_zpow_smul, ModularGroup.denom_apply, ModularGroup.coe_T_zpow]
    simp
  generalize ⇑f ∣[k] γ = h at o d q
  have p : Function.Periodic (h ∘ ofComplex) (N : ℝ) := fun w => by
    by_cases y : 0 < w.im
    · simpa [ofComplex_apply_of_im_pos y, add_comm] using (congrArg h (ofComplex_apply _)).trans (q ⟨w, y⟩)
    · exact congrArg h (ofComplex_apply_eq_of_im_nonpos (by simpa using y) (by simpa using y))
  have e := qExpansion_coeff_eq_intervalIntegral n p d o.isBoundedAtImInfty 0 z.im_pos
  rw [qExpansion_coeff_zero n (analyticAt_cuspFunction_zero n p d o.isBoundedAtImInfty) p, o.valueAtInfty_eq_zero] at e
  have r : Function.Periodic (fun x : ℝ => h (x +ᵥ z)) N := fun x => by simp only [add_comm x, add_vadd, q]
  have := r.intervalIntegral_add_eq 0 (-z.re)
  rw [zero_add, neg_add_eq_sub, ← zero_sub, ← intervalIntegral.integral_comp_sub_right] at this
  refine this.trans (.trans (intervalIntegral.integral_congr fun t _ => ?_) ((mul_eq_zero.1 e.symm).resolve_left (by simp [NeZero.ne N])))
  rw [pow_zero, div_one, one_mul]; exact congrArg h (UpperHalfPlane.ext (by simp [Complex.ext_iff]))

theorem holomorphic_onGroup {f : CuspForm (Gamma1 N) k} (h : IsHolomorphicEigenform χ f a) :
    OnGroup χ (turn k (f ∘ ofComplex) · I) ((k - 1) / 2) fun p => a p / (√p : ℝ) ^ (k - 1) := by
  have d {z : ℂ} (y : 0 < z.im) : AnalyticAt ℂ (f ∘ ofComplex) z :=
    (UpperHalfPlane.mdifferentiable_iff.1 f.holo').analyticAt (isOpen_upperHalfPlaneSet.mem_nhds y)
  refine onGroup (fun y => (d y).contDiffAt.restrict_scalars ℝ) (fun g p => ?_) h.modular (fun e => h.ne_zero (DFunLike.ext' e)) (cusp_bounded f)
    (cusp_integral f) fun p P n z => by rw [h.hecke p P.1 n, div_mul_cancel₀ _ (zpow_ne_zero _ (root_ne p))]
  have e := analyticAt_turn (k := k) d p I_pos
  rw [laplace, e.harmonicAt.2.eq_of_nhds, e.differentiableAt.hasDerivAt.complexToReal_fderiv.fderiv]
  simp; ring

end FiniteCoverTheory.Rational
