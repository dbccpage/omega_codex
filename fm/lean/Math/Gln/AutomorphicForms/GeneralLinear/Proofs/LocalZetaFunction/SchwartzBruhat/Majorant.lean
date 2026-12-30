import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetLemmas
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchwartzBruhatMajorant
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.GodementJacquet

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem small {k : Type} [Field k] [NumberField k] (B : AdelicAnalysis.AdeleComponentProperties k) (v : Pl k) (ε : ℝ) (hε : 0 < ε) : ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ < ε ∧ ‖t‖ < 1 := by
  obtain ⟨ϖ, hϖ⟩ := exUnif v
  have hlt : ‖ϖ.val‖ < 1 := by
    by_contra h
    push_neg at h
    have := (((B.nrm v (1 : v.adicCompletion k)).2.2 ϖ.val).1).1 (by rwa [norm_one])
    rw [map_one, hϖ] at this
    exact absurd this (not_le.2 (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)))
  have hp : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨ϖ.val ^ (N + 1), pow_ne_zero _ ϖ.ne_zero, ?_, ?_⟩
  · rw [norm_pow]; exact lt_of_le_of_lt (pow_le_pow_of_le_one hp.le hlt.le (Nat.le_succ N)) hN
  · rw [norm_pow]; exact pow_lt_one₀ hp.le hlt (Nat.succ_ne_zero N)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → SchwartzBruhatProductMajorant := by
  intro hbas _ _ _ _ _ _ _ _ _ k _ _ n P Ψ b hΨ hb N
  have B := hbas k
  have h1 : ∀ u : Pl k, ∃ R Q : ℝ, 0 < R ∧ 0 ≤ Q ∧ (u ∈ P → (∀ y, Ψ u y ≠ 0 → ‖y‖ ≤ R) ∧ ∀ y, ‖Ψ u y‖ ≤ Q) := fun u => by
    by_cases hu : u ∈ P
    · obtain ⟨R, hR⟩ := (hΨ u hu).2.isCompact.isBounded.subset_closedBall (0 : Mx n (u.adicCompletion k))
      obtain ⟨Q, hQ⟩ := (hΨ u hu).2.exists_bound_of_continuous (hΨ u hu).1.continuous
      refine ⟨max R 1, Q, lt_of_lt_of_le one_pos (le_max_right _ _), le_trans (norm_nonneg _) (hQ 0), fun _ => ⟨fun y hy => ?_, hQ⟩⟩
      have := hR (subset_tsupport _ hy)
      rw [mem_closedBall_zero_iff] at this
      exact le_trans this (le_max_left _ _)
    · exact ⟨1, 0, one_pos, le_rfl, fun h => absurd h hu⟩
  choose R Q hR0 hQ0 hRQ using h1
  have h2 : ∀ u : Pl k, ∃ c : u.adicCompletion k, c ≠ 0 ∧ ‖c‖ * R u ≤ 1 := fun u => by
    obtain ⟨c, c0, c1, -⟩ := small B u (1 / R u) (div_pos one_pos (hR0 u))
    exact ⟨c, c0, ((lt_div_iff₀ (hR0 u)).1 c1).le⟩
  choose c c0 c1 using h2
  have ev1 : ∀ f : ∀ u : Pl k, u.adicCompletion k, ∀ᶠ u in cofinite, ‖(if u ∈ P then f u else 1 : u.adicCompletion k)‖ ≤ 1 := fun f => by
    refine Filter.eventually_cofinite.2 (P.finite_toSet.subset fun u hu => ?_)
    by_contra hne
    apply hu
    have hne' : u ∉ P := fun h => hne (Finset.mem_coe.2 h)
    rw [if_neg hne', norm_one]
  obtain ⟨x₁, -, hx2⟩ := B.ex 1 _ (ev1 c)
  obtain ⟨y₁, -, hy2⟩ := B.ex 1 _ (ev1 fun u => (c u)⁻¹)
  obtain ⟨x₁, hx1, hx2⟩ := B.ex 1 _ (ev1 c)
  obtain ⟨y₁, hy1, hy2⟩ := B.ex 1 _ (ev1 fun u => (c u)⁻¹)
  have hxy : x₁ * y₁ = 1 := by
    refine B.ext _ _ (by rw [map_mul, hx1, hy1, map_one, mul_one]) fun u => ?_
    rw [map_mul, hx2, hy2, map_one]
    by_cases h : u ∈ P
    · rw [if_pos h, if_pos h, mul_inv_cancel₀ (c0 u)]
    · rw [if_neg h, if_neg h, mul_one]
  obtain ⟨Cb, hCb⟩ := hb (n * n * N)
  have hCb0 : 0 ≤ Cb := le_trans (by positivity) (hCb 0)
  have hQP : 0 ≤ ∏ u ∈ P, Q u := Finset.prod_nonneg fun u _ => hQ0 u
  refine ⟨Cb * ∏ u ∈ P, Q u, ⟨x₁, y₁, hxy, by rw [mul_comm]; exact hxy⟩, fun x => ?_⟩
  have gz0 : ∀ i, 0 ≤ gz N (⟨x₁, y₁, hxy, by rw [mul_comm]; exact hxy⟩ : (Ad k)ˣ) (x i) := fun i => by
    unfold gz; split_ifs
    · positivity
    · exact le_rfl
  by_cases hx : AdelicProductTestFunction P Ψ b x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg (mul_nonneg hCb0 hQP) (Finset.prod_nonneg fun i _ => gz0 i)
  have hcond : ∀ u ∉ P, ∀ i, ‖pv u (x i)‖ ≤ 1 := by
    by_contra h; exact hx (by unfold AdelicProductTestFunction; rw [if_neg h])
  have hval : AdelicProductTestFunction P Ψ b x = b (pinf ∘ x) * ∏ u ∈ P, Ψ u (mv u x) := by unfold AdelicProductTestFunction; rw [if_pos hcond]
  have hne : ∀ u ∈ P, Ψ u (mv u x) ≠ 0 := fun u hu h0 => hx (by rw [hval, Finset.prod_eq_zero hu h0, mul_zero])
  have hItg : ∀ i, IsIntegralAdele₂ (x₁ * x i) := fun i w => by
    rw [map_mul, hx2, norm_mul]
    by_cases hw : w ∈ P
    · rw [if_pos hw]
      have e1 : pv w (x i) = mv w x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := by
        show pv w (x i) = pv w (x (finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2)))
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      have h3 : ‖pv w (x i)‖ ≤ R w := by
        rw [e1]
        exact le_trans (le_trans (norm_le_pi_norm (mv w x _) _) (norm_le_pi_norm (mv w x) _)) ((hRQ w hw).1 _ (hne w hw))
      exact le_trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)) (c1 w)
    · rw [if_neg hw, norm_one, one_mul]; exact hcond w hw i
  have hgz : ∀ i, gz N (⟨x₁, y₁, hxy, by rw [mul_comm]; exact hxy⟩ : (Ad k)ˣ) (x i) = ((1 + ‖pinf (x i)‖) ^ N)⁻¹ := fun i => by
    unfold gz; rw [if_pos (hItg i)]
  simp only [hgz]
  rw [hval, norm_mul, norm_prod, Finset.prod_inv_distrib]
  have hprod : ∏ i : Fin (n * n), (1 + ‖pinf (x i)‖) ^ N ≤ (1 + ‖pinf ∘ x‖) ^ (n * n * N) := by
    calc ∏ i : Fin (n * n), (1 + ‖pinf (x i)‖) ^ N ≤ ∏ _i : Fin (n * n), (1 + ‖pinf ∘ x‖) ^ N :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => pow_le_pow_left₀ (by positivity) (by
            have := norm_le_pi_norm (pinf ∘ x) i
            simpa using this) N
      _ = (1 + ‖pinf ∘ x‖) ^ (n * n * N) := by simp [← pow_mul, mul_comm]
  have hpos : 0 < ∏ i : Fin (n * n), (1 + ‖pinf (x i)‖) ^ N := Finset.prod_pos fun i _ => by positivity
  have hb1 : ‖b (pinf ∘ x)‖ ≤ Cb * (∏ i : Fin (n * n), (1 + ‖pinf (x i)‖) ^ N)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    exact le_trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) (hCb _)
  have hb2 : ∏ u ∈ P, ‖Ψ u (mv u x)‖ ≤ ∏ u ∈ P, Q u := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun u hu => (hRQ u hu).2 _
  calc ‖b (pinf ∘ x)‖ * ∏ u ∈ P, ‖Ψ u (mv u x)‖ ≤ (Cb * (∏ i : Fin (n * n), (1 + ‖pinf (x i)‖) ^ N)⁻¹) * ∏ u ∈ P, Q u :=
        mul_le_mul hb1 hb2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.SchwartzBruhatMajorant
