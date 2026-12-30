import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.TranslatePairingIteration

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_endF
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.FiniteTemperedness_rec GeneralLinearForms.Proofs₂.FiniteTemperedness_ptF

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m n : ℕ}

theorem geo {x r a K : ℝ} (ha : 0 < a) (hr : 0 < r) (h : ∀ j : ℕ, x ^ j * a ≤ K * r ^ j) : x ≤ r := by
  by_contra h1
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (K / a) ((one_lt_div hr).2 (not_le.1 h1))
  rw [div_pow, div_lt_div_iff₀ ha (pow_pos hr j)] at hj
  exact absurd (h j) (not_le.2 hj)

theorem sum_ex {i : ℕ} (h : i ≤ n) : ∑ a : Fin n, (if (Fin.rev a).val < i then ((n : ℝ) - 1) / 2 - a.val else 0) = -((i * (n - i) : ℕ) : ℝ) / 2 := by
  rw [← Equiv.sum_comp Fin.revPerm]
  have : ∀ a : Fin n, (if (Fin.rev (Fin.revPerm a)).val < i then ((n : ℝ) - 1) / 2 - (Fin.revPerm a).val else 0) = (fun a : ℕ => if a < i then a - ((n : ℝ) - 1) / 2 else 0) a.val := fun a => by
    rw [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, Nat.cast_sub a.2]; push_cast; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun a _ => this a, Fin.sum_univ_eq_sum_range (fun a : ℕ => if a < i then (a : ℝ) - ((n : ℝ) - 1) / 2 else 0) n, ← Finset.sum_filter, show (Finset.range n).filter (· < i) = Finset.range i by ext; simp; omega]
  have : ∀ i : ℕ, ∑ a ∈ Finset.range i, ((a : ℝ) - ((n : ℝ) - 1) / 2) = -(i * (n - i)) / 2 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [this, Nat.cast_mul, Nat.cast_sub h]

theorem dh_ite_comp_revPerm_eq_norm_rpow {K : Type} [NormedField K] {i : ℕ} (h : i ≤ n) (z : Kˣ) : dh ((fun a : Fin n => if a.val < i then z else 1) ∘ Fin.revPerm) = ‖z.val‖ ^ (-((i * (n - i) : ℕ) : ℝ) / 2) := by
  rw [← sum_ex h, Real.rpow_sum_of_pos (norm_pos_iff.2 z.ne_zero)]
  exact Finset.prod_congr rfl fun a _ => by simp only [Function.comp_apply, Fin.revPerm_apply]; split_ifs <;> simp

theorem sz_dia_le_mul_norm {K : Type} [NormedField K] (i : ℕ) (z : Kˣ) (hz : 1 ≤ ‖z.val‖) : AdaptedFunctions.sz (blockScalarDiagonal i z : GL (Fin n) K) ≤ (1 + n * (n * 2)) * ‖z.val‖ := by
  have h : ∀ a b : Fin n, ‖(blockScalarDiagonal i z : GL (Fin n) K).val a b‖ + ‖(blockScalarDiagonal i z : GL (Fin n) K).inv a b‖ ≤ 2 * ‖z.val‖ := fun a b => by
    have : ‖z.val‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
    simp only [blockScalarDiagonal, diagonal_apply]
    split_ifs <;> simp <;> linarith
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => h a b
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  unfold AdaptedFunctions.sz
  nlinarith

theorem sz_pos {K : Type} [NormedField K] (g : GL (Fin n) K) : 0 < AdaptedFunctions.sz g := by unfold AdaptedFunctions.sz; positivity

variable [AdeleTopologyProperties k]
theorem cl_tr (C : AdelicGLComponentProperties k (m + 1)) (hcl : ClassClosedUnderSpan) {φ₀ hφ ψ} (h : InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ⟩ ψ) (κ) : InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ⟩ (LocalRightTranslation₂ v (m + 1) κ ψ) :=
  hcl k _ ψ _ {v} h (by rw [← sp_eq C]; exact Submodule.subset_span ⟨κ, rfl⟩) fun h0 => h.1.ne (funext fun g => by
    have := congrFun h0 (g * (finitePlaceEmbedding v κ)⁻¹)
    rwa [localRightTranslation_apply, inv_mul_cancel_right] at this)

theorem translatePairing_xi_bound (C : AdelicGLComponentProperties k (m + 1)) (slz : SliceMeasureIntegration) (hcl : ClassClosedUnderSpan) (coef : FiniteTemperedness.St_coef) {φ₀ hφ₀ ψ φ Ξ} (hP : PtF v φ₀ hφ₀) (h : InCuspidalClass ⟨m + 1, m.succ_pos, φ₀, hφ₀⟩ ψ) (hΞ : HarishChandraFunctionProperties 1 Ξ) (hφ : IsCuspForm φ)
    (inv : ∀ x y z, TranslatePairing v ψ φ (z * x) (z * y) = TranslatePairing v ψ φ x y) (o : {x | ∀ g, φ (g * finitePlaceEmbedding v x) = φ g} ∈ 𝓝 1) (κ) : AdaptedFunctions.XiB Ξ fun x => TranslatePairing v ψ φ (x * κ) 1 :=
  coef k v m φ₀ hφ₀ _ Ξ _ hP (cl_tr C hcl h κ) hΞ (sum_pairing_eq_zero_of_act_eq_zero C slz m.succ_pos h.1 hφ κ 1) (mem_of_superset o fun x hx y => by
    have : TranslatePairing v ψ φ (x * y * κ) (x * 1) = TranslatePairing v ψ φ (x * y * κ) 1 := by unfold TranslatePairing; simp only [mul_one, map_one, hx _]
    rw [← this, mul_assoc, inv])

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → AdelicAnalysis.AllIdeleLogNormProperties → GodementJacquet.AdicCompletionProperMeasure → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.St_sa2 → IwahoriForms.St_res → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassicalMaassForms.TwistFixedByPositiveScalars → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.FinitePlaceFactorExists → HarishChandraFunction.ExistsNonarchimedeanHarishChandraXi → HarishChandraFunction.CuspFormCoefficientBoundedByXi → FiniteTemperedness.St_coef → FiniteTemperedness.St_endF := by
  intro hb hc hm hln hF slz sa2 hr hlev hcl hZ pc pcF hxi l2c coef k _ _ _ v m φ₀ hφ₀ ψ hP hψ
  have C := hc k (m + 1)
  obtain ⟨Ξ, hΞ⟩ := hxi k v m
  obtain ⟨cf, -, M, hM, hl⟩ := id hψ
  have hl' := (hlev k v _ M ψ).1 fun x g hx => hl x g ⟨hx.1, fun _ h => absurd trivial h, hx.2.2⟩
  have M0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  refine ⟨?_, fun φ u i c hφ zφ zψ h0 hi hU => ?_⟩
  · obtain ⟨u, hu⟩ := hZ k ⟨_, m.succ_pos, ψ, cf⟩
    have := translatePairing_xi_bound C slz hcl coef hP hψ hΞ cf (translatePairing_left_invariant slz sa2 hln m.succ_pos cf cf hu hu) (mem_of_superset ((isOpen_congruenceSubgroup₄ (hb k) C v M0).mem_nhds (one_mem _)) fun x hx => hl' x hx) 1
    obtain ⟨P, -, p1, -⟩ := pcF k v
    refine l2c k _ m 1 _ Ξ ψ ((p1 _).1 ▸ (pc k _ P _).cont.1) hΞ cf ?_
    simpa only [TranslatePairing, ip, mul_one, map_one] using this
  have inv := translatePairing_left_invariant (v := v) slz sa2 hln m.succ_pos cf hφ zψ zφ
  obtain ⟨ϖ, hϖ, hj⟩ := iter hb C hm slz hr m.succ_pos cf hφ inv hi hU
  have a0 : 0 < ‖TranslatePairing v ψ φ 1 1‖ := norm_pos_iff.2 fun e => h0 (by
    have := congrArg conj e
    rw [TranslatePairing, ← integral_conj, map_zero] at this
    rw [← this, ip]
    exact integral_congr_ae (ae_of_all _ fun g => by simp only [tw_pair, map_one, mul_one, map_mul, conj_conj, mul_comm]))
  have hq := TorusLaurentExpansion.q_gt v
  have q0 : 0 < q v := one_pos.trans hq
  set N := i * (m + 1 - i)
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖c‖ ≤ q v ^ (N + (-(N : ℝ) / 2 * (1 - ε) + ε)) := fun ε e0 e1 => by
    obtain ⟨D, hD⟩ := orbit (hb k) C hF M0 (fun κ D => ∀ x, ‖TranslatePairing v ψ φ (x * κ) 1‖ ≤ D * (Ξ x * AdaptedFunctions.sz x ^ ε))
      (fun κ D D' h h' x => (h' x).trans (mul_le_mul_of_nonneg_right h (mul_nonneg (hΞ.pos x) (Real.rpow_nonneg (sz_pos x).le _))))
      (fun κ D κ' hκ h x => by
        have : TranslatePairing v ψ φ (x * (κ * κ')) 1 = TranslatePairing v ψ φ (x * κ) 1 := by unfold TranslatePairing; simp only [← mul_assoc x, map_mul (finitePlaceEmbedding v) (x * κ), ← mul_assoc _ (finitePlaceEmbedding v (x * κ)), hl' κ' hκ]
        rw [this]; exact h x)
      fun κ => translatePairing_xi_bound C slz hcl coef hP hψ hΞ hφ inv (hU.1.mem_nhds (by simp)) κ ε e0
    obtain ⟨E, hE⟩ := hΞ.tor (1 - ε) (by linarith) (by linarith)
    refine geo (K := |D| * (|E| * (1 + (m + 1 : ℕ) * ((m + 1 : ℕ) * 2)) ^ ε)) a0 (Real.rpow_pos_of_pos q0 _) fun j => ?_
    obtain ⟨κ, hκ, h1⟩ := hj j
    have nz : ‖(ϖ ^ j)⁻¹.val‖ = q v ^ j := by rw [Units.val_inv_eq_inv_val, norm_inv, Units.val_pow_eq_pow_val, norm_pow, TorusLaurentExpansion.nrm_unif hb v hϖ, inv_pow, inv_inv]
    have e : blockScalarDiagonal i (ϖ ^ j)⁻¹ * blockScalarDiagonal i (ϖ ^ j) = (1 : GL (Fin (m + 1)) (v.adicCompletion k)) := by
      rw [← TorusLaurentExpansion.partialScalar_mul₅ hm, inv_mul_cancel, ← pow_zero ϖ, ← partialScalar_pow₂ hm, pow_zero]
    rw [← inv κ _ (blockScalarDiagonal i (ϖ ^ j)⁻¹), e] at h1
    have h2 := hE (fun a => if a.val < i then (ϖ ^ j)⁻¹ else 1) Fin.revPerm
    rw [dh_ite_comp_revPerm_eq_norm_rpow hi, ← (hm _ _).dg.2.2.1, nz, Nat.cast_one, one_mul] at h2
    have h3 := sz_dia_le_mul_norm (n := m + 1) i (ϖ ^ j)⁻¹ (nz ▸ one_le_pow₀ hq.le)
    rw [nz] at h3
    have h4 := Real.rpow_le_rpow (sz_pos _).le h3 e0.le
    have h5 := mul_le_mul (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self E) (by positivity))) h4 (Real.rpow_nonneg (sz_pos _).le _) (by positivity)
    have h6 := (hD κ hκ _).trans (mul_le_mul (le_abs_self D) h5 (mul_nonneg (hΞ.pos _) (Real.rpow_nonneg (sz_pos _).le _)) (abs_nonneg _))
    refine (h1.trans (mul_le_mul_of_nonneg_left h6 (by positivity))).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_add q0, Real.rpow_add q0, mul_pow, mul_pow, Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_pow_comm q0.le, ← Real.rpow_pow_comm q0.le]
    ring
  have lim : Tendsto (fun ε : ℝ => q v ^ (N + (-(N : ℝ) / 2 * (1 - ε) + ε))) (𝓝[>] 0) (𝓝 (q v ^ (N + (-(N : ℝ) / 2 * (1 - 0) + 0)))) :=
    ((Real.continuous_const_rpow q0.ne').comp (by fun_prop)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto lim (by filter_upwards [Ioc_mem_nhdsGT one_pos] with ε h using key ε h.1 h.2)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]
  congr 1; ring

end GeneralLinearForms.Proofs₂.FiniteTemperedness_endF
