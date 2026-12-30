import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Steps

open NumberField Filter RamanujanSelberg Matrix Complex Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SymmetricFunctions GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.LocalZetaIntegral

variable {K : Type} [Field K] [NumberField K]

theorem ray [IsTotallyReal K] [AdeleTopologyProperties K] {φ₀ : G K (1 + 1) → ℂ} {h h₀} {v : Pl K} {c : ℂ} {φ} (cl : InCuspidalClass ⟨1 + 1, h, φ₀, h₀⟩ φ) (fx : IsFixedByDiagonalUnits v φ)
    (hU : IsUOperatorEigenfunction v 1 φ (√(q v) * c)) (c0 : c ≠ 0) : Ray v ⟨1 + 1, h, φ₀, h₀⟩ c := by
  have B := adelic_analysis_basis_statement K
  have C := adelicAnalysis_aux_three_holds K (1 + 1)
  have A := s_Rw_St_co1 K (1 + 1) 1
  obtain ⟨-, hu, ϖ, hϖ, hU⟩ := hU
  obtain ⟨r0, r1, -⟩ := s_IwahoriForms_St_res K v
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hq : 0 < q v := two_pos.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
  obtain ⟨y₀, x, hy₀, ne⟩ : ∃ y x, gv v y = 1 ∧ co 1 0 φ (y * up (Nat.le_succ 1) (finitePlaceEmbedding v x)) ≠ 0 := by
    by_contra! z
    exact cl.1.ne (s_LocalLevelBound_St_inj K v 1 1 h φ₀ h₀ φ one_ne_zero cl φ (Submodule.subset_span ⟨1, ⟨map_one _, fun _ _ => map_one _⟩, by simp⟩) z)
  obtain ⟨t, ht⟩ : ∃ t, up (Nat.le_succ 1) x = blockScalarDiagonal 1 t := ⟨GeneralLinearGroup.det x, Units.ext (Matrix.ext fun a b => by
    rw [((reductionTheory_matrix_holds _ _).up 1 _ x).2.2.2.2]
    fin_cases a <;> fin_cases b <;> simp [blockScalarDiagonal])⟩
  rw [Proofs₂.LocalHeckeEigenvalue₂.adelicBlockEmbed_localEmbed adelicAnalysis_aux_three_holds, ht] at ne
  obtain ⟨φ, rfl⟩ := exists_boundedContinuous_of_class cl
  have law : ∀ y s (b : Blk (1 + 1) 1 → v.adicCompletion K) z, gv v y = 1 → co 1 0 ⇑φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 s * (uni b * z))) =
      psi (ev v (sup 0 (uni fun p => s.val * b p))) * co 1 0 ⇑φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 s * z)) := fun y s b z hy => by
    obtain ⟨u1, u2⟩ := unipotent_localEmbedding₂ B v (Proofs₂.TemperedEverywhere_t1u.uni_uni fun p => s.val * b p)
    rw [← mul_assoc, Proofs₂.BoundedCoefficients_end.blockScalar_mul_blockUnipotent, mul_assoc, map_mul, ← mul_assoc, comm_v C hy, mul_assoc,
      (s_Rw_St_co2 K _ 1 φ (cl_inv cl) 0).2.1 _ _ (((reductionTheory_matrix_holds _ _).z0 _).2.2.1.1 u1), u2, map_one, one_mul]
  have one : ∀ b : Blk (1 + 1) 1 → v.adicCompletion K, (∀ p, ‖b p‖ ≤ 1) → psi (ev v (sup 0 (uni fun p => t.val * b p))) = 1 := fun b hb => by
    have := law y₀ t b 1 hy₀
    rw [mul_one, mul_one, map_mul, ← mul_assoc, ← A.rt, funext (hu fun p => ⟨b p, (B.nrm v _).1.1 (hb p)⟩)] at this
    exact (mul_eq_right₀ ne).1 this.symm
  have w1 : ‖ϖ.val‖ ≤ 1 := (B.nrm v _).1.2 (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, hϖ, ← WithZero.exp_zero]; simp)
  have cd : (Fintype.card (Blk (1 + 1) 1 → 𝓞 K ⧸ v.asIdeal) : ℂ) = q v := by
    rw [Fintype.card_fun, Proofs₂.BoundedCoefficients_end.card_blk (Nat.le_succ 1), q, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    simp
  refine s_RecurrencesAndSeparation_St_ext K v 1 _ (fun g => φ (g * finitePlaceEmbedding v (blockScalarDiagonal 1 t))) c ϖ 1 c0 hϖ (s_ClassAdmissibility_St_clX K _ _ _ cl) (fun s hs g => ?_) (fun y hy j => ?_) ⟨y₀, hy₀, ?_⟩
  · beta_reduce
    rw [mul_assoc, ← map_mul, ← blockScalar_mul, mul_comm s, blockScalar_mul, map_mul (finitePlaceEmbedding v), ← mul_assoc, fx s hs]
  · obtain ⟨L, -, hL⟩ := A.clm 0
    have e : ∑ b : Blk (1 + 1) 1 → 𝓞 K ⧸ v.asIdeal, RightTranslationOperator₂ (finitePlaceEmbedding v (uni (fun p => algebraMap (𝓞 K) _ (b p).out) * blockScalarDiagonal 1 ϖ)) φ = (√(q v) * c : ℂ) • φ := by
      ext g
      rw [BoundedContinuousFunction.sum_apply, ← finsum_eq_sum_of_fintype]
      exact hU g
    have e := congrArg (fun F => L F (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (t * ϖ ^ j)))) e
    simp only [map_sum, map_smul, BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply, hL, smul_eq_mul] at e
    rw [Finset.sum_congr rfl (g := fun _ => co 1 0 ⇑φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (t * ϖ ^ j) * blockScalarDiagonal 1 ϖ))) fun b _ => by
      refine (A.rt 0 φ _ _).trans ?_
      have := one (fun p => ϖ.val ^ j * algebraMap (𝓞 K) _ (b p).out) fun p => by
        rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) w1)).trans (r1 _)
      rw [mul_assoc, ← map_mul, law _ _ _ _ hy]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc, this, one_mul], Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cd, ← blockScalar_mul] at e
    have s : (√(q v) : ℂ) * √(q v) = q v := by exact_mod_cast Real.mul_self_sqrt hq.le
    have s0 : (√(q v) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
    have k : ∀ i, sq v 1 ϖ (fun g => φ (g * finitePlaceEmbedding v (blockScalarDiagonal 1 t))) y i = co 1 0 ⇑φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (t * ϖ ^ i))) * √(q v) ^ i := fun i => by
      rw [RecurrencesAndSeparation.sq, A.rt, mul_assoc y, ← map_mul, ← blockScalar_mul, mul_comm t]; simp
    rw [one_mul, auxiliaryTransform, sub_eq_add_neg, ← C_neg, sum_add_index _ _ _ (by simp) (by simp [add_mul]), sum_X_index (by simp), sum_C_index (by simp), k, k, pow_succ ϖ, ← mul_assoc t]
    refine mul_left_cancel₀ s0 ?_
    rw [← s] at e
    simp only [add_zero]
    linear_combination (√(q v) : ℂ) ^ j * e
  · rw [auxiliaryTransform, ← C_1, sum_C_index (by simp), RecurrencesAndSeparation.sq, A.rt]
    simpa [show (blockScalarDiagonal 1 1 : GL (Fin (1 + 1)) (v.adicCompletion K)) = 1 from Units.ext (by simp [blockScalarDiagonal])] using ne

theorem eigenU (api : LocalRootRules K) [IsTotallyReal K] : EigenvaluesOfU K := fun f S a v c hn hf fx hU => or_iff_not_imp_left.2 fun c0 => by
  have := s_Ra_adelesLocallyCompact K
  have ev := S.eventually_cofinite_notMem.mono hf
  have e : Eigen f := ev.mono fun _ h => ⟨_, h⟩
  obtain ⟨φ, cl, rel, -, u⟩ := s_RecurrencesAndSeparation_St_lvl K v f e hU.1
  have fx' : IsFixedByDiagonalUnits v φ := fun t ht g => by
    have a : ∀ F : G K f.n → ℂ, act (Finsupp.single (finitePlaceEmbedding v (blockScalarDiagonal 1 t)) 1 - Finsupp.single 1 1) F = fun g => F (g * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) - F g := fun F => funext fun g => by
      rw [act, Finsupp.sum_sub_index (by simp [sub_mul])]; simp
    refine sub_eq_zero.1 (congrFun ((a φ).symm.trans (rel _ (fun y hy => ?_) ((a _).trans (funext fun g => sub_eq_zero.2 (fx t ht g))))) g)
    rcases Finset.mem_union.1 (Finsupp.support_sub hy) with h | h <;> rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
    exacts [on_jFin (adelicAnalysis_aux_three_holds K _) v _, ⟨map_one _, fun _ _ => map_one _⟩]
  have r : Ray v f c := by
    obtain ⟨n, h, φ₀, h₀⟩ := f
    obtain rfl : n = 1 + 1 := hn
    exact ray cl fx' (u _ _ hU) c0
  obtain ⟨o, β, ho, po, -⟩ := LocalInverseRoots.form (v := v) e
  rw [api.eq a v β ⟨⟨1, fun _ => f, 0⟩, fun _ => o, ⟨fun _ => rfl, ev.mono fun w h => ⟨fun _ => a w, fun _ => h, by simp⟩⟩, fun _ => ho, by simpa using po⟩]
  have hq : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
  have h1 := s_WhittakerRays_St_half K v f c r
  have h2 := ((s_WhittakerRays_St_o1 K v f o e ho c c0).1).2 r
  rw [ht, div_lt_iff₀ (Real.log_pos hq)] at h1
  have := po c
  rw [ite_eq_left ⟨c0, (Real.log_lt_log_iff (by positivity) (by linarith)).1 (by rw [Real.log_pow]; push_cast; linarith)⟩] at this
  exact Multiset.count_pos.1 (by omega)

end GeneralLinearForms.MainTheorems₃.MaassForms₂
