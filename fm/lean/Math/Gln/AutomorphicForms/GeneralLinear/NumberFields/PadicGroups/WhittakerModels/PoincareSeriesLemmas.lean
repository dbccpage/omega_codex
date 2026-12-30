import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.ConductorData

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.SingleTermPoincareSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.CentralAverage
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)

theorem series {Γ H : Type} [Group Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (r : Γ →* H) {B : H → ℂ} (c : Continuous B) {S V : Set H} (hV : V ∈ 𝓝 1)
    (one : ∀ γ, ∀ h ∈ S, r γ * h ∈ S → γ = 1) (sp : ∀ h, ∀ y ∈ V, B (h * y) ≠ 0 → h ∈ S) {F : H → ℂ} (hF : F = fun h => ∑' γ, B (r γ * h)) :
    Continuous F ∧ (∀ γ h, F (r γ * h) = F h) ∧ ∀ h, ∃ γ, (h ∈ S → γ = 1) ∧ ∀ y ∈ V, F (h * y) = B (r γ * h * y) := by
  have key (h : H) : ∃ γ, (h ∈ S → γ = 1) ∧ ∀ y ∈ V, F (h * y) = B (r γ * h * y) := by
    by_cases e : ∃ γ, r γ * h ∈ S
    · obtain ⟨γ, hγ⟩ := e
      refine ⟨γ, fun a => one γ h a hγ, fun y hy => ?_⟩
      simp only [hF, ← mul_assoc]
      refine tsum_eq_single γ fun γ' ne => by_contra fun h0 => ne (mul_inv_eq_one.1 (one _ _ hγ ?_))
      simpa [mul_assoc] using sp _ y hy h0
    · refine ⟨1, fun _ => rfl, fun y hy => ?_⟩
      simp only [hF, ← mul_assoc]
      exact tsum_eq_single 1 fun γ' _ => by_contra fun h0 => e ⟨γ', sp _ y hy h0⟩
  refine ⟨continuous_iff_continuousAt.2 fun g => ?_, fun γ h => ?_, key⟩
  · obtain ⟨γ, -, hγ⟩ := key g
    have t : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 1) := by simpa using (continuous_const_mul g⁻¹).tendsto g
    refine (c.comp (continuous_const_mul (r γ))).continuousAt.congr ?_
    filter_upwards [t hV] with x hx
    simpa [mul_assoc] using (hγ _ hx).symm
  · simp only [hF, ← mul_assoc, ← map_mul]
    exact (Equiv.mulRight γ).tsum_eq fun γ' => B (r γ' * h)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem discrete {C : Set (G K n)} (hC : IsCompact C) (u : Pl K) : ∃ t : kv u, t ≠ 0 ∧ ∀ γ, rat γ ∈ C → gv u (rat γ) ∈ PrincipalCongruenceSubgroup₉ u n t → γ = 1 := by
  have hD : IsCompact (⋃ a, ⋃ b, (fun g : G K n => (g.val - 1) a b) '' C) :=
    isCompact_iUnion fun a => isCompact_iUnion fun b => hC.image ((Units.continuous_val.sub continuous_const).matrix_elem a b)
  have hF := ((((adelic_analysis_strong_approximation K).2.2.2.2.2 _ hD).image (algebraMap K (kv u))).sdiff (t := {0})).isClosed.isOpen_compl
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 hF 0 (by simp)
  obtain ⟨t, t0, ht⟩ := Pairs.exists_lt (v := u) ε0
  refine ⟨t, t0, fun γ h1 h2 => Units.ext (sub_eq_zero.1 ?_)⟩
  ext a b
  have e1 : ((rat γ : G K n).val - 1) a b = algebraMap K _ ((γ.val - 1) a b) := by
    show algebraMap K (Ad K) (γ.val a b) - _ = _
    simp only [Matrix.sub_apply, one_apply, map_sub]; split_ifs <;> simp
  have e2 : ((gv u (rat γ : G K n)).val - 1) a b = algebraMap K _ ((γ.val - 1) a b) := by
    show pv u (algebraMap K _ (γ.val a b)) - _ = _
    simp only [((adelic_analysis_basis_statement K).alg _).2.1 u, Matrix.sub_apply, one_apply, map_sub]; split_ifs <;> simp
  by_contra h0
  exact hε (mem_ball_zero_iff.2 ((h2.2 a b).trans_lt ht)) ⟨⟨_, Set.mem_iUnion₂.2 ⟨a, b, _, h1, e1⟩, e2.symm⟩, fun e => h0 ((map_eq_zero _).1 (e2.symm.trans e))⟩

theorem exists_type [AdeleTopologyProperties K] (u : Pl K) (n : ℕ) : ∃ (J : Subgroup (GLv u n)) (χ : GLv u n → ℂ), IsCompact (J : Set (GLv u n)) ∧ IsOpen {x | x ∈ J ∧ χ x = 1} ∧
    (∀ x ∈ J, ‖χ x‖ = 1 ∧ ‖x.val.det‖ = 1 ∧ ∀ y ∈ J, χ (x * y) = χ x * χ y) ∧
    ∀ D : G K n → ℂ, Continuous D → IsInvariantRationalUnipotentFromRow n D → (∀ x ∈ J, ∀ g, D (g * finitePlaceEmbedding u x) = χ x * D g) → IsCuspidalFunction₂ D := by
  by_cases hn : 2 ≤ n
  · obtain ⟨δ, ϖ, h⟩ := existsLocalLevelsAndUniformisers_holds K
    obtain ⟨J, χ, g, A⟩ := converseParameterLists_ty_holds K n u _ _ hn (h u).1 (h u).2
    exact ⟨J, χ, A.top.1, A.top.2, A.mul, fun D c i e => converseParameterLists_cu_holds K n u _ _ D (h u).1 (h u).2 c i fun w x g a => A.val w x a ▸ e x ((A.mem x).2 ⟨w, a⟩) g⟩
  · refine ⟨KO u n, 1, Pairs.isCompact_integralGL₇, ?_, fun x a => ⟨by simp, (Pairs.mem_integralGL_iff_norm_det_eq_one.1 a).2, by simp⟩, fun D _ i _ => ⟨i, fun j a b => by omega⟩⟩
    simp only [Pi.one_apply, and_true]
    exact Subgroup.isOpen_mono (H₁ := Pairs.congr u n 1) (fun _ a => a.1) (Pairs.isOpen_Kl one_ne_zero)

def nm : G K n →* G K n := MonoidHom.mk' (fun g => z K n (-lnd g / n) * g) fun g h => by
  rw [(reduction_theory_aux_two K n).lnd.2.1, neg_add, add_div, z_add (adelic_analysis_logarithm_statement K), mul_assoc, mul_assoc, ← mul_assoc (z K n _) g h, z_comm _ g, mul_assoc]
theorem normalise_of_logNormDet_eq_zero {g : G K n} (h : lnd g = 0) : nm g = g := by
  show z K n _ * g = g
  rw [h, neg_zero, zero_div, z_zero (adelic_analysis_logarithm_statement K), one_mul]
theorem normalise_rat (γ : GL (Fin n) K) : nm (rat γ) = rat γ := normalise_of_logNormDet_eq_zero ((reduction_theory_aux_two K n).lnd.2.2 γ)
theorem nm_jFin_of_norm_det_eq_one {u : Pl K} {x : GLv u n} (h : ‖x.val.det‖ = 1) : nm (finitePlaceEmbedding u x) = finitePlaceEmbedding u x := normalise_of_logNormDet_eq_zero (by rw [Growth.logDet_jFin_eq_log_norm, h, Real.log_one])
theorem normalise_central (hn : 0 < n) (x : ℝ) : nm (z K n x) = 1 := by
  have e : lnd (z K n x) = n * x := by simpa [show lnd (1 : G K n) = 0 by simpa using (reduction_theory_aux_two K n).lnd.2.2 1] using logDet_central_mul (adelic_analysis_logarithm_statement K) (reduction_theory_aux_two K n) x 1
  show z K n _ * _ = _
  rw [← z_add (adelic_analysis_logarithm_statement K), e, show -(n * x) / n + x = 0 by field_simp; ring, z_zero (adelic_analysis_logarithm_statement K)]
theorem gv_nm_eq_gv (u : Pl K) (g : G K n) : gv u (nm g) = gv u g := by
  show gv u (z K n _ * g) = _
  rw [map_mul, mul_eq_right]
  refine Units.ext (Matrix.ext fun a b => ?_)
  show pv u ((z K n _).val a b) = _
  simp only [z, Pairs.scalarUnit_eq_diagonal_const, dg, diagonal_apply, Units.val_one, one_apply]
  split_ifs
  · exact ((adelic_analysis_logarithm_statement K).zr _).2.2 u
  · simp
theorem continuous_normalise : Continuous (nm : G K n → G K n) :=
  ((z_cont s_converseTheoremPreliminaries_St_base.cont (reductionTheory_matrix_holds _ n) (adelic_analysis_logarithm_statement K)).comp ((reduction_theory_aux_two K n).lnd.1.neg.div_const _)).mul continuous_id

theorem exists_compact {C : Set (G K n)} (hC : IsCompact C) {u : Pl K} {J : Set (GLv u n)} (hJ : IsCompact J) :
    ∃ Ω, IsCompact Ω ∧ ∀ h : G K n, jE (glInfiniteComponent h) ∈ C → gv u h ∈ J → (∀ w ≠ u, gv w h ∈ KO w n) → h ∈ Ω := by
  have A := adelicAnalysis_aux_three_holds K n
  refine ⟨_, (hC.mul (hJ.image (Proofs₂.ZetaIntegralOneSide.jFin_cont (adelic_analysis_basis_statement K) u))).mul ((reduction_theory_aux_two K n).cpt 1), fun h a b c => ?_⟩
  refine ⟨_, Set.mul_mem_mul a ⟨_, b, rfl⟩, (jE (glInfiniteComponent h) * finitePlaceEmbedding u (gv u h))⁻¹ * h, ?_, mul_inv_cancel_left ..⟩
  generalize e : (jE (glInfiniteComponent h) * finitePlaceEmbedding u (gv u h))⁻¹ * h = o
  have e1 : glInfiniteComponent o = 1 := by simp [← e, (A.jE _).1, (A.jF u _).1]
  have e2 (w) : gv w o ∈ KO w n := by
    by_cases hw : w = u
    · subst hw; simp [← e, (A.jE _).2, (A.jF w _).2.1]
    · simpa [← e, (A.jE _).2, (A.jF u _).2.2 w hw] using c w hw
  have e3 (i j : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (EE K)) i j‖ ≤ 1 := by
    rw [one_apply]; split_ifs
    · exact norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp⟩
    · simp
  exact fun i j => ⟨⟨(congrArg (fun x => ‖x.val i j‖) e1).trans_le (e3 i j), fun w => ((A.ko w _).1 (e2 w) i j).1⟩,
    (congrArg (fun x => ‖x.inv i j‖) e1).trans_le (e3 i j), fun w => ((A.ko w _).1 (e2 w) i j).2⟩

end GeneralLinearForms.LocalBijection.SingleTermPoincareSeries
