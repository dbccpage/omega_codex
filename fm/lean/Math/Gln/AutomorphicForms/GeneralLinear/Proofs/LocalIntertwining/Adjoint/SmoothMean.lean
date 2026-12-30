import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.IntertwiningOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalSeries.CompactAverageFiniteSum
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.LevelSpan
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.LevelsAndContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

variable {k : Type} [Field k] [NumberField k] {n : ℕ} (v : Pl k)

def IsRightSmoothLocal (f : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop := ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ HasLevelAlong v (MonoidHom.id _) t f

variable {v}

theorem localLevel_id_of_norm_le {t t' : v.adicCompletion k} (h : ‖t'‖ ≤ ‖t‖) {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : HasLevelAlong v (MonoidHom.id _) t f) :
    HasLevelAlong v (MonoidHom.id _) t' f := fun κ hκ g => hf κ ⟨hκ.1, fun a b => (hκ.2 a b).trans h⟩ g

theorem IsRightSmoothLocal.of {t : v.adicCompletion k} (ht : t ≠ 0) {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : HasLevelAlong v (MonoidHom.id _) t f) : IsRightSmoothLocal v f := by
  by_cases h : ‖t‖ ≤ 1
  · exact ⟨t, ht, h, hf⟩
  · exact ⟨1, one_ne_zero, by simp, localLevel_id_of_norm_le (by rw [norm_one]; exact (not_le.1 h).le) hf⟩

theorem IsRightSmoothLocal.common {f g : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : IsRightSmoothLocal v f) (hg : IsRightSmoothLocal v g) :
    ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ HasLevelAlong v (MonoidHom.id _) t f ∧ HasLevelAlong v (MonoidHom.id _) t g := by
  obtain ⟨t, h0, h1, h⟩ := hf
  obtain ⟨s, g0, g1, h'⟩ := hg
  rcases le_total ‖t‖ ‖s‖ with e | e
  · exact ⟨t, h0, h1, h, localLevel_id_of_norm_le e h'⟩
  · exact ⟨s, g0, g1, localLevel_id_of_norm_le e h, h'⟩

theorem IsRightSmoothLocal.zero : IsRightSmoothLocal v (fun _ : GL (Fin n) (v.adicCompletion k) => (0 : ℂ)) := ⟨1, one_ne_zero, by simp, fun _ _ _ => rfl⟩

theorem IsRightSmoothLocal.add {f g : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : IsRightSmoothLocal v f) (hg : IsRightSmoothLocal v g) : IsRightSmoothLocal v (fun x => f x + g x) := by
  obtain ⟨t, h0, h1, a, b⟩ := hf.common hg
  exact ⟨t, h0, h1, fun κ hκ x => by simp only [a κ hκ x, b κ hκ x]⟩

theorem IsRightSmoothLocal.mul {f g : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : IsRightSmoothLocal v f) (hg : IsRightSmoothLocal v g) : IsRightSmoothLocal v (fun x => f x * g x) := by
  obtain ⟨t, h0, h1, a, b⟩ := hf.common hg
  exact ⟨t, h0, h1, fun κ hκ x => by simp only [a κ hκ x, b κ hκ x]⟩

theorem IsRightSmoothLocal.smul {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : IsRightSmoothLocal v f) (c : ℂ) : IsRightSmoothLocal v (fun x => c * f x) := by
  obtain ⟨t, h0, h1, a⟩ := hf
  exact ⟨t, h0, h1, fun κ hκ x => by simp only [a κ hκ x]⟩

theorem IsRightSmoothLocal.conj {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : IsRightSmoothLocal v f) : IsRightSmoothLocal v (fun x => conj (f x)) := by
  obtain ⟨t, h0, h1, a⟩ := hf
  exact ⟨t, h0, h1, fun κ hκ x => by simp only [a κ hκ x]⟩

theorem IsRightSmoothLocal.tr (hb : AdelicAnalysis.St_bas) (hc : AdelicAnalysis.St_cmp) {t₁ : v.adicCompletion k} (t0 : t₁ ≠ 0) (t1 : ‖t₁‖ < 1)
    {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : IsRightSmoothLocal v f) (g : GL (Fin n) (v.adicCompletion k)) : IsRightSmoothLocal v (fun x => f (x * g)) := by
  obtain ⟨t, h0, h1, a⟩ := hf
  set B : ℝ := ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
  have hle : ∀ a b, ‖g.val a b‖ + ‖g.inv a b‖ ≤ B := fun a b =>
    (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun b _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun a _ => Finset.sum_nonneg fun b _ => by positivity) (Finset.mem_univ a))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (B * B + 1) by positivity) t1
  have hN' : ‖t₁‖ ^ N * (B * B) ≤ 1 := by
    have : ‖t₁‖ ^ N * (B * B + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hN
    nlinarith [pow_nonneg (norm_nonneg t₁) N]
  have hn : ‖t * t₁ ^ N‖ = ‖t‖ * ‖t₁‖ ^ N := by rw [norm_mul, norm_pow]
  refine ⟨t * t₁ ^ N, mul_ne_zero h0 (pow_ne_zero _ t0), ?_, ?_⟩
  · rw [hn]
    exact mul_le_one₀ h1 (by positivity) (pow_le_one₀ (norm_nonneg _) t1.le)
  · have := GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.lev_tr hb hc v (MonoidHom.id _) (t' := t * t₁ ^ N) a g hB0
      (fun a b => le_trans (by linarith [norm_nonneg (g.inv a b)]) (hle a b))
      (fun a b => le_trans (by linarith [norm_nonneg (g.val a b)]) (hle a b))
      (by rw [hn]; nlinarith [norm_nonneg t]) h1
    exact this

theorem IsRightSmoothLocal.cont (hb : AdelicAnalysis.St_bas) {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : IsRightSmoothLocal v f) : Continuous f := by
  obtain ⟨t, h0, -, a⟩ := hf
  have hK := GeneralLinearForms.Proofs₂.BigCellSupportInduction.kl_nhd (n := n) (v := v) (hb k) t h0
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq f).2 fun h => ?_)
  have e : (fun x => h⁻¹ * x) ⁻¹' (PrincipalCongruenceSubgroup₉ v n t) ∈ 𝓝 h := by
    apply (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    simpa using hK
  filter_upwards [e] with x hx
  have := a _ hx h
  simpa using this

variable [AdeleTopologyProperties k]

theorem compactMean_add (ho : ReductionTheory.ReductionTheoryDef3) (hb : AdelicAnalysis.St_bas) (hc : AdelicAnalysis.St_cmp) {f g : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : IsRightSmoothLocal v f) (hg : IsRightSmoothLocal v g) :
    mK v (fun x => f x + g x) = mK v f + mK v g := by
  obtain ⟨t, h0, -, a, b⟩ := hf.common hg
  obtain ⟨ι, T, κ, w, H⟩ := GeneralLinearForms.Proofs₂.LocallyConstantCompactMean.compactAverage_eq_finite_sum (m := n) ho hb hc v h0
  rw [H _ (fun κ hκ x => congrArg₂ (· + ·) (a κ hκ x) (b κ hκ x)), H f a, H g b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem compactMean_const_mul (f : GL (Fin n) (v.adicCompletion k) → ℂ) (c : ℂ) : mK v (fun x => c * f x) = c * mK v f := by
  unfold mK
  rw [integral_const_mul, mul_div_assoc]

theorem compactMean_mul_conj_ne_zero (ho : ReductionTheory.ReductionTheoryDef3) (hb : AdelicAnalysis.St_bas) (hc : AdelicAnalysis.St_cmp) {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : IsRightSmoothLocal v f) (h1 : f 1 ≠ 0) :
    mK v (fun x => f x * conj (f x)) ≠ 0 := by
  have C := hc k n
  have hfin := GeneralLinearForms.Proofs₂.FactorisationAtPlaces.B0_fin (ho k n) C
  have hpos := GeneralLinearForms.Proofs₂.FactorisationAtPlaces.B0_pos (k := k) (m := n) C
  have hB : IsCompact (B0 k n) := ((ho k n).cpt 2).of_isClosed_subset (GeneralLinearForms.Proofs₂.LocallyConstantCompactMean.B0_closed hc) (GeneralLinearForms.Proofs₂.FactorisationAtPlaces.baseSet_subset_omega_two C)
  have hg : Continuous fun y : G k n => ‖f (gv v y)‖ ^ 2 := ((hf.cont hb).comp (C.cont.2.2 v)).norm.pow 2
  have e : (fun y : G k n => f (gv v y) * conj (f (gv v y))) = fun y => ((‖f (gv v y)‖ ^ 2 : ℝ) : ℂ) := by
    funext y; rw [Complex.mul_conj']; push_cast; rfl
  unfold mK
  rw [e, integral_complex_ofReal]
  refine div_ne_zero ?_ ?_
  · have : 0 < ∫ y in B0 k n, ‖f (gv v y)‖ ^ 2 ∂Measure.haar := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y => by positivity) (hg.continuousOn.integrableOn_compact hB)]
      refine Measure.measure_pos_of_mem_nhds _ (inter_mem (hg.isOpen_support.mem_nhds ?_) (GeneralLinearForms.Proofs₂.FactorisationAtPlaces.B0_nhd C))
      rw [Function.mem_support, map_one]
      exact pow_ne_zero _ (norm_ne_zero_iff.2 h1)
    exact_mod_cast this.ne'
  · exact_mod_cast (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'

end GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint
