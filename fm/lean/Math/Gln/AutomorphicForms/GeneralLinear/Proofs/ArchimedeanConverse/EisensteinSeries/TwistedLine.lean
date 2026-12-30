import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.OneLine
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalLines.TwistedLine

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinVerticalLines
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk (logNormDet_mul₄ logDet_eq_zero_of_integral_everywhere)
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (logNormDet_scalar₂ logNormDet_rational_eq_zero)
open GeneralLinearForms.Proofs₂.EisensteinSectionBound (exp_mul_abs_logNormDet_le_height_pow)
open GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor (ball_cpt)
open GeneralLinearForms.GodementJacquet.FirstBlockPairingDecay (continuous_logNormDet₄)
open GeneralLinearForms.Proofs₂.TwistedVerticalLine (map_mul_cpow_aZ_neg_eq_aZ_swap co_chi)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem twLine (hb : AdelicAnalysis.St_bas) (hc : AdelicAnalysis.St_cmp) (hl : AdelicAnalysis.AllIdeleLogNormProperties) (hm : ReductionTheory.St_mat) (ht : GodementJacquet.St_ht) (ht2 : GodementJacquet.St_ht2) (htw : DetTwistSatake)
    (i l n : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k) (ω ω' : (Ad k)ˣ → ℂ) (hn : n = i + l) (M : (Ad k)ˣ) (ε₀ : ℝ)
    (Wf' : ℂ → GL (Fin n) (EE k) → ℂ) (hW : WhittakerFamilyData ε₀ Wf') :
    WhittakerFamilyData (min ε₀ (1 / 2)) (fun z t => exp (-z * lnd (jE t : G k n)) * Wf' (-z) t) ∧
    ∀ (R : ℕ) (C' : ℝ) (r' : ℕ) (E' : ℂ → G k n → ℂ) (cc' : ℂ → ℂ), VerticalLineFamilyData c S b a i ω' ω M ε₀ Wf' R C' r' E' cc' → ∃ (C : ℝ) (r : ℕ),
      VerticalLineFamilyData c S a b l ω ω' M (min ε₀ (1 / 2)) (fun z t => exp (-z * lnd (jE t : G k n)) * Wf' (-z) t) (-R) C r
        (fun z g => exp (-z * lnd g) * E' (-z) g) (fun z => cc' (-z)) := by
  obtain ⟨c₀, hc₀, _⟩ := ht2 k n
  have cl : Continuous (lnd : G k n → ℝ) := continuous_logNormDet₄ (hl k)
  have cj : Continuous fun t : GL (Fin n) (EE k) => lnd (jE t : G k n) := cl.comp (hc k n).cont.2.1
  have e1 : min ε₀ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have e2 : min ε₀ (1 / 2) ≤ ε₀ := min_le_left _ _
  obtain ⟨Λ, hΛ⟩ := (ball_cpt (k := k) (n := n) (min ε₀ (1 / 2)) e1).exists_bound_of_continuousOn cj.continuousOn
  refine ⟨⟨lt_min hW.pos (by norm_num), fun t ht' => ?_, fun R => ?_, fun z => ?_, ?_⟩, fun R C' r' E' cc' L => ?_⟩
  · exact ((differentiable_id.neg.mul_const _).cexp).mul ((hW.ent t (ht'.trans e2)).comp differentiable_id.neg)
  · obtain ⟨B, hB⟩ := hW.bd R
    refine ⟨Real.exp (|R| * Λ) * B, fun z t hz ht' => ?_⟩
    rw [norm_mul, Complex.norm_exp]
    have h1 := hΛ t ht'
    rw [Real.norm_eq_abs] at h1
    have h2 : (-z * (lnd (jE t : G k n) : ℂ)).re ≤ |R| * Λ := by
      have : (-z * (lnd (jE t : G k n) : ℂ)).re = -z.re * lnd (jE t : G k n) := by simp
      rw [this]
      calc -z.re * lnd (jE t : G k n) ≤ |-z.re * lnd (jE t : G k n)| := le_abs_self _
        _ = |z.re| * |lnd (jE t : G k n)| := by rw [abs_mul, abs_neg]
        _ ≤ |R| * Λ := mul_le_mul (hz.trans (le_abs_self _)) h1 (abs_nonneg _) (abs_nonneg _)
    have h3 := hB (-z) t (by simpa using hz) (ht'.trans e2)
    exact mul_le_mul (Real.exp_le_exp.2 h2) h3 (norm_nonneg _) (Real.exp_pos _).le
  · refine ContinuousOn.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp cj))).continuousOn ((hW.cont (-z)).mono fun t ht' => ?_)
    exact le_trans ht' e2
  · simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]; exact hW.ne
  · have hz' : ∀ z : ℂ, z.re = -(R : ℝ) → (-z).re = (R : ℝ) := fun z hz => by rw [Complex.neg_re, hz, neg_neg]
    have hχ : ∀ (z : ℂ) p (x : Fin p → Ad k) (g : G k n), exp (-z * lnd (RankinSelbergDefinitions.col p x * g)) = exp (-z * lnd g) := fun z p x g => by
      rw [logNormDet_mul₄ hl, GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.logNormDet_eq_zero_of_unipotent₂ (hl k) (hm _ n) _ ((hm _ n).col p x x).1.1, zero_add]
    refine ⟨Real.exp (R * c₀) * |C'|, R * c₀ + r', ⟨fun z hz => ?_, fun z hz g => ?_, fun z hz γ g hγ => ?_, fun z hz y g hy => ?_, fun z hz u hu => ?_, fun z hz t g => ?_, fun z hz => L.cge _ (hz' z hz), fun z hz t ht' => ?_⟩⟩
    · exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp cl))).mul (L.cont _ (hz' z hz))
    · rw [norm_mul, Complex.norm_exp]
      have g1 := ((ht k n).one g).1
      have h2 : (-z * (lnd g : ℂ)).re ≤ R * |lnd g| := by
        have : (-z * (lnd g : ℂ)).re = R * lnd g := by simp [hz]
        rw [this]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg R)
      have h3 := (Real.exp_le_exp.2 h2).trans (exp_mul_abs_logNormDet_le_height_pow c₀ g g1 (hc₀ g) R)
      have h4 : ‖E' (-z) g‖ ≤ |C'| * hh g ^ r' := (L.le _ (hz' z hz) g).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (zero_le_one.trans g1) _))
      calc _ ≤ (Real.exp (R * c₀) * hh g ^ (R * c₀)) * (|C'| * hh g ^ r') := mul_le_mul h3 h4 (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans g1) _))
        _ = _ := by rw [pow_add]; ring
    · rw [logNormDet_mul₄ hl, logNormDet_rational_eq_zero (hl k), zero_add, L.inv _ (hz' z hz) γ g hγ]
    · rw [logNormDet_mul₄ hl, logDet_eq_zero_of_integral_everywhere hb hl y (GeneralLinearForms.Proofs₂.NearIdentityTestVectors.infinite_component_eq_one_of_near_zero hy) (fun v => (hy.2.2 v).1), add_zero, L.lev _ (hz' z hz) y g hy]
    · rw [← map_mul_cpow_aZ_neg_eq_aZ_swap]
      exact htw k n u _ _ z (L.sat _ (hz' z hz) u hu)
    · rw [logNormDet_mul₄ hl, logNormDet_scalar₂ (hl k) (hm _ n), L.cen _ (hz' z hz) t g]
      have : exp (-z * ((n * ln t + lnd g : ℝ) : ℂ)) * exp (- -z * i * ln t) = exp (-z * l * ln t) * exp (-z * lnd g) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
        have hn' : (n : ℂ) = i + l := by rw [hn]; push_cast; ring
        push_cast; rw [hn']; ring
      linear_combination (ω' t * ω t * E' (-z) g) * this
    · rw [co_chi c (fun g => exp (-z * lnd g)) (hχ z), L.wh _ (hz' z hz) t (ht'.trans e2)]; ring

end GeneralLinearForms.Proofs₂.EisensteinVerticalLines
