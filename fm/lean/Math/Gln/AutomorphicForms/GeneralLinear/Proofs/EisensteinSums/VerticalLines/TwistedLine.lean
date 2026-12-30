import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.LeftVerticalLine
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.Bound
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanFactor.CompactBall
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.CongruenceNeighbourhoods
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.IntegrandBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistedVerticalLine
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk (logNormDet_mul₄ logDet_eq_zero_of_integral_everywhere)
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (logNormDet_scalar₂ logNormDet_rational_eq_zero)
open GeneralLinearForms.Proofs₂.EisensteinSectionBound (exp_mul_abs_logNormDet_le_height_pow)
open GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor (ball_cpt)
open GeneralLinearForms.GodementJacquet.FirstBlockPairingDecay (continuous_logNormDet₄)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (avg_smul)

variable {k : Type} [Field k] [NumberField k]

theorem q_pos (v : Pl k) : 0 < q v := by
  have := HeightOneSpectrum.one_lt_absNorm v
  simp only [q]; exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)
theorem map_mul_cpow_aZ_neg_eq_aZ_swap (a b : Sys k) (z : ℂ) (u : Pl k) : (aZ b a (-z) u).map (· * (q u : ℂ) ^ z) = aZ a b z u := by
  unfold aZ
  rw [Multiset.map_add, Multiset.map_map, add_comm]
  congr 1
  have q0 : (q u : ℂ) ≠ 0 := by exact_mod_cast (q_pos u).ne'
  have : ((fun x : ℂ => x * (q u : ℂ) ^ z) ∘ fun x : ℂ => x * (q u : ℂ) ^ (-z)) = id := by
    funext x
    simp only [Function.comp, id]
    rw [mul_assoc, ← Complex.cpow_add _ _ q0]; simp
  rw [this, Multiset.map_id]

variable [AdeleTopologyProperties k]

theorem co_chi (c : k) {n : ℕ} (χ : G k n → ℂ) (hχ : ∀ p (x : Fin p → Ad k) g, χ (RankinSelbergDefinitions.col p x * g) = χ g) (F : G k n → ℂ) (g : G k n) : co c 0 (fun g => χ g * F g) g = χ g * co c 0 F g := by
  have key : ∀ j g, coF c (fun g => χ g * F g) j g = χ g * coF c F j g := by
    intro j
    induction j with
    | zero => intro g; rfl
    | succ j ih =>
      intro g
      show step c _ (coF c (fun g => χ g * F g) j) g = χ g * step c _ (coF c F j) g
      unfold step
      rw [← avg_smul]
      congr 1; funext x
      rw [ih, hχ]; ring
  exact key _ g

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → GodementJacquet.St_ht2 → DetTwistSatake → St_line → LeftVerticalLineFamily := by
  intro hb hc hl _ hm _ ht ht2 htw hline k _ _ _ _ i l n c S a b Φ Φ' ω ω' hn hne hU hA hA' hω hω'
  obtain ⟨M, ε₀, Wf', R₀, hM, hW, H⟩ := hline k l i n c S b a Φ' Φ ω' ω (by omega) hne hU hA' hA hω' hω
  obtain ⟨c₀, hc₀, _⟩ := ht2 k n
  have cl : Continuous (lnd : G k n → ℝ) := continuous_logNormDet₄ (hl k)
  have cj : Continuous fun t : GL (Fin n) (EE k) => lnd (jE t : G k n) := cl.comp (hc k n).cont.2.1
  have e1 : min ε₀ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have e2 : min ε₀ (1 / 2) ≤ ε₀ := min_le_left _ _
  obtain ⟨Λ, hΛ⟩ := (ball_cpt (k := k) (n := n) (min ε₀ (1 / 2)) e1).exists_bound_of_continuousOn cj.continuousOn
  refine ⟨M, min ε₀ (1 / 2), fun z t => exp (-z * lnd (jE t : G k n)) * Wf' (-z) t, R₀, hM, ⟨lt_min hW.pos (by norm_num), fun t ht' => ?_, fun R => ?_, fun z => ?_, ?_⟩, fun R hR => ?_⟩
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
  · obtain ⟨C', r', E', cc', L⟩ := H R hR
    have hz' : ∀ z : ℂ, z.re = -(R : ℝ) → (-z).re = (R : ℝ) := fun z hz => by rw [Complex.neg_re, hz, neg_neg]
    have hχ : ∀ (z : ℂ) p (x : Fin p → Ad k) (g : G k n), exp (-z * lnd (RankinSelbergDefinitions.col p x * g)) = exp (-z * lnd g) := fun z p x g => by
      rw [logNormDet_mul₄ hl, GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.logNormDet_eq_zero_of_unipotent₂ (hl k) (hm _ n) _ ((hm _ n).col p x x).1.1, zero_add]
    refine ⟨Real.exp (R * c₀) * |C'|, R * c₀ + r', fun z g => exp (-z * lnd g) * E' (-z) g, fun z => cc' (-z), ⟨fun z hz => ?_, fun z hz g => ?_, fun z hz γ g hγ => ?_, fun z hz y g hy => ?_, fun z hz u hu => ?_, fun z hz t g => ?_, fun z hz => L.cge _ (hz' z hz), fun z hz t ht' => ?_⟩⟩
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

end GeneralLinearForms.Proofs₂.TwistedVerticalLine
