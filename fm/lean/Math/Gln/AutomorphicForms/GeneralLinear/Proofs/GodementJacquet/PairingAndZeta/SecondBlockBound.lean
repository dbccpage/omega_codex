import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.ExtensionByZero

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingZetaIntegralFubini
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section ring
variable {R : Type} [CommRing R] {n i l : ℕ}
theorem transposeInv_continuous [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (transposeInverse₃ : GL (Fin n) R → GL (Fin n) R) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) R)).matrix_transpose
  · exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) R)).matrix_transpose
theorem blockDiag_continuous [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous fun p : GL (Fin i) R × GL (Fin l) R => bl p.1 p.2 := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks (Units.continuous_val.comp continuous_fst) continuous_const
      continuous_const (Units.continuous_val.comp continuous_snd)) _ _
  · exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks (Units.continuous_coe_inv.comp continuous_fst) continuous_const
      continuous_const (Units.continuous_coe_inv.comp continuous_snd)) _ _
end ring

section joint
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

theorem measurable_extendByZero_param {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : X × GL (Fin n) K → ℂ) (hf : Continuous f) :
    Measurable (fun p : X × Mx n K => ex0 (fun u => f (p.1, u)) p.2) := by
  set V : Set (X × Mx n K) := {p | IsUnit (of p.2)} with hVdef
  have hV : IsOpen V := by
    have : V = (fun p : X × Mx n K => (of p.2).det) ⁻¹' {0}ᶜ := by
      ext p; simp [V, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [this]; exact isOpen_compl_singleton.preimage (ZetaIntegrability.cont_det.comp continuous_snd)
  apply measurable_of_restrict_of_restrict_compl hV.measurableSet
  · have hc : Continuous (fun q : V => (⟨q.1.2, q.2⟩ : {x : Mx n K | IsUnit (of x)})) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have : V.domRestrict (fun p : X × Mx n K => ex0 (fun u => f (p.1, u)) p.2) =
        f ∘ (fun q : V => (q.1.1, ((⟨q.1.2, q.2⟩ : {x : Mx n K | IsUnit (of x)}).2 : IsUnit (of q.1.2)).unit)) := by
      funext q
      change ex0 (fun u => f (q.1.1, u)) q.1.2 = _
      unfold ex0
      rw [dif_pos (show IsUnit (of q.1.2) from q.2)]
      rfl
    rw [this]
    exact (hf.comp ((continuous_fst.comp continuous_subtype_val).prodMk (ZetaIntegrability.cont_unit.comp hc))).measurable
  · have : Vᶜ.domRestrict (fun p : X × Mx n K => ex0 (fun u => f (p.1, u)) p.2) = fun _ => 0 := by
      funext q
      change ex0 (fun u => f (q.1.1, u)) q.1.2 = 0
      unfold ex0
      rw [dif_neg (show ¬ IsUnit (of q.1.2) from q.2)]
    rw [this]; exact measurable_const
end joint

variable {k : Type} [Field k] [NumberField k] {n i l : ℕ}

theorem logNormDet_mul_eq_add₃ (hl : IdeleLogNormProperties k) (g h : G k n) : lnd (g * h) = lnd g + lnd h := by
  unfold lnd; rw [map_mul, hl.mul]
theorem cont_det : Continuous (GeneralLinearGroup.det : G k n → (Ad k)ˣ) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val, Continuous.matrix_det Units.continuous_coe_inv⟩
theorem logNormDet_continuous₂ (hl : IdeleLogNormProperties k) : Continuous (lnd : G k n → ℝ) := hl.cont.comp cont_det
theorem measurableSet_preimage_logNormDet (hl : IdeleLogNormProperties k) (s : Set ℝ) (hs : MeasurableSet s) : MeasurableSet {g : G k n | lnd g ∈ s} :=
  (logNormDet_continuous₂ hl).measurable hs

theorem norm_ex (u t : ℝ) (m : ℕ) : ‖exp (-((u : ℂ) + m / 2) * (t : ℂ))‖ = Real.exp (-(u + m / 2) * t) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem th_rat (hb : BlockMatrixIdentities (Ad k) i l) {z : (Ad k)ˣ} {c : ℂ} {Θ : G k (i + l) → ℂ} (hP : PP z c Θ) (γ : GL (Fin i) k) (γ' : GL (Fin l) k)
    (a : G k i) (d : G k l) : Θ (bl (rat γ * a) (rat γ' * d)) = Θ (bl a d) := by
  rw [hb.mul.2, hP.2.1]

theorem blockPairingIntegrand_continuous (hl : IdeleLogNormProperties k) (y : ℝ) {e : G k i → ℂ} {Θ : G k (i + l) → ℂ} (he : Continuous e) (hΘ : Continuous Θ) :
    Continuous fun p : G k l × G k i => dnI y e Θ p.1 p.2 := by
  unfold dnI
  refine ((hΘ.comp (blockDiag_continuous.comp (continuous_snd.prodMk continuous_fst))).mul ?_).mul (he.comp (transposeInv_continuous.comp continuous_snd))
  exact continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp ((logNormDet_continuous₂ hl).comp continuous_snd)))

theorem bound (hh1 : AdelicHeightRules k i) (hh2 : AdelicHeightRules k l) (hh3 : AdelicHeightRules k (i + l)) (hb : BlockMatrixIdentities (Ad k) i l) (r : ℕ) (w y : ℝ) {z : (Ad k)ˣ} {c : ℂ} {Θ : G k (i + l) → ℂ}
    {e : G k i → ℂ} (hΘ : HasModerateGrowthOfOrder r Θ) (hP : PP z c Θ) (hr : IsRapidlyDecreasingOnBands (e ∘ transposeInverse₃)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d a, lnd a ∈ Set.Icc 0 w → ‖dnI y e Θ d a‖ ≤ C * hh d ^ r := by
  obtain ⟨C1, h1⟩ := hΘ.2
  obtain ⟨C2, h2⟩ := hr r 0 w
  refine ⟨|C1| * Real.exp (|y + l / 2| * |w|) * |C2|, by positivity, fun d a ha => ?_⟩
  obtain ⟨γ, hγ⟩ := h2 a ha
  have e1 : ‖Θ (bl a d)‖ ≤ |C1| * (hh (rat γ * a) ^ r * hh d ^ r) := by
    have := th_rat hb hP γ 1 a d
    rw [map_one, one_mul] at this
    rw [← this, ← mul_pow]
    refine (h1 _).trans ?_
    have h3 : hh (bl (rat γ * a) d) ^ r ≤ (hh (rat γ * a) * hh d) ^ r :=
      pow_le_pow_left₀ (le_trans zero_le_one (hh3.one _).1) (hh1.bl l _ d) r
    exact (mul_le_mul_of_nonneg_right (le_abs_self C1) (pow_nonneg (le_trans zero_le_one (hh3.one _).1) r)).trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
  have e2 : ‖exp (-((y : ℂ) + l / 2) * (lnd a : ℂ))‖ ≤ Real.exp (|y + l / 2| * |w|) := by
    rw [norm_ex]; apply Real.exp_le_exp.2
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg ha.1]; exact ha.2.trans (le_abs_self _)
  have e3 : ‖e (transposeInverse₃ a)‖ * hh (rat γ * a) ^ r ≤ |C2| := hγ.trans (le_abs_self _)
  have hA : 0 ≤ hh (rat γ * a) ^ r := pow_nonneg (le_trans zero_le_one (hh1.one _).1) r
  have hD : 0 ≤ hh d ^ r := pow_nonneg (le_trans zero_le_one (hh2.one _).1) r
  unfold dnI
  rw [norm_mul, norm_mul]
  calc ‖Θ (bl a d)‖ * ‖exp (-((y : ℂ) + l / 2) * (lnd a : ℂ))‖ * ‖e (transposeInverse₃ a)‖
      ≤ |C1| * (hh (rat γ * a) ^ r * hh d ^ r) * Real.exp (|y + l / 2| * |w|) * ‖e (transposeInverse₃ a)‖ := by
        gcongr
    _ = |C1| * Real.exp (|y + l / 2| * |w|) * (‖e (transposeInverse₃ a)‖ * hh (rat γ * a) ^ r) * hh d ^ r := by ring
    _ ≤ |C1| * Real.exp (|y + l / 2| * |w|) * |C2| * hh d ^ r := by
        gcongr

end GeneralLinearForms.GodementJacquet.PairingZetaIntegralFubini
