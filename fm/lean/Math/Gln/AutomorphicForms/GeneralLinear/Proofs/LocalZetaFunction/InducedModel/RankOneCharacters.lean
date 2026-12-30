import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.Twists
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.SeriesOnBand
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.Bound
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ModerateGrowth.LevelSplitting

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedModelRankOne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.TwistAdmissibility (scalar_GL1_val scalar_GL1_inv_apply scalar_det_GL1 det_scalar_GL1 near_local_scalar_GL1 norm_det_of_mem_integralGL1 unr th_cont th_mul lev det_rat)
open GeneralLinearForms.Proofs₂.BandIdentityComparison (logDet_mul_eq_add₂ logDet_continuous logDet_localEmbed_eq_log_norm_det logDet_rational)

variable {k : Type} [Field k] [NumberField k]

def RankOneTwistedCharacter (θ : (Ad k)ˣ →* ℂ) (z : ℝ) (g : G k 1) : ℂ := th1 θ g * ((Real.exp (z * lnd g) : ℝ) : ℂ)

theorem rankOneCharacter_mul (hl : AllIdeleLogNormProperties) (θ : (Ad k)ˣ →* ℂ) (z : ℝ) (g y : G k 1) : RankOneTwistedCharacter θ z (g * y) = RankOneTwistedCharacter θ z g * RankOneTwistedCharacter θ z y := by
  unfold RankOneTwistedCharacter
  rw [th_mul, logDet_mul_eq_add₂ hl, mul_add, Real.exp_add]; push_cast; ring

theorem continuous_rankOneCharacter (hl : AllIdeleLogNormProperties) {θ : (Ad k)ˣ →* ℂ} (hθ : IsChar θ) (z : ℝ) : Continuous (RankOneTwistedCharacter θ z) :=
  (th_cont hθ).mul (continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (logDet_continuous hl))))

theorem norm_rankOneCharacter {θ : (Ad k)ˣ →* ℂ} (hθ : IsChar θ) (z : ℝ) (g : G k 1) : ‖RankOneTwistedCharacter θ z g‖ = Real.exp (z * lnd g) := by
  unfold RankOneTwistedCharacter th1
  rw [norm_mul, hθ.abs, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem Ph_jFin_eq_cu_det_mul_exp (hc : St_cmp) (hl : AllIdeleLogNormProperties) (θ : (Ad k)ˣ →* ℂ) (z : ℝ) (u : Pl k) (x : GL (Fin 1) (u.adicCompletion k)) :
    RankOneTwistedCharacter θ z (finitePlaceEmbedding u x) = cu θ u (GeneralLinearGroup.det x) * ((Real.exp (z * Real.log ‖(GeneralLinearGroup.det x).val‖) : ℝ) : ℂ) := by
  unfold RankOneTwistedCharacter th1 cu
  rw [scalar_det_GL1, logDet_localEmbed_eq_log_norm_det hc hl]; rfl

theorem rankOneCharacter_one (hl : AllIdeleLogNormProperties) (θ : (Ad k)ˣ →* ℂ) (z : ℝ) : RankOneTwistedCharacter θ z 1 = 1 := by
  have h0 : lnd (1 : G k 1) = 0 := by have := logDet_mul_eq_add₂ hl (1 : G k 1) 1; rw [mul_one] at this; linarith
  unfold RankOneTwistedCharacter th1
  rw [map_one, map_one, h0, mul_zero, Real.exp_zero]; simp

open scoped Matrix.Norms.Operator in
theorem exists_MG_Ph_of_isChar (hl : AllIdeleLogNormProperties) (ht : GodementJacquet.St_ht2) {θ : (Ad k)ˣ →* ℂ} (hθ : IsChar θ) (z : ℝ) : ∃ r, HasModerateGrowthOfOrder r (RankOneTwistedCharacter θ z) := by
  obtain ⟨c, hc, -⟩ := ht k 1
  refine ⟨⌈|z|⌉₊ * c, continuous_rankOneCharacter hl hθ z, Real.exp (⌈|z|⌉₊ * c), fun g => ?_⟩
  have h1 : 1 ≤ hh g := by
    have := GeneralLinearForms.GodementJacquet.ModerateGrowthBound₂.one_add_nm_ginf_le_hh g
    have h0 : 0 ≤ nm (glInfiniteComponent g) := by unfold nm; positivity
    linarith
  rw [norm_rankOneCharacter hθ]
  refine le_trans (Real.exp_le_exp.2 ?_) (GeneralLinearForms.Proofs₂.EisensteinSectionBound.exp_mul_abs_logNormDet_le_height_pow c g h1 (hc g) ⌈|z|⌉₊)
  calc z * lnd g ≤ |z * lnd g| := le_abs_self _
    _ = |z| * |lnd g| := abs_mul _ _
    _ ≤ ⌈|z|⌉₊ * |lnd g| := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (abs_nonneg _)

theorem pw1 (e : ℕ → Pl k → ℂ) (z : ℝ) (u : Pl k) : shiftedPowerSystem e 0 (fun _ : Fin 1 => z) u = {e 0 u * (((q u) ^ (-z) : ℝ) : ℂ)} := by
  simp [shiftedPowerSystem]

theorem aa [AdeleTopologyProperties k] (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (ht : GodementJacquet.St_ht2) (hq : NumberFieldPlaces.St_q1) (c : k) (S : Finset (Pl k)) {θ : (Ad k)ˣ →* ℂ} (hθ : IsChar θ) (e : ℕ → Pl k → ℂ)
    (hun : ∀ u ∉ S, IsUnramifiedWithValueAt θ u (e 0 u)) (z : ℝ) : AA c S (shiftedPowerSystem e 0 fun _ : Fin 1 => z) (RankOneTwistedCharacter θ z) := by
  have hko : ∀ u ∉ S, ∀ κ ∈ KO u 1, RankOneTwistedCharacter θ z (finitePlaceEmbedding u κ) = 1 := fun u hu κ hκ => by
    rw [Ph_jFin_eq_cu_det_mul_exp hc hl, norm_det_of_mem_integralGL1 (hc k 1) hκ, Real.log_one, mul_zero, Real.exp_zero]
    unfold cu
    rw [unr (hb k) (hun u hu) _ (norm_det_of_mem_integralGL1 (hc k 1) hκ)]; simp
  obtain ⟨M, hM, hL⟩ := lev (hb k) (hc k 1) hθ S (e 0) hun
  refine ⟨exists_MG_Ph_of_isChar hl ht hθ z, fun γ g _ => ?_, fun w => ⟨RankOneTwistedCharacter θ z (blockScalarDiagonal 1 w), fun g => rankOneCharacter_mul hl θ z _ _⟩, ⟨M, hM, fun y g hy => ?_⟩,
    fun u hu => ⟨⟨by rw [pw1]; rfl, fun κ hκ g => by rw [rankOneCharacter_mul hl, hko u hu κ hκ, mul_one], fun ϖ hϖ i hi g => ?_⟩, ?_⟩, ?_⟩
  · rw [rankOneCharacter_mul hl]
    have : RankOneTwistedCharacter θ z (rat γ) = 1 := by
      unfold RankOneTwistedCharacter th1; rw [det_rat, hθ.triv, logDet_rational hl, mul_zero, Real.exp_zero]; simp
    rw [this, one_mul]
  · unfold RankOneTwistedCharacter
    rw [hL y g hy, logDet_mul_eq_add₂ hl, GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk.logDet_eq_zero_of_integral_everywhere hb hl y (GeneralLinearForms.Proofs₂.TestFunctionConstruction.archComponent_eq_one_of_near hy) fun v => (hy.2.2 v).1, add_zero]
  · unfold hecke
    have h1 : ∀ w : GL (Fin 1) (u.adicCompletion k), (∀ x, w * x = x * w) → ∑ᶠ h ∈ MulAction.orbit (KO u 1) (w : _ ⧸ KO u 1), RankOneTwistedCharacter θ z (g * finitePlaceEmbedding u h.out) = RankOneTwistedCharacter θ z (g * finitePlaceEmbedding u w) := fun w hw =>
      GeneralLinearForms.Proofs₂.RankOneAdmissibility.sum_one (KO u 1) (fun x => RankOneTwistedCharacter θ z (g * finitePlaceEmbedding u x)) (fun x κ hκ => by
        show RankOneTwistedCharacter θ z (g * finitePlaceEmbedding u (x * κ)) = _
        rw [map_mul, ← mul_assoc, rankOneCharacter_mul hl, hko u hu κ hκ, mul_one]) w hw
    rw [pw1]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · rw [GeneralLinearForms.Proofs₂.RankOneAdmissibility.partialScalar_zero₅, h1 1 (fun x => by simp)]; simp [Multiset.esymm]
    · have e1 : ∀ a : ℂ, ({a} : Multiset ℂ).esymm 1 = a := fun a => by simp [Multiset.esymm, Multiset.powersetCard_one]
      have e2 : RankOneTwistedCharacter θ z (finitePlaceEmbedding u (blockScalarDiagonal 1 ϖ)) = e 0 u * (((q u) ^ (-z) : ℝ) : ℂ) := by
        have h2 := hun u hu ϖ 1 hϖ
        rw [zpow_one] at h2
        have h3 := (((hb k).nrm u ϖ.val).2.1 1).1 hϖ
        have q0 : 0 < q u := by linarith [(hq k).1 u]
        rw [Ph_jFin_eq_cu_det_mul_exp hc hl, det_scalar_GL1, h3]
        unfold cu
        rw [h2, Real.log_zpow, Real.rpow_def_of_pos q0]
        congr 3; push_cast; ring
      rw [h1 _ (GeneralLinearForms.Proofs₂.RankOneAdmissibility.scalar_mul_comm_GL ϖ), e1, rankOneCharacter_mul hl, e2]; simp [mul_comm]
  · rw [pw1]
    intro h0
    have h1 := GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation.norm_unramified_char_uniformizer_eq_one θ hθ u (e 0 u) (hun u hu)
    have q0 : 0 < q u := by linarith [(hq k).1 u]
    have h2 := (Multiset.mem_singleton.1 h0).symm
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [h3, norm_zero] at h1; exact zero_ne_one h1
    · exact (Real.rpow_pos_of_pos q0 _).ne' (Complex.ofReal_eq_zero.1 h3)
  · show RankOneTwistedCharacter θ z 1 ≠ 0
    rw [rankOneCharacter_one hl]; exact one_ne_zero

end GeneralLinearForms.Proofs₂.InducedModelRankOne
