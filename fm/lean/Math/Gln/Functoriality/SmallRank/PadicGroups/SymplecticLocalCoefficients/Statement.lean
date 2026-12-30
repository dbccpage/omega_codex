import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Defs
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.LocalConverseTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ParabolicSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.GenericTransfer.ShahidiLocalCoefficient
section
open NumberField Matrix MeasureTheory Filter
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymmetricPowerDeduction SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
def GamEq_ {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ} (m : ℕ) (ψ : AddChar (Fv F v) Circle)
    (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) {N : ℕ} (Pi : Rp (GLv (Fin N) v)) : Prop :=
  ∀ (τ ρ : Rp (GLv (Fin m) v)) P Pd ε Q Qd η,
  SC τ → SC ρ → IsDual τ ρ → HasPairLAndEpsilonFactors Pi τ ψ P Pd ε → HasPairLAndEpsilonFactors (triv (GLv (Fin 1) v)) τ ψ Q Qd η →
  ∃ (c : ℂ) (k : ℤ) (x₀ : ℝ), c ≠ 0 ∧ ∀ s : ℂ, x₀ < s.re →
    lcoef ψ ρ 𝒲 s * gammaFactorRatio v Q Qd s / lcoef (n := 0) ψ ρ ⊤ s = c * (qv v : ℂ) ^ (k * s) * gammaFactorRatio v P Pd s
theorem gamEq_iff {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ} (ψ : AddChar (Fv F v) Circle)
    (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) {N : ℕ} (Pi : Rp (GLv (Fin N) v)) :
    GamEq ψ 𝒲 Pi ↔ ∀ m, GamEq_ m ψ 𝒲 Pi := Iff.rfl
def LocalCoefficientEqGammaSLTwo : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) (ψ : AddChar (Fv F v) Circle)
  (τ ρ : Rp (GLv (Fin 1) v)) Q Qd η, Continuous ψ → ψ ≠ 1 → SC τ → SC ρ → IsDual τ ρ →
  HasPairLAndEpsilonFactors (triv (GLv (Fin 1) v)) τ ψ Q Qd η → ∃ (c : ℂ) (k : ℤ) (x₀ : ℝ), c ≠ 0 ∧ ∀ s : ℂ, x₀ < s.re →
    lcoef (n := 0) ψ ρ ⊤ s = c * (qv v : ℂ) ^ (k * s) * gammaFactorRatio v Q Qd s
def HeiermannOpdamRank (n : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) (χ : Sp n (Fv F v) → Circle)
  (lam : Fin n → ℤ) (τ : Rp (leviSp v lam)) (r : ℤ → ℝ) (J : Rp (Sp n (Fv F v))),
  IsNondegenerateUnipotentCharacter χ → Compat χ → Antitone lam → (∀ a, 0 ≤ lam a) → IsIrreducibleTempered τ → IsGenericForCharacter χ (leviSp v lam).subtype τ →
  (∀ c ∈ positiveWeightValues lam, 0 < r c) → StrictMonoOn r (positiveWeightValues lam) → IsLanglandsQuotient₃ (SymplecticTwistedInduction τ r) J → IsGenericForCharacter χ (MonoidHom.id _) J →
  IsIrreducibleFunctionSpace (SymplecticTwistedInduction τ r)
theorem ho_iff : StandardModuleIrreducibleOfGeneric ↔ ∀ n, HeiermannOpdamRank n := ⟨fun h n F _ _ v => h F v n, fun h F _ _ v n => h n F v⟩
end LocalCoefficients
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
def nu (v : Pl F) : Measure (Fv F v) := (localFieldHaar v).withDensity fun x => ((‖x‖₊⁻¹ : ℝ≥0) : ℝ≥0∞)
instance : SFinite (nu v) := by unfold nu; infer_instance
def IsMulInvariantMeasure (ν : Measure (Fv F v)) : Prop := (∀ᵐ x ∂ν, x ≠ 0) ∧ ∀ a ≠ 0, ∀ f : Fv F v → ℝ≥0∞, Measurable f →
  ∫⁻ x, f (a * x) ∂ν = ∫⁻ x, f x ∂ν
theorem ae0 : ∀ᵐ x ∂localFieldHaar v, x ≠ 0 := by simp [ae_iff]
theorem measurable_nnnorm_inv : Measurable fun x : Fv F v => (‖x‖₊⁻¹ : ℝ≥0) := measurable_nnnorm.inv
theorem nu_inv : IsMulInvariantMeasure (nu v) := by
  refine ⟨(withDensity_absolutelyContinuous _ _).ae_le ae0, fun a ha f hf => ?_⟩
  rw [nu, lintegral_withDensity_eq_lintegral_mul _ measurable_nnnorm_inv.coe_nnreal_ennreal hf,
    lintegral_withDensity_eq_lintegral_mul _ measurable_nnnorm_inv.coe_nnreal_ennreal (g := fun x => f (a * x)) (hf.comp (measurable_const_mul a))]
  have := lintegral_comp_mul_left_local (localFieldHaar v) ha fun x => ((‖x‖₊⁻¹ : ℝ≥0) : ℝ≥0∞) * f x
  have n : ‖a‖₊ ≠ 0 := by simpa using ha
  simp only [nnnorm_mul, _root_.mul_inv, ENNReal.coe_mul, mul_assoc] at this
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, show ENNReal.ofReal ‖a‖⁻¹ = ((‖a‖₊⁻¹ : ℝ≥0) : ℝ≥0∞) from
    ENNReal.ofReal_coe_nnreal (p := ‖a‖₊⁻¹)] at this
  exact (ENNReal.mul_right_inj (by simpa using ha) ENNReal.coe_ne_top).1 this
theorem key {ν ν' : Measure (Fv F v)} [SFinite ν] [SFinite ν'] (h : IsMulInvariantMeasure ν) (h' : IsMulInvariantMeasure ν') {f g : Fv F v → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x ∂ν) * ∫⁻ y, g y ∂ν' = (∫⁻ x, f x ∂ν') * ∫⁻ y, g y⁻¹ ∂ν := by
  have m1 : Measurable (Function.uncurry fun x y : Fv F v => f (y * x) * g y) := by
    unfold Function.uncurry; fun_prop
  have m2 : Measurable (Function.uncurry fun x y : Fv F v => f y * g (x⁻¹ * y)) := by
    unfold Function.uncurry; fun_prop
  calc _ = ∫⁻ y, ∫⁻ x, f (y * x) * g y ∂ν ∂ν' := by
        rw [← lintegral_const_mul _ hg]
        refine lintegral_congr_ae (h'.1.mono fun y hy => ?_)
        simp only
        rw [lintegral_mul_const _ (by fun_prop), h.2 y hy f hf]
    _ = ∫⁻ x, ∫⁻ y, f y * g (x⁻¹ * y) ∂ν' ∂ν := by
        rw [← lintegral_lintegral_swap m1.aemeasurable]
        refine lintegral_congr_ae (h.1.mono fun x hx => ?_)
        simp only
        rw [← h'.2 x hx (fun y => f y * g (x⁻¹ * y)) (by fun_prop)]
        simp only [inv_mul_cancel_left₀ hx]; simp only [mul_comm x]
    _ = _ := by
        rw [lintegral_lintegral_swap m2.aemeasurable, ← lintegral_mul_const _ hf]
        refine lintegral_congr_ae (h'.1.mono fun y hy => ?_)
        simp only
        rw [lintegral_const_mul _ (by fun_prop), ← h.2 y⁻¹ (inv_ne_zero hy) (fun x => g x⁻¹) (by fun_prop)]
        simp [mul_comm]
def NormOneUnitSet (v : Pl F) : Set (Fv F v) := {x | ‖x‖ = 1}
theorem measurableSet_unitGroup : MeasurableSet (NormOneUnitSet v) := (isClopen_sphere v 1 one_ne_zero).isClosed.measurableSet
theorem mulHaar_unitGroup_eq : nu v (NormOneUnitSet v) = ENNReal.ofReal (1 - (qv v)⁻¹) := by
  have := localVolume_sphere (v := v) 0
  simp only [zpow_zero, one_mul] at this
  rw [nu, withDensity_apply _ measurableSet_unitGroup, setLIntegral_congr_fun (g := fun _ => 1) measurableSet_unitGroup fun x hx => by
    simp [show ‖x‖₊ = 1 from NNReal.eq hx], setLIntegral_one]
  exact this
theorem c0_pos : 0 < 1 - (qv v)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v))
theorem nu_mp : MeasurePreserving (·⁻¹) (nu v) (nu v) := ⟨measurable_inv, by
  ext s hs
  have := key (nu_inv (v := v)) nu_inv (measurable_one.indicator measurableSet_unitGroup) (measurable_one.indicator hs)
  rw [lintegral_indicator_one measurableSet_unitGroup, mulHaar_unitGroup_eq, ENNReal.mul_right_inj (by simpa using c0_pos) ENNReal.ofReal_ne_top,
    lintegral_indicator_one hs] at this
  rw [this, map_apply measurable_inv hs, ← lintegral_indicator_one (measurable_inv hs)]
  rfl⟩
theorem int_nu (f : Fv F v → ℂ) : ∫ x, f x ∂nu v = ∫ x, (‖x‖ : ℂ)⁻¹ * f x ∂localFieldHaar v := by
  rw [nu, integral_withDensity_eq_integral_smul measurable_nnnorm_inv]
  simp [NNReal.smul_def]
theorem integrable_mulHaar_iff (f : Fv F v → ℂ) : Integrable f (nu v) ↔ Integrable (fun x => (‖x‖ : ℂ)⁻¹ * f x) (localFieldHaar v) := by
  rw [nu, integrable_withDensity_iff_integrable_smul measurable_nnnorm_inv]
  simp [NNReal.smul_def]
theorem inv_aux (f : Fv F v → ℂ) : (fun x => (‖x‖ : ℂ)⁻¹ * (‖x‖ * f x)) =ᵐ[localFieldHaar v] f :=
  ae0.mono fun x hx => by simp [hx]
theorem int_inv (f : Fv F v → ℂ) : ∫ x, f x ∂localFieldHaar v = ∫ x, ((‖x‖ : ℂ) ^ 2)⁻¹ * f x⁻¹ ∂localFieldHaar v := by
  rw [← integral_congr_ae (inv_aux f), ← int_nu, ← nu_mp.integral_comp (MeasurableEquiv.inv _).measurableEmbedding, int_nu]
  simp [sq, mul_assoc]
theorem integrable_of_integrable_comp_inv {f : Fv F v → ℂ} (h : Integrable (fun x => ((‖x‖ : ℂ) ^ 2)⁻¹ * f x⁻¹) (localFieldHaar v)) :
    Integrable f (localFieldHaar v) := by
  rw [← integrable_congr (inv_aux f), ← integrable_mulHaar_iff, ← nu_mp.integrable_comp_emb (MeasurableEquiv.inv _).measurableEmbedding,
    integrable_mulHaar_iff]
  simpa [sq, mul_assoc] using h
theorem det_cont : Continuous fun g : GLv (Fin 1) v => g.val.det := Units.continuous_val.matrix_det
theorem eq_one_of_unitriangular_fin_one {u : GLv (Fin 1) v} (h : UniT u) : u = 1 := Units.ext (Matrix.ext fun i j => h i j (Subsingleton.elim i j).ge)
theorem mN1 : (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN 1 v).map (fun g => g.val.det) = (ENNReal.ofReal (1 - (qv v)⁻¹))⁻¹ • nu v := by
  have md := (det_cont (v := v)).measurable
  have : SFinite (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN 1 v) := by unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.mN; infer_instance
  have I : IsMulInvariantMeasure ((LocalHarmonicAnalysis.MirabolicRankinSelberg.mN 1 v).map fun g => g.val.det) := by
    refine ⟨(ae_map_iff md.aemeasurable (measurableSet_singleton 0).compl).2 (.of_forall fun g => g.det_ne_zero),
      fun a ha f hf => ?_⟩
    rw [lintegral_map (by fun_prop) md, lintegral_map hf md,
      ← LocalHarmonicAnalysis.MirabolicRankinSelberg.lintegral_mN_mul_right (f := fun g => f g.val.det) (hf.comp md) (fun u hu g => by rw [eq_one_of_unitriangular_fin_one hu, one_mul]) (dg fun _ => Units.mk0 a ha)]
    simp [dg, mul_comm]
  have U : ∫⁻ y, (NormOneUnitSet v).indicator 1 y ∂(LocalHarmonicAnalysis.MirabolicRankinSelberg.mN 1 v).map (fun g => g.val.det) = 1 := by
    rw [lintegral_map (measurable_one.indicator measurableSet_unitGroup) md, LocalHarmonicAnalysis.MirabolicRankinSelberg.lm (fun g => (NormOneUnitSet v).indicator 1 g.val.det) ((measurable_one.indicator measurableSet_unitGroup).comp md),
      tsum_eq_single 0]
    · rw [lintegral_congr (g := fun _ => 1) fun k : IntegralGLSubgroup v (Fin 1) => ?_]
      · simp [δnh]
      exact Set.indicator_of_mem (by simpa [tμ, dg, NormOneUnitSet] using (mem_integralGL_iff_norm_det.1 k.2).2) _
    · intro μ hμ
      rw [lintegral_congr (g := fun _ => 0) fun k => Set.indicator_of_notMem ?_ _]
      · simp
      have := (mem_integralGL_iff_norm_det.1 k.2).2
      simp only [NormOneUnitSet, Units.val_mul, det_mul, Set.mem_ofPred_eq, norm_mul, this, mul_one]
      simp only [tμ, dg, det_unique, diagonal_apply_eq, norm_unif_zpow]
      rw [zpow_eq_one_iff_right₀ (residueCard_pos₃ v).le (one_lt_residueCard₇ v).ne', neg_eq_zero]
      exact fun e => hμ (funext fun i => by rw [Subsingleton.elim i default, e]; rfl)
  ext s hs
  have := key nu_inv I (measurable_one.indicator hs) (measurable_one.indicator measurableSet_unitGroup)
  rw [U, mul_one, lintegral_indicator_one hs, lintegral_indicator_one hs,
    nu_mp.lintegral_comp (measurable_one.indicator measurableSet_unitGroup), lintegral_indicator_one measurableSet_unitGroup, mulHaar_unitGroup_eq] at this
  rw [Measure.smul_apply, this, smul_eq_mul, mul_comm, mul_assoc,
    ENNReal.mul_inv_cancel (by simpa using c0_pos) ENNReal.ofReal_ne_top, mul_one]
theorem integral_det_eq_integral_inv_norm_mul {f : Fv F v → ℂ} (m : Measurable f) (c : Continuous fun g : GLv (Fin 1) v => f g.val.det)
    (h : Integrable (fun x => (‖x‖ : ℂ)⁻¹ * f x) (localFieldHaar v)) :
    intN (fun g : GLv (Fin 1) v => f g.val.det) = ((1 - (qv v)⁻¹ : ℝ) : ℂ)⁻¹ * ∫ x, (‖x‖ : ℂ)⁻¹ * f x ∂localFieldHaar v := by
  have md := (det_cont (v := v)).measurable
  have : Integrable f ((LocalHarmonicAnalysis.MirabolicRankinSelberg.mN 1 v).map fun g => g.val.det) := by
    rw [mN1]; exact ((integrable_mulHaar_iff f).2 h).smul_measure (by simpa using c0_pos)
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ (f := fun g => f g.val.det) ((integrable_map_measure m.aestronglyMeasurable md.aemeasurable).1 this) c,
    ← integral_map md.aemeasurable m.aestronglyMeasurable, mN1, integral_smul_measure, int_nu,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal c0_pos.le, Complex.real_smul, Complex.ofReal_inv]
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
structure IsQuasiCharacter₃ (κ : Fv F v → ℂ) : Prop where
  mul : ∀ x y, κ (x * y) = κ x * κ y
  one : κ 1 = 1
  zero : κ 0 = 0
  loc : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ u, ‖u - 1‖ ≤ δ → κ u = 1
variable {κ φ : Fv F v → ℂ}
theorem IsQuasiCharacter₃.inv (h : IsQuasiCharacter₃ κ) (x) : κ x⁻¹ = (κ x)⁻¹ := by
  by_cases e : x = 0
  · simp [e, h.zero]
  · exact eq_inv_of_mul_eq_one_left (by rw [← h.mul, inv_mul_cancel₀ e, h.one])
theorem IsQuasiCharacter₃.ne (h : IsQuasiCharacter₃ κ) {x} (e : x ≠ 0) : κ x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := κ x⁻¹) (by rw [← h.mul, mul_inv_cancel₀ e, h.one])
theorem IsQuasiCharacter₃.near (h : IsQuasiCharacter₃ κ) : ∃ δ : ℝ, 0 < δ ∧ ∀ x a, x ≠ 0 → ‖a‖ ≤ δ * ‖x‖ → κ (x + a) = κ x := by
  obtain ⟨δ, d0, -, H⟩ := h.loc
  refine ⟨δ, d0, fun x a hx ha => ?_⟩
  rw [show x + a = x * (1 + a / x) by field_simp, h.mul, H (1 + a / x), mul_one]
  rwa [add_sub_cancel_left, norm_div, div_le_iff₀ (norm_pos_iff.2 hx)]
theorem IsQuasiCharacter₃.cont (h : IsQuasiCharacter₃ κ) {x} (hx : x ≠ 0) : ContinuousAt κ x := by
  obtain ⟨δ, d0, H⟩ := h.near
  refine (continuousAt_const (y := κ x)).congr ?_
  filter_upwards [Metric.closedBall_mem_nhds x (mul_pos d0 (norm_pos_iff.2 hx))] with y hy
  rw [← H x (y - x) hx (by simpa [dist_eq_norm] using hy), add_sub_cancel]
theorem IsQuasiCharacter₃.meas (h : IsQuasiCharacter₃ κ) : Measurable κ :=
  measurable_of_continuousOn_compl_singleton 0 fun _ hx => (h.cont hx).continuousWithinAt
theorem norm_one_of {u : Fv F v} (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by simpa using h.ne)
  simpa [h.le] using this
theorem IsQuasiCharacter₃.tw (h : IsQuasiCharacter₃ κ) (z : ℂ) : IsQuasiCharacter₃ fun x => κ x * (‖x‖ : ℂ) ^ z :=
  ⟨fun x y => by
    rw [h.mul, norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]; ring,
   by simp [h.one], by simp [h.zero], h.loc.imp fun δ ⟨a, b, c⟩ => ⟨a, b, fun u hu => by
    simp [c u hu, norm_one_of (hu.trans_lt b)]⟩⟩
theorem IsQuasiCharacter₃.inv' (h : IsQuasiCharacter₃ κ) : IsQuasiCharacter₃ fun x => (κ x)⁻¹ :=
  ⟨fun x y => by rw [h.mul, _root_.mul_inv], by simp [h.one], by simp [h.zero],
    h.loc.imp fun δ ⟨a, b, c⟩ => ⟨a, b, fun u hu => by simp [c u hu]⟩⟩
theorem IsQuasiCharacter₃.zpow (h : IsQuasiCharacter₃ κ) (x) (k : ℤ) (hx : x ≠ 0) : κ (x ^ k) = κ x ^ k := by
  induction k using Int.induction_on with
  | zero => simp [h.one]
  | succ k i => rw [zpow_add_one₀ hx, h.mul, i, zpow_add_one₀ (h.ne hx)]
  | pred k i => rw [zpow_sub_one₀ hx, h.mul, i, h.inv, zpow_sub_one₀ (h.ne hx)]
def BoundedOnBalls (κ : Fv F v → ℂ) : Prop := ∀ R : ℝ, ∃ C : ℝ, ∀ x, ‖x‖ ≤ R → ‖κ x‖ ≤ C
theorem IsQuasiCharacter₃.bb (h : IsQuasiCharacter₃ κ) (H : ‖κ (unif v).val‖ ≤ 1) : BoundedOnBalls κ := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Fv F v) 1).exists_bound_of_continuousOn (f := κ) fun x hx =>
    (h.cont (by rintro rfl; simp at hx)).continuousWithinAt
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (by simp))
  have B : ∀ x, ‖x‖ ≤ 1 → ‖κ x‖ ≤ C := fun x hx => by
    by_cases e : x = 0
    · simp [e, h.zero, C0]
    obtain ⟨k, u, hu, e'⟩ := exists_unif_zpow (Units.mk0 x e)
    have e2 : x = (unif v).val ^ k * u.val := by simpa using congrArg Units.val e'
    have k0 : 0 ≤ k := by
      rw [e2, norm_mul, hu, mul_one, ← Units.val_zpow_eq_zpow_val, norm_unif_zpow,
        zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)] at hx
      omega
    rw [e2, h.mul, h.zpow _ _ (Units.ne_zero _), norm_mul, norm_zpow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (zpow_le_one₀ (norm_pos_iff.2 (h.ne (Units.ne_zero _))) H k0)).trans
      (hC _ (by simpa using hu))
  intro R
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm (Fv F v) (max R 0)
  have a0 : 0 < ‖a‖ := (le_max_right _ _).trans_lt ha
  refine ⟨‖κ a‖ * C, fun x hx => ?_⟩
  rw [show x = a * (x / a) by field_simp [norm_pos_iff.1 a0], h.mul, norm_mul]
  gcongr
  exact B _ (by rw [norm_div, div_le_one a0]; exact hx.trans ((le_max_left _ _).trans ha.le))
theorem IsQuasiCharacter₃.eventually_boundedOnBalls_mul_norm_cpow (h : IsQuasiCharacter₃ κ) : ∀ᶠ s in LocalHarmonicAnalysis.MirabolicRankinSelberg.lR, BoundedOnBalls fun x => κ x * (‖x‖ : ℂ) ^ (s - 1) := by
  have t := (tendsto_rpow_atTop_of_base_gt_one _ (one_lt_residueCard₇ v)).comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  refine ((t.comp tendsto_comap).eventually_ge_atTop ‖κ (unif v).val‖).mono fun s hs => (h.tw _).bb ?_
  rw [norm_mul, norm_unif, Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.2 (residueCard_pos₃ v)), Real.inv_rpow (residueCard_pos₃ v).le,
    ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos (residueCard_pos₃ v) _)]
  simpa [sub_eq_add_neg] using hs
theorem integrable_of_bounded_of_bounded_support {f : Fv F v → ℂ} (m : Measurable f) (b : BoundedOnBalls f) {R : ℝ} (h : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable f (localFieldHaar v) := by
  obtain ⟨C, hC⟩ := b R
  refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall 0 R) fun x hx => ?_).1
    (Measure.integrableOn_of_bounded (M := C) (isCompact_closedBall _ _).measure_lt_top.ne m.aestronglyMeasurable
      ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun x hx => hC x (by simpa using hx)))
  simpa using not_lt.1 fun e => hx (h x e)
theorem boundedOnBalls_of_continuous {f : Fv F v → ℂ} (c : Continuous f) : BoundedOnBalls f := fun R =>
  ((isCompact_closedBall (0 : Fv F v) R).exists_bound_of_continuousOn c.continuousOn).imp fun _ h x hx => h x (by simpa using hx)
variable (ψ : AddChar (Fv F v) Circle)
def ee (x : Fv F v) : ℂ := ψ (x * 2⁻¹)
theorem addCharValue_add (x y) : ee ψ (x + y) = ee ψ x * ee ψ y := by simp [ee, add_mul, AddChar.map_add_eq_mul]
theorem addCharValue_ne_zero (x) : ee ψ x ≠ 0 := Circle.coe_ne_zero _
def u0 : Fv F v := Classical.epsilon fun u => ee ψ u ≠ 1
def FourierTransformAtOne (φ : Fv F v → ℂ) : ℂ := ∫ x, φ x * ee ψ x ∂localFieldHaar v
def LL (φ : Fv F v → ℂ) : ℂ := ((ee ψ (u0 ψ))⁻¹ - 1)⁻¹ * FourierTransformAtOne ψ fun x => φ (x + u0 ψ) - φ x
theorem fourierTransformAtOne_comp_add (φ : Fv F v → ℂ) (u) : FourierTransformAtOne ψ (fun x => φ (x + u)) = (ee ψ u)⁻¹ * FourierTransformAtOne ψ φ := by
  rw [FourierTransformAtOne, FourierTransformAtOne, ← integral_add_right_eq_self (fun x => φ x * ee ψ x) u, ← integral_const_mul]
  congr 1; funext x; rw [addCharValue_add]; field_simp [addCharValue_ne_zero ψ u]
theorem fourierFunctional_comp_add (φ : Fv F v → ℂ) (u) : LL ψ (fun x => φ (x + u)) = (ee ψ u)⁻¹ * LL ψ φ := by
  rw [LL, LL, mul_left_comm, ← fourierTransformAtOne_comp_add]
  simp only [add_right_comm _ u]
variable {ψ} (hc : Continuous ψ) (h1 : ψ ≠ 1)
include h1 in
theorem u0_ne : (ee ψ (u0 ψ))⁻¹ - 1 ≠ 0 := by
  have : ee ψ (u0 ψ) ≠ 1 := Classical.epsilon_spec (p := fun u => ee ψ u ≠ 1) (by
    by_contra! H
    exact h1 (AddChar.ext _ _ fun x => Circle.ext (by simpa [ee] using H (x * 2))))
  rwa [sub_ne_zero, Ne, inv_eq_one]
include hc
theorem continuous_addCharValue : Continuous (ee ψ) := continuous_subtype_val.comp (hc.comp (continuous_mul_const (2⁻¹ : Fv F v)))
theorem integrable_mul_ee (h : Integrable φ (localFieldHaar v)) : Integrable (fun x => φ x * ee ψ x) (localFieldHaar v) :=
  h.mul_bdd (c := 1) (continuous_addCharValue hc).aestronglyMeasurable (.of_forall fun _ => (Circle.norm_coe _).le)
theorem FF_sub_of_integrable {φ'} (h : Integrable φ (localFieldHaar v)) (h' : Integrable φ' (localFieldHaar v)) :
    FourierTransformAtOne ψ (fun x => φ x - φ' x) = FourierTransformAtOne ψ φ - FourierTransformAtOne ψ φ' := by
  simp only [FourierTransformAtOne, sub_mul]; exact integral_sub (integrable_mul_ee hc h) (integrable_mul_ee hc h')
include h1
theorem fourierFunctional_eq_fourierTransformAtOne (h : Integrable φ (localFieldHaar v)) : LL ψ φ = FourierTransformAtOne ψ φ := by
  rw [LL, FF_sub_of_integrable hc (h.comp_add_right _) h, fourierTransformAtOne_comp_add, ← sub_one_mul, inv_mul_cancel_left₀ (u0_ne h1)]
omit hc h1 in
theorem IsQuasiCharacter₃.far (h : IsQuasiCharacter₃ κ) (u) : ∃ R : ℝ, ‖u‖ ≤ R ∧ ∀ x, R < ‖x‖ → κ (x + u) = κ x := by
  obtain ⟨δ, d0, H⟩ := h.near
  refine ⟨max ‖u‖ (‖u‖ / δ), le_max_left _ _, fun x hx => H x u
    (norm_pos_iff.1 (((norm_nonneg _).trans (le_max_left _ _)).trans_lt hx)) ?_⟩
  have := ((le_max_right _ _).trans_lt hx).le
  rwa [div_le_iff₀' d0] at this
omit hc h1 in
theorem BoundedOnBalls.diff (b : BoundedOnBalls κ) (u) : BoundedOnBalls fun x => κ (x + u) - κ x := fun R =>
  let ⟨C, h⟩ := b (max R ‖u‖)
  ⟨C + C, fun x hx => (norm_sub_le _ _).trans (add_le_add
    (h _ (norm_add_le_of_le_local (hx.trans (le_max_left _ _)) (le_max_right _ _))) (h _ (hx.trans (le_max_left _ _))))⟩
theorem LL_eq_integral_ball (h : IsQuasiCharacter₃ κ) (b : BoundedOnBalls κ) {R₀ : ℝ} (a : ‖u0 ψ‖ ≤ R₀)
    (H : ∀ x, R₀ < ‖x‖ → κ (x + u0 ψ) = κ x) (R : ℝ) (hR : R₀ ≤ R) : LL ψ κ = ∫ x, (if ‖x‖ ≤ R then κ x else 0) * ee ψ x ∂localFieldHaar v := by
  refine Eq.trans ?_ (fourierFunctional_eq_fourierTransformAtOne hc h1 (integrable_of_bounded_of_bounded_support (R := R) (Measurable.ite (meas_ball R) h.meas measurable_const)
    (fun R' => (b R').imp fun C hC x hx => ?_) fun x hx => if_neg hx.not_ge))
  · unfold LL; congr 2; funext x; beta_reduce
    by_cases e : ‖x‖ ≤ R
    · rw [if_pos e, if_pos (norm_add_le_of_le_local e (a.trans hR))]
    · rw [if_neg e, if_neg fun e' => e (by simpa using norm_sub_le_of_le_local e' (a.trans hR)), H x (hR.trans_lt (not_le.1 e))]; simp
  · split_ifs
    · exact hC x hx
    · simpa using (norm_nonneg _).trans (hC x hx)
omit h1 in
theorem LL_convolution_eq_mul_FF (h : IsQuasiCharacter₃ κ) (b : BoundedOnBalls κ) (i : Integrable φ (localFieldHaar v)) {R : ℝ} (hR : ∀ x, R < ‖x‖ → φ x = 0) :
    LL ψ (fun y => ∫ r, κ r * φ (y - r) ∂localFieldHaar v) = LL ψ κ * FourierTransformAtOne ψ φ := by
  have e : ∀ y, ∫ r, κ r * φ (y - r) ∂localFieldHaar v = ∫ z, φ z * κ (y - z) ∂localFieldHaar v := fun y => by
    rw [← integral_sub_left_eq_self _ _ y]; simp [mul_comm]
  have I : ∀ y, Integrable (fun z => φ z * κ (y - z)) (localFieldHaar v) := fun y => by
    obtain ⟨C, hC⟩ := b (max R ‖y‖)
    refine (i.norm.mul_const C).mono' (i.1.mul (h.meas.comp (by fun_prop)).aestronglyMeasurable) (.of_forall fun z => ?_)
    by_cases c : R < ‖z‖
    · simp [hR z c]
    · rw [norm_mul]; gcongr
      exact hC _ (norm_sub_le_of_le_local (le_max_right _ _) ((not_lt.1 c).trans (le_max_left _ _)))
  obtain ⟨R₀, -, H⟩ := h.far (u0 ψ)
  have D : Integrable (fun x => κ (x + u0 ψ) - κ x) (localFieldHaar v) :=
    integrable_of_bounded_of_bounded_support ((h.meas.comp (by fun_prop)).sub h.meas) (b.diff _) fun x hx => sub_eq_zero.2 (H x hx)
  have := integral_convolution (ContinuousLinearMap.mul ℝ ℂ) (μ := localFieldHaar v) (integrable_mul_ee hc i) (integrable_mul_ee hc D)
  simp only [LL, FourierTransformAtOne, e, mul_assoc]
  rw [mul_comm (∫ _, _ ∂_), ← ContinuousLinearMap.mul_apply' ℝ ℂ (∫ _, _ ∂_), ← this]
  congr 2; funext y
  rw [← integral_sub (I _) (I _), ← integral_mul_const, convolution_def]
  congr 1; funext z
  have := addCharValue_add ψ z (y - z)
  rw [add_sub_cancel] at this
  rw [ContinuousLinearMap.mul_apply', this, add_sub_right_comm]; ring
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
abbrev G2 (v : Pl F) := Sp 1 (Fv F v)
def ga (g : G2 v) := g.val (.inl 0) (.inl 0)
def gb (g : G2 v) := g.val (.inl 0) (.inr 0)
def gc (g : G2 v) := g.val (.inr 0) (.inl 0)
def gd (g : G2 v) := g.val (.inr 0) (.inr 0)
theorem forall_fin_one_sum_fin_one {p : Fin 1 ⊕ Fin 1 → Prop} : (∀ a, p a) ↔ p (.inl 0) ∧ p (.inr 0) := by
  simp [Sum.forall, Fin.forall_fin_one]
theorem ext_of_four_entries_eq {g h : G2 v} (a : ga g = ga h) (b : gb g = gb h) (c : gc g = gc h) (d : gd g = gd h) : g = h :=
  Subtype.ext (Matrix.ext (forall_fin_one_sum_fin_one.2 ⟨forall_fin_one_sum_fin_one.2 ⟨a, b⟩, forall_fin_one_sum_fin_one.2 ⟨c, d⟩⟩))
def mk (a b c d : Fv F v) (h : a * d - b * c = 1) : G2 v :=
  ⟨fromBlocks (of fun _ _ => a) (of fun _ _ => b) (of fun _ _ => c) (of fun _ _ => d), by
    rw [SymplecticGroup.mem_iff]
    refine Matrix.ext (forall_fin_one_sum_fin_one.2 ⟨forall_fin_one_sum_fin_one.2 ⟨?_, ?_⟩, forall_fin_one_sum_fin_one.2 ⟨?_, ?_⟩⟩) <;>
      simp [Matrix.J, mul_apply, Fintype.sum_sum_type] <;> grind⟩
@[simp] theorem upperLeft_mk (a b c d : Fv F v) (h) : ga (mk a b c d h) = a := rfl
@[simp] theorem upperRight_mk (a b c d : Fv F v) (h) : gb (mk a b c d h) = b := rfl
@[simp] theorem gc_mk (a b c d : Fv F v) (h) : gc (mk a b c d h) = c := rfl
@[simp] theorem lowerRight_mk (a b c d : Fv F v) (h) : gd (mk a b c d h) = d := rfl
@[simp] theorem upperLeft_mul (g h : G2 v) : ga (g * h) = ga g * ga h + gb g * gc h := by simp [ga, gb, gc, mul_apply]
@[simp] theorem gb_mul_eq (g h : G2 v) : gb (g * h) = ga g * gb h + gb g * gd h := by simp [ga, gb, gd, mul_apply]
@[simp] theorem gc_mul (g h : G2 v) : gc (g * h) = gc g * ga h + gd g * gc h := by simp [ga, gd, gc, mul_apply]
@[simp] theorem lowerRight_mul₂ (g h : G2 v) : gd (g * h) = gc g * gb h + gd g * gd h := by simp [gd, gb, gc, mul_apply]
@[simp] theorem upperLeft_one : ga (1 : G2 v) = 1 := rfl
@[simp] theorem upperRight_one : gb (1 : G2 v) = 0 := rfl
@[simp] theorem gc_one : gc (1 : G2 v) = 0 := rfl
@[simp] theorem lowerRight_one : gd (1 : G2 v) = 1 := rfl
theorem gdet (g : G2 v) : ga g * gd g - gb g * gc g = 1 := by
  have := congrFun (congrFun (SymplecticGroup.mem_iff.1 g.2) (.inr 0)) (.inl 0)
  simp [Matrix.J, mul_apply, Fintype.sum_sum_type] at this
  unfold ga gb gc gd; grind
theorem ginv (g : G2 v) : g⁻¹ = mk (gd g) (-gb g) (-gc g) (ga g) (by have := gdet g; grind) :=
  inv_eq_of_mul_eq_one_right (by have := gdet g; apply ext_of_four_entries_eq <;> simp <;> grind)
@[simp] theorem upperLeft_inv (g : G2 v) : ga g⁻¹ = gd g := by rw [ginv]; rfl
@[simp] theorem gb_inv_eq_neg (g : G2 v) : gb g⁻¹ = -gb g := by rw [ginv]; rfl
@[simp] theorem gc_inv (g : G2 v) : gc g⁻¹ = -gc g := by rw [ginv]; rfl
@[simp] theorem lowerRight_inv (g : G2 v) : gd g⁻¹ = ga g := by rw [ginv]; rfl
def nn (x : Fv F v) : G2 v := mk 1 x 0 1 (by simp)
def ll (x : Fv F v) : G2 v := mk 1 0 x 1 (by simp)
def mm (t : Fv F v) (h : t ≠ 0) : G2 v := mk t 0 0 t⁻¹ (by simp [h])
theorem nn_add (x y : Fv F v) : nn (x + y) = nn x * nn y := by apply ext_of_four_entries_eq <;> simp [nn, add_comm]
theorem cont_mk {X : Type} [TopologicalSpace X] {a b c d : X → Fv F v} {h : ∀ x, a x * d x - b x * c x = 1} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) : Continuous fun x => mk (a x) (b x) (c x) (d x) (h x) :=
  Continuous.subtype_mk (continuous_matrix (forall_fin_one_sum_fin_one.2 ⟨forall_fin_one_sum_fin_one.2 ⟨ha, hb⟩, forall_fin_one_sum_fin_one.2 ⟨hc, hd⟩⟩)) _
theorem nn_cont : Continuous (nn (v := v)) := cont_mk continuous_const continuous_id continuous_const continuous_const
theorem continuous_ll : Continuous (ll (v := v)) := cont_mk continuous_const continuous_const continuous_id continuous_const
theorem ent_cont (a b) : Continuous fun g : G2 v => g.val a b := continuous_subtype_val.matrix_elem a b
theorem rad_iff {wt : Fin 1 ⊕ Fin 1 → ℤ} {g : G2 v} (h : wt (.inr 0) < wt (.inl 0)) :
    g ∈ unipotentRadicalSp wt (Fv F v) ↔ g = nn (gb g) := by
  rw [mem_unipotentRadicalSp, Rad, forall_fin_one_sum_fin_one, forall_fin_one_sum_fin_one, forall_fin_one_sum_fin_one]
  simp only [le_refl, h.le, h.not_ge, true_imp_iff, false_imp_iff, and_true]
  exact ⟨fun ⟨a, c, d⟩ => ext_of_four_entries_eq a rfl c d, fun e => by rw [e]; exact ⟨rfl, rfl, rfl⟩⟩
theorem rad_iff' {wt : Fin 1 ⊕ Fin 1 → ℤ} {g : G2 v} (h : wt (.inl 0) < wt (.inr 0)) :
    g ∈ unipotentRadicalSp wt (Fv F v) ↔ g = ll (gc g) := by
  rw [mem_unipotentRadicalSp, Rad, forall_fin_one_sum_fin_one, forall_fin_one_sum_fin_one, forall_fin_one_sum_fin_one]
  simp only [le_refl, h.le, h.not_ge, true_imp_iff, false_imp_iff, true_and]
  exact ⟨fun ⟨⟨a, c⟩, d⟩ => ext_of_four_entries_eq a c rfl d, fun e => by rw [e]; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
theorem mem_unipotent_iff_eq_upperUnipotent {g : G2 v} : g ∈ MaximalParabolicRadical₂ v 1 0 ↔ g = nn (gb g) := rad_iff (by decide)
theorem mem_NQ' {g : G2 v} : g ∈ localUnipotentRadicalSp (n := 1 + 0) v (-maximalParabolicCocharacter 1 0) ↔ g = ll (gc g) := rad_iff' (by decide)
theorem mem_unipotentRadicalSp_iff_eq_upperUnipotent {g : G2 v} : g ∈ unipotentRadicalSp (wtB 1) (Fv F v) ↔ g = nn (gb g) := rad_iff (by decide)
theorem upperUnipotent_mem_unipotent (x : Fv F v) : nn x ∈ MaximalParabolicRadical₂ v 1 0 := mem_unipotent_iff_eq_upperUnipotent.2 rfl
theorem mem_levi_iff_offDiagonal_eq_zero {g : G2 v} : g ∈ MaximalParabolicLevi v 1 0 ↔ gb g = 0 ∧ gc g = 0 := by
  refine G1.mem_leviSp.trans (forall_fin_one_sum_fin_one.trans (and_congr (forall_fin_one_sum_fin_one.trans ?_) (forall_fin_one_sum_fin_one.trans ?_))) <;>
    simp [show wtL (maximalParabolicCocharacter 1 0) (.inl 0) = 1 from rfl, show wtL (maximalParabolicCocharacter 1 0) (.inr 0) = -1 from rfl, gb, gc]
theorem mem_parabolicSp_rank_one {g : G2 v} : g ∈ parabolicSp (n := 1 + 0) v (maximalParabolicCocharacter 1 0) ↔ gc g = 0 := by
  refine G1.mem_parabolicSp.trans (forall_fin_one_sum_fin_one.trans ((and_congr forall_fin_one_sum_fin_one forall_fin_one_sum_fin_one).trans ?_))
  simp [show wtL (maximalParabolicCocharacter 1 0) (.inl 0) = 1 from rfl, show wtL (maximalParabolicCocharacter 1 0) (.inr 0) = -1 from rfl, gc]
theorem argN_eq_upperRight_mul_half (g : G2 v) : genericCharacterArg 2⁻¹ g = gb g * 2⁻¹ := by
  simp [genericCharacterArg, supA, eA, vecMul, dotProduct, gb, toBlocks₁₂]
def ww (v : Pl F) : G2 v := (w0 v 1 0)⁻¹
theorem ww_antidiagonal : ga (ww v) = 0 ∧ gd (ww v) = 0 := by
  have := Classical.epsilon_spec (p := fun w : G2 v =>
    (∀ u ∈ MaximalParabolicRadical₂ v 1 0, w⁻¹ * u * w ∈ localUnipotentRadicalSp (n := 1 + 0) v (-maximalParabolicCocharacter 1 0)) ∧
    (∀ u ∈ localUnipotentRadicalSp (n := 1 + 0) v (-maximalParabolicCocharacter 1 0), w⁻¹ * u * w ∈ MaximalParabolicRadical₂ v 1 0) ∧
    ∀ u ∈ unipotentRadicalSp (wtB (1 + 0)) (Fv F v), u ∈ MaximalParabolicLevi v 1 0 →
      w⁻¹ * u * w ∈ unipotentRadicalSp (wtB (1 + 0)) (Fv F v) ∧ genericCharacterArg 2⁻¹ (w⁻¹ * u * w) = genericCharacterArg 2⁻¹ u)
    ⟨mk 0 1 (-1) 0 (by simp), fun u hu => by
      rw [mem_unipotent_iff_eq_upperUnipotent.1 hu]; exact mem_NQ'.2 (by apply ext_of_four_entries_eq <;> simp [nn, ll]), fun u hu => by
      rw [mem_NQ'.1 hu]; exact mem_unipotent_iff_eq_upperUnipotent.2 (by apply ext_of_four_entries_eq <;> simp [nn, ll]), fun u hu hm => by
      obtain rfl : u = 1 := by rw [mem_unipotentRadicalSp_iff_eq_upperUnipotent.1 hu, (mem_levi_iff_offDiagonal_eq_zero.1 hm).1]; apply ext_of_four_entries_eq <;> rfl
      rw [mul_one, inv_mul_cancel]; exact ⟨one_mem _, rfl⟩⟩
  have a := congrArg gb (mem_NQ'.1 (this.1 _ (upperUnipotent_mem_unipotent 1)))
  have d := congrArg gc (mem_unipotent_iff_eq_upperUnipotent.1 (this.2.1 (ll 1) (mem_NQ'.2 rfl)))
  have K : ∀ w : G2 v, gb (w⁻¹ * nn 1 * w) = 0 → gc (w⁻¹ * ll 1 * w) = 0 → ga w⁻¹ = 0 ∧ gd w⁻¹ = 0 := fun w a d => by
    simp [nn, ll] at a d ⊢
    constructor <;> grind
  exact K _ a d
theorem gb_ww_mul_gc_ww : gb (ww v) * gc (ww v) = -1 := by have := gdet (ww v); rw [ww_antidiagonal.1] at this; grind
theorem gc_ww_ne_zero : gc (ww v) ≠ 0 := fun e => by simpa [e] using gb_ww_mul_gc_ww (v := v)
def nE : Fv F v ≃ₜ MaximalParabolicRadical₂ v 1 0 where
  toFun x := ⟨nn x, upperUnipotent_mem_unipotent x⟩
  invFun u := gb u.1
  left_inv _ := rfl
  right_inv u := Subtype.ext (mem_unipotent_iff_eq_upperUnipotent.1 u.2).symm
  continuous_toFun := nn_cont.subtype_mk _
  continuous_invFun := (ent_cont _ _).comp continuous_subtype_val
theorem unipotentMeasure_eq_map_vol1 : dN v 1 0 = (localFieldHaar v).map nE := by
  have m := (nE (v := v)).continuous.measurable
  have : ((localFieldHaar v).map nE).IsMulLeftInvariant := ⟨fun u => by
    obtain ⟨x, rfl⟩ := nE.surjective u
    rw [map_map (measurable_const_mul _) m, show (fun u => nE x * u) ∘ nE = nE ∘ (x + ·) from
      funext fun y => Subtype.ext (nn_add x y).symm, ← map_map m (measurable_const_add _), map_add_left_eq_self]⟩
  have := IsFiniteMeasureOnCompacts.map (localFieldHaar v) nE
  have := nE.continuous.isOpenPosMeasure_map (μ := localFieldHaar v) nE.surjective
  have : ((localFieldHaar v).map nE).IsHaarMeasure := {}
  refine (eq_normalizedHaar_of_measure_eq_one _ ?_).symm
  rw [show (localFieldHaar v).map nE = (localFieldHaar v).map nE.toMeasurableEquiv from rfl, MeasurableEquiv.map_apply, ← localVolume_unitBall (v := v)]
  congr 1; ext x
  refine mem_integralSp_iff.trans ⟨fun h => h (.inl 0) (.inr 0), fun h => forall_fin_one_sum_fin_one.2 ⟨forall_fin_one_sum_fin_one.2 ⟨norm_one.le, h⟩, forall_fin_one_sum_fin_one.2 ⟨?_, norm_one.le⟩⟩⟩
  exact norm_zero.le.trans zero_le_one
theorem integral_unipotentMeasure_eq (f : MaximalParabolicRadical₂ v 1 0 → ℂ) : ∫ u, f u ∂dN v 1 0 = ∫ x, f ⟨nn x, upperUnipotent_mem_unipotent x⟩ ∂localFieldHaar v := by
  rw [unipotentMeasure_eq_map_vol1]; exact integral_map_equiv nE.toMeasurableEquiv f
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {κ : Fv F v → ℂ} {f : G2 v → ℂ} {ψ : AddChar (Fv F v) Circle}
def PS (κ : Fv F v → ℂ) : Submodule ℂ (G2 v → ℂ) where
  carrier := {f | FSmooth f ∧ ∀ g g' t, t ≠ 0 → gc g' = t * gc g → gd g' = t * gd g → f g = κ t * f g'}
  zero_mem' := ⟨FSmooth.zero, fun _ _ _ _ _ _ => by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun g g' t x y z => by
    simp only [Pi.add_apply, a.2 g g' t x y z, b.2 g g' t x y z, mul_add]⟩
  smul_mem' c _ a := ⟨a.1.smul c, fun g g' t x y z => by
    simp only [Pi.smul_apply, a.2 g g' t x y z, smul_eq_mul, mul_left_comm]⟩
theorem ps_of (s : FSmooth f) (n : ∀ x g, f (nn x * g) = f g) (m : ∀ t h g, f (mm t h * g) = κ t * f g) : f ∈ PS κ :=
  ⟨s, fun g g' t x y z => by
    rw [← m t x, ← n (gb (g * g'⁻¹) * t) (_ * _), ← mul_assoc]
    refine congrArg f (mul_inv_eq_iff_eq_mul.1 ?_)
    have := gdet g'
    have := gdet g
    apply ext_of_four_entries_eq <;> simp [nn, mm, y, z, x] <;> grind⟩
theorem rightTranslate_mem_principalSeries (h : f ∈ PS κ) (x) : rt x f ∈ PS κ := ⟨h.1.rt x, fun g g' t a b c =>
  h.2 _ _ t a (by simp [b, c]; ring) (by simp [b, c]; ring)⟩
def ph (f : G2 v → ℂ) (x : Fv F v) : ℂ := f (ww v * nn x)
theorem bigCellFunction_rightTranslate (u) : ph (rt (nn u) f) = fun x => ph f (x + u) := funext fun x => by simp [ph, nn_add, mul_assoc]
theorem continuous_bigCellFunction (h : f ∈ PS κ) : Continuous (ph f) :=
  h.1.isLocallyConstant.continuous.comp (continuous_const.mul nn_cont)
@[simp] theorem lowerLeft_weyl_mul_upperUnipotent (x : Fv F v) : gc (ww v * nn x) = gc (ww v) := by simp [nn, ww_antidiagonal]
@[simp] theorem lowerRight_weyl_mul_upperUnipotent (x : Fv F v) : gd (ww v * nn x) = gc (ww v) * x := by simp [nn, ww_antidiagonal]
theorem ph_eq_of_norm_large (h : f ∈ PS κ) : ∃ R : ℝ, 0 < R ∧ ∀ x, R < ‖x‖ → ph f x = κ (gc (ww v) * x)⁻¹ * f 1 := by
  have : ∀ᶠ y in 𝓝 (0 : Fv F v), f (ll y) = f 1 := by
    have := (IsLocallyConstant.iff_eventually_eq _).1 (h.1.isLocallyConstant.comp_continuous continuous_ll) 0
    rwa [Function.comp_apply, show ll (0 : Fv F v) = 1 by apply ext_of_four_entries_eq <;> rfl] at this
  obtain ⟨ε, e0, H⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨ε⁻¹, inv_pos.2 e0, fun x hx => ?_⟩
  have x0 : 0 < ‖x‖ := (inv_pos.2 e0).trans hx
  have := norm_pos_iff.1 x0
  have c := gc_ww_ne_zero (v := v)
  rw [← H (y := x⁻¹) (by simpa using inv_lt_of_inv_lt₀ e0 hx)]
  exact h.2 _ _ _ (by simp [*]) (by rw [lowerLeft_weyl_mul_upperUnipotent]; simp [ll, *]) (by rw [lowerRight_weyl_mul_upperUnipotent]; simp [ll]; field_simp)
theorem exists_bigCellFunction_eq_zero_outside_ball (h : f ∈ PS κ) (h1 : f 1 = 0) : ∃ R : ℝ, ∀ x, R < ‖x‖ → ph f x = 0 :=
  (ph_eq_of_norm_large h).imp fun R H x hx => by rw [H.2 x hx, h1, mul_zero]
theorem integrable_bigCellFunction (h : f ∈ PS κ) {R} (H : ∀ x, R < ‖x‖ → ph f x = 0) : Integrable (ph f) (localFieldHaar v) :=
  integrable_of_bounded_of_bounded_support (continuous_bigCellFunction h).measurable (boundedOnBalls_of_continuous (continuous_bigCellFunction h)) H
theorem dif (q : IsQuasiCharacter₃ κ) (h : f ∈ PS κ) (u) : rt (nn u) f - f ∈ PS κ ∧ (rt (nn u) f - f) 1 = 0 :=
  ⟨sub_mem (rightTranslate_mem_principalSeries h _) h, sub_eq_zero.2 (by
    rw [rightTranslate_apply₂, one_mul, h.2 (nn u) 1 1 one_ne_zero (by simp [nn]) (by simp [nn]), q.one, one_mul])⟩
theorem ph_rt_nn_sub (u) : ph (rt (nn u) f - f) = fun x => ph f (x + u) - ph f x := by
  funext x; rw [← congrFun (bigCellFunction_rightTranslate u) x]; rfl
theorem wf_iff {Λ : (G2 v → ℂ) →ₗ[ℂ] ℂ} : IsWF (m := 1) (n := 0) ψ (PS κ) Λ ↔ ∀ f ∈ PS κ,
    (∀ x, Λ (rt (nn x) f) = (ee ψ x)⁻¹ * Λ f) ∧ ((∃ R : ℝ, ∀ x, R < ‖x‖ → ph f x = 0) ∧ f 1 = 0 ∨
      (∃ C : Set (MaximalParabolicRadical₂ v 1 0), IsCompact C ∧ ∀ g : G2 v, f g ≠ 0 → ∃ p ∈ parabolicSp (n := 1 + 0) v (maximalParabolicCocharacter 1 0), ∃ u ∈ C,
        g = p * ww v * u.1) → Λ f = FourierTransformAtOne ψ (ph f)) := by
  refine forall₂_congr fun f hf => and_congr ⟨fun h x => (h _ (mem_unipotentRadicalSp_iff_eq_upperUnipotent.2 rfl)).trans (by rw [argN_eq_upperRight_mul_half]; rfl),
    fun h u hu => by rw [mem_unipotentRadicalSp_iff_eq_upperUnipotent.1 hu, argN_eq_upperRight_mul_half]; exact h _⟩ ?_
  have e : ∫ u, f ((w0 v 1 0)⁻¹ * u.1) * (ψ (genericCharacterArg 2⁻¹ u.1) : ℂ) ∂dN v 1 0 = FourierTransformAtOne ψ (ph f) := by
    rw [integral_unipotentMeasure_eq]; simp only [argN_eq_upperRight_mul_half]; rfl
  refine ⟨fun h H => (h (H.elim (fun ⟨⟨R, a⟩, b⟩ => ⟨nE '' Metric.closedBall 0 R,
    (isCompact_closedBall _ _).image nE.continuous, fun g hg => ?_⟩) id)).trans e, fun h H => (h (.inr H)).trans e.symm⟩
  have c := gc_ww_ne_zero (v := v)
  have c0 : gc g ≠ 0 := fun c0 => hg (by
    have := gdet g
    have d : gd g ≠ 0 := fun d => by simp [c0, d] at this
    rw [hf.2 g 1 (gd g)⁻¹ (inv_ne_zero d) (by simp [c0]) (by simp [d]), b, mul_zero])
  refine ⟨g * (ww v * nn (gd g / gc g))⁻¹, mem_parabolicSp_rank_one.2 ?_, _, ⟨gd g / gc g, ?_, rfl⟩, ?_⟩
  · rw [gc_mul, upperLeft_inv, gc_inv, lowerLeft_weyl_mul_upperUnipotent, lowerRight_weyl_mul_upperUnipotent]; field_simp; ring
  · rw [mem_closedBall_zero_iff]
    refine not_lt.1 fun l => hg ?_
    rw [hf.2 g (ww v * nn (gd g / gc g)) (gc (ww v) / gc g) (div_ne_zero c c0) (by rw [lowerLeft_weyl_mul_upperUnipotent]; field_simp)
      (by rw [lowerRight_weyl_mul_upperUnipotent]; field_simp)]
    exact mul_eq_zero_of_right _ (a _ l)
  · exact ((mul_assoc _ _ _).trans (inv_mul_cancel_right _ _)).symm
variable (hc : Continuous ψ) (h1 : ψ ≠ 1)
include h1 in
theorem wf_uniq (q : IsQuasiCharacter₃ κ) {Λ : (G2 v → ℂ) →ₗ[ℂ] ℂ} (L : IsWF (m := 1) (n := 0) ψ (PS κ) Λ) (h : f ∈ PS κ) :
    Λ f = LL ψ (ph f) := by
  obtain ⟨a, b⟩ := dif q h (u0 ψ)
  have := (wf_iff.1 L _ a).2 (.inl ⟨exists_bigCellFunction_eq_zero_outside_ball a b, b⟩)
  rw [map_sub, (wf_iff.1 L _ h).1, ph_rt_nn_sub, ← sub_one_mul] at this
  rw [LL, ← this, inv_mul_cancel_left₀ (u0_ne h1)]
include hc h1
theorem wf_ex (q : IsQuasiCharacter₃ κ) : ∃ Λ : (G2 v → ℂ) →ₗ[ℂ] ℂ, IsWF (m := 1) (n := 0) ψ (PS κ) Λ := by
  have I : ∀ f ∈ PS κ, Integrable (fun x => (ph f (x + u0 ψ) - ph f x) * ee ψ x) (localFieldHaar v) := fun f h => by
    obtain ⟨a, b⟩ := dif q h (u0 ψ)
    obtain ⟨R, H⟩ := exists_bigCellFunction_eq_zero_outside_ball a b
    exact integrable_mul_ee hc (ph_rt_nn_sub (u0 ψ) ▸ integrable_bigCellFunction a H)
  let L : PS κ →ₗ[ℂ] ℂ :=
    { toFun := fun f => LL ψ (ph f.1)
      map_add' := fun f g => by
        simp only [LL, FourierTransformAtOne]
        rw [← mul_add, ← integral_add (I _ f.2) (I _ g.2)]
        congr 2; funext x; simp only [ph, Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c f => by
        simp only [LL, FourierTransformAtOne, RingHom.id_apply, smul_eq_mul]
        rw [mul_left_comm, ← integral_const_mul c]
        congr 2; funext x; simp only [ph, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
  obtain ⟨Λ, hΛ⟩ := L.exists_extend
  have e : ∀ f ∈ PS κ, Λ f = LL ψ (ph f) := fun f h => LinearMap.congr_fun hΛ ⟨f, h⟩
  refine ⟨Λ, wf_iff.2 fun f h => ⟨fun x => by rw [e _ (rightTranslate_mem_principalSeries h _), e _ h, bigCellFunction_rightTranslate, fourierFunctional_comp_add], fun H => ?_⟩⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x, R < ‖x‖ → ph f x = 0 := by
    rcases H with H | ⟨C, hC, H⟩
    · exact H.1
    obtain ⟨R, hR⟩ := (hC.image nE.symm.continuous).isBounded.exists_norm_le
    refine ⟨R, fun x hx => by_contra fun n => hx.not_ge (hR x ?_)⟩
    obtain ⟨p, hp, u, hu, e⟩ := H _ n
    refine ⟨u, hu, ?_⟩
    have c := congrArg gc e
    have d := congrArg gd e
    rw [mul_assoc, mem_unipotent_iff_eq_upperUnipotent.1 u.2] at c d
    simp only [gc_mul p, lowerRight_mul₂ p, lowerLeft_weyl_mul_upperUnipotent, lowerRight_weyl_mul_upperUnipotent, mem_parabolicSp_rank_one.1 hp, zero_mul, zero_add] at c d
    rw [lowerLeft_weyl_mul_upperUnipotent] at c
    rw [lowerRight_weyl_mul_upperUnipotent, ← mul_assoc, ← c] at d
    exact (mul_left_cancel₀ gc_ww_ne_zero d).symm
  rw [e _ h, fourierFunctional_eq_fourierTransformAtOne hc h1 (integrable_bigCellFunction h hR)]
theorem ex_ne (q : IsQuasiCharacter₃ κ) : ∃ f ∈ PS κ, LL ψ (ph f) ≠ 0 := by
  obtain ⟨δ, d0, d1, H⟩ := q.loc
  obtain ⟨η, η0, T⟩ := char_triv' ψ hc
  have t2 : 0 < ‖(2⁻¹ : Fv F v)‖ := norm_pos_iff.2 (inv_ne_zero two_ne_zero)
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ε * ‖(2⁻¹ : Fv F v)‖ ≤ η :=
    ⟨min δ (η / ‖(2⁻¹ : Fv F v)‖), lt_min d0 (by positivity), min_le_left _ _,
      (le_div_iff₀ t2).1 (min_le_right _ _)⟩
  let P : G2 v → Prop := fun g => ‖gd g‖ ≤ ε * ‖gc g‖
  let J : G2 v → Prop := fun j => ‖ga j - 1‖ ≤ ε ∧ ‖gb j‖ ≤ ε ∧ ‖gc j‖ ≤ ε ∧ ‖gd j - 1‖ ≤ ε
  have c := gc_ww_ne_zero (v := v)
  have K : ∀ g j, J j → P g → P (g * j) ∧ κ (gc (ww v) / gc (g * j)) = κ (gc (ww v) / gc g) := by
    intro g j ⟨a, b, c', d⟩ p
    have c0 : gc g ≠ 0 := fun c0 => by
      have := gdet g
      simp [P, c0] at p; simp [c0, p] at this
    have n0 := norm_pos_iff.2 c0
    have u : ‖ga j + gd g / gc g * gc j - 1‖ ≤ δ := by
      rw [add_sub_right_comm]
      refine norm_add_le_of_le_local (a.trans e1) ?_
      rw [norm_mul, norm_div]
      exact (mul_le_of_le_one_left (norm_nonneg _) (((div_le_iff₀ n0).2 p).trans (e1.trans d1.le))).trans (c'.trans e1)
    have e : gc (g * j) = gc g * (ga j + gd g / gc g * gc j) := by rw [gc_mul]; field_simp
    refine ⟨?_, by rw [e, div_mul_eq_div_div, div_eq_mul_inv, q.mul, q.inv, H _ u]; simp⟩
    show ‖_‖ ≤ _
    rw [e, norm_mul, norm_one_of (u.trans_lt d1), mul_one, lowerRight_mul₂]
    refine norm_add_le_of_le_local (by rw [norm_mul, mul_comm]; gcongr) ?_
    rwa [norm_mul, norm_one_of ((d.trans e1).trans_lt d1), mul_one]
  let f : G2 v → ℂ := fun g => if P g then κ (gc (ww v) / gc g) else 0
  have b : ∀ {φ : G2 v → Fv F v}, Continuous φ → φ 1 = 0 → ∀ᶠ j in 𝓝 1, ‖φ j‖ ≤ ε := fun c e =>
    (c.norm.tendsto' 1 0 (by simp [e])).eventually (ge_mem_nhds e0)
  have pf : ph f = (Metric.closedBall (0 : Fv F v) ε).indicator fun _ => 1 := funext fun x => by
    simp only [ph, f, P, lowerLeft_weyl_mul_upperUnipotent, lowerRight_weyl_mul_upperUnipotent, norm_mul, div_self c, q.one, Set.indicator, mem_closedBall_zero_iff,
      mul_comm ε, mul_le_mul_iff_right₀ (norm_pos_iff.2 c)]
  have hf : f ∈ PS κ := ⟨smooth_of_eventually_rightTranslate_eq ?_, fun g g' t t0 x y => ?_⟩
  · refine ⟨f, hf, ?_⟩
    rw [fourierFunctional_eq_fourierTransformAtOne hc h1 (integrable_bigCellFunction hf (R := ε) fun x hx => by simp [pf, hx]), FourierTransformAtOne, pf,
      integral_congr_ae (g := (Metric.closedBall (0 : Fv F v) ε).indicator fun _ => 1) (.of_forall fun x => ?_),
      integral_indicator_const _ Metric.isClosed_closedBall.measurableSet]
    · simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, (isCompact_closedBall (0 : Fv F v) ε).measure_lt_top.ne]
        using (Metric.measure_closedBall_pos (localFieldHaar v) 0 e0).ne'
    · by_cases h : ‖x‖ ≤ ε
      · have : ψ (x * 2⁻¹) = 1 := T _ (by rw [norm_mul]; exact le_trans (by gcongr) e2)
        simp [h, ee, this]
      · simp [h]
  · filter_upwards [b ((ent_cont (.inl 0) (.inl 0)).sub continuous_const) (sub_self 1), b (ent_cont (.inl 0) (.inr 0)) rfl,
      b (ent_cont (.inr 0) (.inl 0)) rfl, b ((ent_cont (.inr 0) (.inr 0)).sub continuous_const) (sub_self 1)] with j a b c d
    funext g
    have j1 : J j := ⟨a, b, c, d⟩
    by_cases p : P g
    · simp only [rightTranslate_apply₂, f, if_pos p, if_pos (K g j j1 p).1, (K g j j1 p).2]
    · simp only [rightTranslate_apply₂, f, if_neg p]
      exact if_neg fun p' => p (by
        simpa only [mul_inv_cancel_right] using (K _ j⁻¹ (by simpa [J] using ⟨j1.2.2.2, j1.2.1, j1.2.2.1, j1.1⟩) p').1)
  · have : P g' ↔ P g := by
      simp only [P, x, y, norm_mul, mul_left_comm ε, mul_le_mul_iff_right₀ (norm_pos_iff.2 t0)]
    simp only [f, this]
    split_ifs
    · rw [← q.mul, x]; congr 1; rw [mul_div_assoc', mul_div_mul_left _ _ t0]
    · simp
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {κ : Fv F v → ℂ} {f : G2 v → ℂ} {ψ : AddChar (Fv F v) Circle}
def up (κ : Fv F v → ℂ) (x : Fv F v) : ℂ := κ x * (‖x‖ : ℂ) ^ 2
theorem IsQuasiCharacter₃.up (q : IsQuasiCharacter₃ κ) : IsQuasiCharacter₃ (up κ) := by
  have := q.tw 2
  simp only [Complex.cpow_two] at this
  exact this
def AA (f : G2 v → ℂ) (g : G2 v) : ℂ := ∫ x, f (ww v * nn x * g) ∂localFieldHaar v
theorem intw_eq_rank_one (f : G2 v → ℂ) : intertwiningIntegral (m := 1) (n := 0) f = AA f := funext fun _ => integral_unipotentMeasure_eq _
theorem AA_rt_comm (x) : AA (rt x f) = rt x (AA f) := funext fun g => by simp [AA, mul_assoc]
theorem AA_mem_PS_inv (q : IsQuasiCharacter₃ κ) (h : f ∈ PS (up κ)) : AA f ∈ PS fun x => (κ x)⁻¹ := by
  refine ps_of (smooth_iff_exists_open_subgroup.2 ⟨stab f, h.1, fun j hj => by rw [← AA_rt_comm, hj]⟩) (fun y g => ?_) fun t t0 g => ?_
  · rw [AA, AA, ← integral_add_right_eq_self (fun x => f (ww v * nn x * g)) y]
    simp only [nn_add, mul_assoc]
  · have e : ∀ x, f (ww v * nn x * (mm t t0 * g)) = up κ t⁻¹ * f (ww v * nn (t⁻¹ ^ 2 * x) * g) := fun x =>
      h.2 _ _ _ (inv_ne_zero t0)
        (by rw [gc_mul, gc_mul _ (mm t t0 * g), lowerLeft_weyl_mul_upperUnipotent, lowerLeft_weyl_mul_upperUnipotent, lowerRight_weyl_mul_upperUnipotent, lowerRight_weyl_mul_upperUnipotent]; simp [mm]; field_simp)
        (by rw [lowerRight_mul₂, lowerRight_mul₂ _ (mm t t0 * g), lowerLeft_weyl_mul_upperUnipotent, lowerLeft_weyl_mul_upperUnipotent, lowerRight_weyl_mul_upperUnipotent, lowerRight_weyl_mul_upperUnipotent]; simp [mm]; field_simp)
    simp only [AA, e]
    rw [integral_const_mul, integral_comp_mul_left_local _ (pow_ne_zero 2 (inv_ne_zero t0)) fun x => f (ww v * nn x * g),
      ← mul_assoc, up, q.inv]
    have : (‖t‖ : ℂ) ≠ 0 := by simpa using t0
    congr 1; simp; field_simp
theorem integrable_ph (q : IsQuasiCharacter₃ κ) (b : BoundedOnBalls κ) (h : f ∈ PS (up κ)) : Integrable (ph f) (localFieldHaar v) := by
  obtain ⟨R, R0, H⟩ := ph_eq_of_norm_large h
  have c := gc_ww_ne_zero (v := v)
  have m := (continuous_bigCellFunction h).measurable
  have A : Integrable (fun x => if ‖x‖ ≤ R then ph f x else 0) (localFieldHaar v) :=
    integrable_of_bounded_of_bounded_support (R := R) (Measurable.ite (meas_ball R) m measurable_const) (fun R' => (boundedOnBalls_of_continuous (continuous_bigCellFunction h) R').imp
      fun C hC x hx => by
        split_ifs
        · exact hC x hx
        · simpa using (norm_nonneg _).trans (hC x hx)) fun x hx => if_neg hx.not_ge
  have B : Integrable (fun x => if ‖x‖ ≤ R then 0 else ph f x) (localFieldHaar v) := by
    refine integrable_of_integrable_comp_inv (integrable_of_bounded_of_bounded_support (R := R⁻¹) ?_ (fun R' => ?_) fun x hx => ?_)
    · exact ((Complex.measurable_ofReal.comp measurable_norm).pow_const 2).inv.mul
        ((Measurable.ite (meas_ball R) measurable_const m).comp measurable_inv)
    · obtain ⟨C, hC⟩ := b R'
      refine ⟨‖up κ (gc (ww v))⁻¹ * f 1‖ * C, fun x hx => ?_⟩
      split_ifs with e
      · simpa using mul_nonneg (norm_nonneg (up κ (gc (ww v))⁻¹ * f 1)) ((norm_nonneg _).trans (hC x hx))
      have : (‖x‖ : ℂ) ≠ 0 := fun z => e (by simp at z; simp [z, R0.le])
      rw [H _ (not_le.1 e), _root_.mul_inv, inv_inv, q.up.mul, show ((‖x‖ : ℂ) ^ 2)⁻¹ * (up κ (gc (ww v))⁻¹ * up κ x * f 1) =
        up κ (gc (ww v))⁻¹ * f 1 * κ x by rw [up.eq_1 κ x]; field_simp, norm_mul _ (κ x)]
      gcongr; exact hC x hx
    · rw [if_pos (by rw [norm_inv]; exact (inv_lt_of_inv_lt₀ R0 hx).le), mul_zero]
  refine (A.add B).congr (.of_forall fun x => ?_)
  simp only [Pi.add_apply]; split_ifs <;> simp
theorem AA_sub_of_mem_PS (q : IsQuasiCharacter₃ κ) (b : BoundedOnBalls κ) {f'} (h : f ∈ PS (up κ)) (h' : f' ∈ PS (up κ)) : AA (f - f') = AA f - AA f' :=
  funext fun g => by
    have := integral_sub (integrable_ph q b (rightTranslate_mem_principalSeries h g)) (integrable_ph q b (rightTranslate_mem_principalSeries h' g))
    simp only [ph, rightTranslate_apply₂] at this
    simp only [AA, Pi.sub_apply, this]
theorem ph_AA_eq_convolution (q : IsQuasiCharacter₃ κ) (h : f ∈ PS (up κ)) (y) :
    ph (AA f) y = κ (gc (ww v)) * ∫ r, κ r * ph f (y - r) ∂localFieldHaar v := by
  have c := gc_ww_ne_zero (v := v)
  have bc := gb_ww_mul_gc_ww (v := v)
  have n : (‖gc (ww v)‖ : ℂ) ≠ 0 := by simpa using c
  have e : ∀ᵐ x ∂localFieldHaar v, f (ww v * nn x * (ww v * nn y)) =
      up κ (gc (ww v) * x)⁻¹ * ph f (y - (gc (ww v) ^ 2)⁻¹ * x⁻¹) := ae0.mono fun x hx =>
    h.2 _ _ _ (by simp [*]) (by rw [gc_mul (_ * _), lowerLeft_weyl_mul_upperUnipotent, lowerLeft_weyl_mul_upperUnipotent, lowerRight_weyl_mul_upperUnipotent]; simp [nn, ww_antidiagonal]; field_simp)
      (by rw [lowerRight_mul₂ (_ * _), lowerLeft_weyl_mul_upperUnipotent, lowerRight_weyl_mul_upperUnipotent, lowerRight_weyl_mul_upperUnipotent, lowerRight_weyl_mul_upperUnipotent]; simp [nn, ww_antidiagonal]; field_simp; grind)
  rw [ph, AA, integral_congr_ae e, int_inv, integral_congr_ae
    (g := fun x => (up κ (gc (ww v))⁻¹ * κ (gc (ww v) ^ 2)) * (κ ((gc (ww v) ^ 2)⁻¹ * x) * ph f (y - (gc (ww v) ^ 2)⁻¹ * x)))
    (ae0.mono fun x hx => ?_), integral_const_mul,
    integral_comp_mul_left_local _ (inv_ne_zero (pow_ne_zero 2 c)) fun r => κ r * ph f (y - r), ← mul_assoc]
  · congr 1
    have := q.ne c
    simp only [up, q.inv, sq, q.mul, norm_inv, norm_mul]; push_cast; field_simp
  · have := q.ne c
    have : (‖x‖ : ℂ) ≠ 0 := by simpa using hx
    simp only [_root_.mul_inv, inv_inv, up, q.inv, sq, q.mul, norm_inv, norm_mul]; push_cast; field_simp
variable (hc : Continuous ψ) (h1 : ψ ≠ 1)
include hc h1
theorem main (q : IsQuasiCharacter₃ κ) (b : BoundedOnBalls κ) {Λ Λ' : (G2 v → ℂ) →ₗ[ℂ] ℂ} (L : IsWF (m := 1) (n := 0) ψ (PS (up κ)) Λ)
    (L' : IsWF (m := 1) (n := 0) ψ (PS fun x => (κ x)⁻¹) Λ') (h : f ∈ PS (up κ)) :
    Λ' (AA f) = κ (gc (ww v)) * LL ψ κ * Λ f := by
  obtain ⟨a, z⟩ := dif q.up h (u0 ψ)
  obtain ⟨R, H⟩ := exists_bigCellFunction_eq_zero_outside_ball a z
  refine mul_left_cancel₀ (u0_ne h1) ?_
  have e := (wf_iff.1 L _ a).2 (.inl ⟨⟨R, H⟩, z⟩)
  have e' := wf_uniq h1 q.inv' L' (AA_mem_PS_inv q a)
  rw [funext (ph_AA_eq_convolution q a), show ∀ (c : ℂ) φ, LL ψ (fun y => c * φ y) = c * LL ψ φ from fun c φ => by
    simp only [LL, FourierTransformAtOne, ← mul_sub, mul_assoc, integral_const_mul]; ring, LL_convolution_eq_mul_FF hc q b (integrable_bigCellFunction a H) H, ← e,
    AA_sub_of_mem_PS q b (rightTranslate_mem_principalSeries h _) h, AA_rt_comm, map_sub, map_sub, (wf_iff.1 L _ h).1, (wf_iff.1 L' _ (AA_mem_PS_inv q h)).1] at e'
  linear_combination e'
theorem coef (q : IsQuasiCharacter₃ κ) (b : BoundedOnBalls κ) (n : LL ψ κ ≠ 0) : (Classical.epsilon fun C : ℂ => ∀ Λ Λ',
    IsWF (m := 1) (n := 0) ψ (PS (up κ)) Λ → IsWF (m := 1) (n := 0) ψ (PS fun x => (κ x)⁻¹) Λ' →
    ∀ f ∈ (PS (up κ) : Set _), Λ f = C * Λ' (intertwiningIntegral (m := 1) (n := 0) f)) = (κ (gc (ww v)) * LL ψ κ)⁻¹ := by
  have n' := mul_ne_zero (q.ne gc_ww_ne_zero) n
  have := Classical.epsilon_spec (p := fun C : ℂ => ∀ Λ Λ',
    IsWF (m := 1) (n := 0) ψ (PS (up κ)) Λ → IsWF (m := 1) (n := 0) ψ (PS fun x => (κ x)⁻¹) Λ' →
    ∀ f ∈ (PS (up κ) : Set _), Λ f = C * Λ' (intertwiningIntegral (m := 1) (n := 0) f)) ⟨_, fun Λ Λ' L L' f h => by
      rw [intw_eq_rank_one, main hc h1 q b L L' h, inv_mul_cancel_left₀ n']⟩
  obtain ⟨Λ, L⟩ := wf_ex hc h1 q.up
  obtain ⟨Λ', L'⟩ := wf_ex hc h1 q.inv'
  obtain ⟨f, h, f0⟩ := ex_ne hc h1 q.up
  have e := this Λ Λ' L L' f h
  rw [intw_eq_rank_one, main hc h1 q b L L' h, ← mul_assoc, wf_uniq h1 q.up L h] at e
  exact eq_inv_of_mul_eq_one_left (mul_right_cancel₀ f0 (e.symm.trans (one_mul _).symm))
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
