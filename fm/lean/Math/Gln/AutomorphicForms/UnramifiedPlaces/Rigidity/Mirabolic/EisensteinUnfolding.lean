import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Mirabolic.PrimitiveRows
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Mirabolic.HaarMeasure
import Gln.GaussianModel.AllRanks.CuspForms.LinearSubstitution

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open RamanujanBound.Change.Series (rationals)

namespace MirabolicUnfolding
variable {n r : ℕ}

theorem col_up {R : Type} [CommRing R] (h : GL (Fin r) R) (y : Fin r → R) : RankinSelbergDefinitions.col r y * up r.le_succ h = pm (h, y) := by
  have e1 : (RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R).val = mm 1 y := by
    ext a b
    show (1 + blk _ : Matrix _ _ R) a b = _
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [blk, one_apply, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
  have i1 : ∀ (a b : Fin r), inc R (r + 1) r a.castSucc b = if a = b then 1 else 0 := fun a b => by simp [inc, Fin.ext_iff]
  have i2 : ∀ b : Fin r, inc R (r + 1) r (Fin.last r) b = 0 := fun b => by simp [inc, b.isLt.ne']
  have e2 : (up r.le_succ h).val = mm h.val 0 := by
    ext a b
    show (1 + inc R (r + 1) r * (h.val - 1) * (inc R (r + 1) r)ᵀ : Matrix _ _ R) a b = _
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [mul_apply, i1, i2, one_apply, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
  refine Units.ext ?_
  rw [Units.val_mul, e1, e2, mirabolicMatrix_mul, Matrix.one_mul, mulVec_zero, add_zero]
  rfl

theorem qs (γ : GL (Fin n) ℚ) : IsUnipotentFromRow n γ := fun a _ h _ => absurd a.isLt (not_lt.2 h)

theorem fund (n : ℕ) : ∃ D : Set (G ℚ n), qm ℚ n n = Measure.haar.restrict D ∧ MeasurableSet D ∧ ∀ g, ∃! γ, rat γ * g ∈ D := by
  have e : (Subgroup.closure {γ : GL (Fin n) ℚ | IsUnipotentFromRow n γ}).map rat = rationals n ℚ := by
    rw [Set.eq_univ_of_forall (s := {γ : GL (Fin n) ℚ | IsUnipotentFromRow n γ}) qs, Subgroup.closure_univ, ← MonoidHom.range_eq_map]; rfl
  have ex : ∃ D : Set (G ℚ n), MeasurableSet D ∧ ∀ g, ∃! γ : rationals n ℚ, γ.1 * g ∈ D :=
    ⟨_, RamanujanBound.Change.measurableSet_region, fun g =>
      (MonoidHom.ofInjective RamanujanBound.Change.global_injective).bijective.existsUnique_iff.2 (RamanujanBound.Change.existsUnique_region g)⟩
  refine ⟨ex.choose, ?_, ex.choose_spec.1, fun g =>
    (MonoidHom.ofInjective RamanujanBound.Change.global_injective).bijective.existsUnique_iff.1 (ex.choose_spec.2 g)⟩
  unfold qm
  rw [e]
  exact congrArg _ (dite_eq_left ex)

theorem detPos_eq (g : G ℚ n) : RamanujanBound.Change.detPos g = -lnd g := by
  rw [RamanujanBound.Change.detPos, GaussianFoundations.Ideles.pos_mk, GaussianFoundations.Ideles.inorm_eq]; rfl
theorem logNormDet_mul_eq_add₅ (g h : G ℚ n) : lnd (g * h) = lnd g + lnd h := by rw [lnd, map_mul]; exact (adelic_analysis_logarithm_statement ℚ).mul _ _
theorem logNormDet_rational_eq_zero₃ (γ : GL (Fin n) ℚ) : lnd (rat γ : G ℚ n) = 0 := by
  rw [← neg_eq_zero, ← detPos_eq]; exact RamanujanBound.Change.detPos_global γ
theorem logNormDet_continuous₃ : Continuous (lnd : G ℚ n → ℝ) := (adelic_analysis_logarithm_statement ℚ).cont.comp GeneralLinearGroup.continuous_det
theorem measurableSet_band₄ (t : ℝ) : MeasurableSet (determinantBand n t) := logNormDet_continuous₃.measurable.neg measurableSet_Icc

theorem mod_col (g : G ℚ n) : (muP ℚ (Fin n)).map (g.val *ᵥ ·) = ENNReal.ofReal (Real.exp (-lnd g)) • muP ℚ (Fin n) := by
  have := (adelicAnalysis_average_holds ℚ (Fin n)).haar
  have m : Measurable fun x : Fin n → Ad ℚ => g.val *ᵥ x := (continuous_const.matrix_mulVec continuous_id).measurable
  obtain ⟨ν, hν, e⟩ : ∃ ν : Measure (Fin n → Ad ℚ), ν.IsAddHaarMeasure ∧ ∀ s, MeasurableSet s →
      ν ((g.val *ᵥ ·) ⁻¹' s) = ENNReal.ofReal (Grand.Cusp.detNorm g)⁻¹ * ν s :=
    ⟨(volume : Measure (Fin n → GaussianFoundations.Ideles.Adele ℚ)),
      (inferInstance : (volume : Measure (Fin n → GaussianFoundations.Ideles.Adele ℚ)).IsAddHaarMeasure),
      fun s hs => Grand.Cusp.volume_preimage_mulVec g hs⟩
  obtain ⟨c, hc⟩ : ∃ c : NNReal, muP ℚ (Fin n) = c • ν := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  ext s hs
  rw [Measure.map_apply m hs, hc]
  simp only [Measure.smul_apply, e s hs, Grand.Cusp.detNorm_eq_exp, detPos_eq, neg_neg, Real.exp_neg, smul_eq_mul, ENNReal.smul_def]
  exact mul_left_comm ..

theorem mod_row (g : G ℚ n) : (muP ℚ (Fin n)).map (· ᵥ* g.val) = ENNReal.ofReal (Real.exp (-lnd g)) • muP ℚ (Fin n) := by
  have e : lnd (transposeInverse₃ g⁻¹) = lnd g := congrArg ln (Units.ext (det_transpose g.val))
  rw [← e, ← mod_col]
  congr 1
  funext x
  exact (mulVec_transpose g.val x).symm

theorem cell (x : Fin n → Ad ℚ) : ∃! η : Fin n → ℚ, (fun i => algebraMap ℚ (Ad ℚ) (η i)) + x ∈ Set.univ.pi fun _ => D0 ℚ := by
  choose ξ h1 h2 using (adelic_analysis_strong_approximation ℚ).1
  exact ⟨fun i => ξ (x i), fun i _ => h1 _, fun η h => funext fun i => h2 _ _ (h i trivial)⟩

theorem measure_band_eq_slabMeasure (H : HilbertSpaceProperties n) (t : ℝ) : qm ℚ n n (determinantBand n t) = slabMeasure n Set.univ := by
  have one : Fa (fun _ => 1 : Fn n) := ⟨⟨⟨continuous_const, 1, fun _ => by simp⟩, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
  have := H.fin
  have e := H.integralDeterminantBandEq _ one t
  rw [integral_const, integral_const, Complex.real_smul, Complex.real_smul, mul_one, mul_one, Complex.ofReal_inj] at e
  rw [← Measure.restrict_apply_univ]
  refine (ENNReal.toReal_eq_toReal_iff' (fun h => ?_) (measure_ne_top _ _)).1 e
  rw [Measure.real, h, ENNReal.toReal_top] at e
  have := congrFun (H.zero _ one (by simp [nrm, ← e])) 1
  simp at this

end MirabolicUnfolding
open MirabolicUnfolding

theorem mirabolicUnfolding_of_petersson (H : HilbertPeterssonConvolutionStatement) : MirabolicUnfolding₂ := by
  intro r hr
  refine ⟨ae_row r hr, ?_⟩
  have A := adelicAnalysis_average_holds ℚ (Fin r)
  have := A.haar
  have := A.prob
  have := (adelicAnalysis_average_holds ℚ (Fin (r + 1))).haar
  have := (H r hr).fin
  have : ∀ n, (Measure.haar : Measure (G ℚ n)).IsMulRightInvariant := fun n =>
    (inferInstance : (Measure.haar : Measure (RamanujanBound.Cusp.GA n ℚ)).IsMulRightInvariant)
  obtain ⟨D, eD, mD, uD⟩ := fund (r + 1)
  obtain ⟨E, eE, mE, uE⟩ := fund r
  obtain ⟨c, c0, hc⟩ := core (algebraMap ℚ (Ad ℚ)) Measure.haar Measure.haar (muP ℚ (Fin (r + 1))) (muP ℚ (Fin r)) lnd logNormDet_continuous₃ logNormDet_mul_eq_add₅
    logNormDet_rational_eq_zero₃ mod_row ((ae_row r hr).mono fun x h => h.imp fun g e => (lastRow_eq_last₃ g).symm.trans e)
    (fun δ => (mod_col (rat δ)).trans (by rw [logNormDet_rational_eq_zero₃]; simp))
    (fun ξ => let ⟨j, hj⟩ := Function.ne_iff.1 ξ.2; row_of_unit ξ.1 j (isUnit_iff_ne_zero.2 hj)) D mD uD E mE uE _
    (MeasurableSet.univ_pi fun _ => (adelic_analysis_strong_approximation ℚ).2.1) cell
  refine ⟨c, c0, fun F t hF => ?_⟩
  obtain ⟨C, hC⟩ := hF.bdd
  have mf : Measurable ((determinantBand (r + 1) t).indicator F) := hF.cont.measurable.indicator (measurableSet_band₄ t)
  have eb : ∀ (y : G ℚ (r + 1)) (z : G ℚ r × (Fin r → Ad ℚ)), pm z * y ∈ determinantBand (r + 1) t ↔ z.1 ∈ determinantBand r (t + lnd y) := fun y z => by
    have e : lnd (pm z) = lnd z.1 := congrArg ln (det_mirabolicParam z)
    show -lnd (pm z * y) ∈ Set.Icc t (t + 1) ↔ -lnd z.1 ∈ Set.Icc (t + lnd y) (t + lnd y + 1)
    rw [logNormDet_mul_eq_add₅, e]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have hb : ∀ y : G ℚ (r + 1), ∫⁻ z in E ×ˢ Set.univ.pi fun _ => D0 ℚ, ‖(determinantBand (r + 1) t).indicator F (pm z * y)‖ₑ
      ∂(Measure.haar : Measure (G ℚ r)).prod (muP ℚ (Fin r)) ≤ ENNReal.ofReal C * slabMeasure r Set.univ := fun y => by
    rw [← Measure.prod_restrict, ← eE]
    refine (lintegral_mono (g := (determinantBand r (t + lnd y) ×ˢ Set.univ).indicator fun _ => ENNReal.ofReal C) fun z => ?_).trans ?_
    · by_cases h : z.1 ∈ determinantBand r (t + lnd y)
      · simp only
        rw [Set.indicator_of_mem ((eb y z).2 h), 
          Set.indicator_of_mem (show z ∈ determinantBand r (t + lnd y) ×ˢ Set.univ from ⟨h, Set.mem_univ _⟩), ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hC _)
      · simp only
        rw [Set.indicator_of_notMem (fun h' => h ((eb y z).1 h')), enorm_zero]
        exact zero_le
    · rw [lintegral_indicator_const ((measurableSet_band₄ _).prod .univ), Measure.prod_prod, measure_univ, mul_one, measure_band_eq_slabMeasure (H r hr)]
  have hM : ENNReal.ofReal C * slabMeasure r Set.univ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  obtain ⟨m, m1, m2, m3⟩ := hc _ _ mf (fun γ g => by
    have e : rat γ * g ∈ determinantBand (r + 1) t ↔ g ∈ determinantBand (r + 1) t := by
      show -lnd (rat γ * g) ∈ Set.Icc t (t + 1) ↔ -lnd g ∈ Set.Icc t (t + 1)
      rw [logNormDet_mul_eq_add₅, logNormDet_rational_eq_zero₃, zero_add]
    show (determinantBand (r + 1) t).indicator F (rat γ * g) = _
    simp only [Set.indicator_apply, e, hF.inv γ g (qs γ)]) hM hb
  refine ⟨m, m1, fun y => ?_, fun Ψ c1 c2 _ => ?_⟩
  · have i : Integrable (fun z => (determinantBand (r + 1) t).indicator F (pm z * y))
        (((Measure.haar : Measure (G ℚ r)).prod (muP ℚ (Fin r))).restrict (E ×ˢ Set.univ.pi fun _ => D0 ℚ)) :=
      ⟨(mf.comp (continuous_mirabolicParam.measurable.mul_const y)).aestronglyMeasurable, (hb y).trans_lt hM⟩
    rw [lastRow_eq_last₃, m2]
    rw [← Measure.prod_restrict] at i ⊢
    rw [integral_prod _ i, ← eE, hor, ← integral_indicator (measurableSet_band₄ _)]
    refine integral_congr_ae (.of_forall fun h => ?_)
    by_cases e : h ∈ determinantBand r (t + lnd y)
    · simp only [Set.indicator_of_mem e, fun x => Set.indicator_of_mem ((eb y (h, x)).2 e) F, col_up, avg]
    · simp only [Set.indicator_of_notMem e, fun x => Set.indicator_of_notMem (fun h' => e ((eb y (h, x)).1 h')) F, integral_zero]
  · rw [← m3 Ψ c1.measurable (c1.integrable_of_hasCompactSupport c2), ← integral_indicator (measurableSet_band₄ t), eD]
    refine integral_congr_ae (.of_forall fun g => ?_)
    exact Set.indicator_mul_left _ F fun g => ((eis Ψ g : ℝ) : ℂ)

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
