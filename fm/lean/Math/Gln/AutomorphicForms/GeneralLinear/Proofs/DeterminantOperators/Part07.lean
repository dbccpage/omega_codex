import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Level.CentralCharacter
import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.DerivativeLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantOperatorSeventhLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.RoundPart1 GeneralLinearForms.Proofs₂.SmoothVectorSmoothing

theorem main : AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_cusp → SymmetricFunctions.St_cos → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_vol → SmoothVectors₃.LevelEigenspaceClosed → GeneralLinearForms.DeterminantOperators.TranslateIntegralHasLevel := by
  intro hc ha hcu hcos ho hv hsp k _ _ _ _ f S a hP
  have C := hc k f.n
  obtain ⟨B, hB⟩ := f.cusp.bdd
  let φ : AdelicBoundedContinuous k f.n := BoundedContinuousFunction.ofNormedAddCommGroup f.φ f.cusp.cont B hB
  obtain ⟨g, ne⟩ : ∃ g, f.φ g ≠ 0 := by
    by_contra h; push Not at h; exact f.cusp.ne (funext h)
  obtain ⟨η, hη⟩ := GeneralLinearForms.Proofs₂.ParameterLevel.eta f.φ f.cusp.cen g ne
  have hφ : In η S a φ := ⟨(hcu k f.n f.φ).1 f.cusp, hη, fun v hv => hP v (by simpa using hv)⟩
  replace ne : φ g ≠ 0 := ne
  obtain ⟨ε, M, e0, hM, hU⟩ := C.nhd _ (inter_mem (ho k f.n).nhd ((isOpen_lt (f := fun y => ‖φ (g * y) - φ g‖)
    (g := fun _ => ‖φ g‖ / 2) (continuous_norm.comp ((φ.continuous.comp (continuous_const_mul g)).sub continuous_const)) continuous_const).mem_nhds (by simpa using ne))) S
  let U := {y : G k f.n | Near Set.univ (min ε (1 / 2)) M y}
  obtain ⟨_, _, -, mU⟩ := hv k f.n
  have hMu : IsModulus₂ Set.univ M := ⟨hM.1, hM.2.1, fun _ e => (e trivial).elim⟩
  replace mU : MeasurableSet U := (mU _ M (lt_min e0 one_half_pos) (min_le_right _ _) hMu).1
  have l1 : Lev (↑S)ᶜ M φ := C.lev _ M φ φ.continuous fun v e y x hy => by
    rw [C.ext y (finitePlaceEmbedding v (gv v y)) ((infinite_component_eq_one_of_near_zero hy).trans (C.jF v _).1.symm) fun w => if d : w = v then d ▸ (C.jF w _).2.1.symm else
      (hy.2.1 w d).trans ((C.jF v _).2.2 w d).symm]
    exact (hφ.2.2 v e).2.1 _ (hy.2.2 v).1 x
  have dec : ∀ y ∈ U, ∃ y', Near S ε M y' ∧ glInfiniteComponent y' = glInfiniteComponent y ∧ RightTranslationOperator₂ y φ = RightTranslationOperator₂ y' φ := fun y hy => by
    obtain ⟨y', a1, a2⟩ := C.ex (glInfiniteComponent y) (fun v => if v ∈ S then gv v y else 1) (.of_forall fun v => by
      split_ifs; exacts [(hy.2.2 v).1, one_mem _])
    refine ⟨y', ⟨a1 ▸ hy.1.trans (min_le_left _ _), fun v e => (a2 v).trans (if_neg e), fun v => ?_⟩, a1,
      BoundedContinuousFunction.ext fun x => Eq.trans (congrArg φ (by simp)) (l1 (y'⁻¹ * y) (x * y') ⟨by simp [a1], fun v e => by
        simp [a2, show v ∈ S by simpa using e], fun v => ?_⟩)⟩ <;> simp only [map_mul, map_inv, a2] <;> split_ifs
    exacts [hy.2.2 v, by simp [one_mem], by simp [one_mem], by simpa using hy.2.2 v]
  have fin : Measure.haar U < ⊤ := (measure_mono fun y hy => by
    obtain ⟨y', a1, a2, -⟩ := dec y hy
    exact fun i j => ⟨⟨(congrArg (‖·.val i j‖) a2).ge.trans ((hU _ a1).1 i j).1.1, fun v => ((C.ko v _).1 (hy.2.2 v).1 i j).1⟩,
      (congrArg (‖·.inv i j‖) a2).ge.trans ((hU _ a1).1 i j).2.1, fun v => ((C.ko v _).1 (hy.2.2 v).1 i j).2⟩).trans_lt
    ((ho k f.n).cpt 2).measure_lt_top
  have := Fact.mk fin
  obtain ⟨-, s2⟩ := hsp k f.n η S Set.univ a M fun v e => (hφ.2.2 v e).1
  have ae : ∀ᵐ y ∂Measure.haar.restrict U, In η S a (RightTranslationOperator₂ y φ) := (ae_restrict_mem mU).mono fun y hy => by
    obtain ⟨y', a1, -, a3⟩ := dec y hy
    exact a3 ▸ (s2 φ).1 y' a1.2.1 hφ
  set φ₁ := cv (Measure.haar.restrict U) φ with h₁
  have tr : ∀ x z, φ₁ (x * z) = ∫ y, ((z⁻¹ * ·) ⁻¹' U).indicator (fun y => φ (x * y)) y ∂Measure.haar := fun x z => by
    rw [← integral_mul_left_eq_self _ z]
    refine (integral_indicator mU).symm.trans (congrArg _ (funext fun y => ?_))
    simp [Set.indicator, mul_assoc]
  have lev : Lev Set.univ M φ₁ := fun y x hy => by
    rw [tr, show (y⁻¹ * ·) ⁻¹' U = U from Set.ext fun z => ⟨fun e => mul_inv_cancel_left y z ▸ near_mul C hy e,
      near_mul C (near_inv C hy)⟩, integral_indicator mU]; rfl
  have m1 : In η S a φ₁ := ⟨⟨fun γ x e => integral_congr_ae (ae.mono fun y b => b.1.1 γ x e), fun i a1 a2 x => by
      simpa only [h₁, mul_one, hφ.1.2 i a1 a2, integral_zero] using average_convolution_mul (Measure.haar.restrict U) (ha k (Blk f.n i)) φ cont_uni (continuous_const (y := (1 : ℂ))) (by simp) x⟩,
    fun z x => (integral_congr_ae (ae.mono fun y b => b.2.1 z x)).trans (integral_const_mul _ _), fun v e => ⟨(hφ.2.2 v e).1,
      fun κ b x => integral_congr_ae (ae.mono fun y d => (d.2.2 v e).2.1 κ b x), fun ϖ b i d x => by
        obtain ⟨W, -, f'⟩ := hcos k v f.n i ϖ b d
        have f' := f'.image_eq ▸ ((Finset.univ ×ˢ Finset.univ.biUnion W).finite_toSet.subset fun z hz => by
          simpa using ⟨_, hz.2⟩).image _
        refine Eq.trans ?_ ((integral_congr_ae (ae.mono fun y d' => (d'.2.2 v e).2.2 ϖ b i d x)).trans (integral_const_mul _ _))
        simp only [hecke, finsum_mem_eq_finite_toFinset_sum _ f']
        exact (integral_finsetSum _ fun h _ => itg _ φ _).symm⟩⟩
  have n1 : φ₁ g ≠ 0 := fun e => by
    have := norm_integral_le_of_norm_le_const (f := fun y => φ (g * y) - φ g) ((ae_restrict_mem (μ := Measure.haar) mU).mono
      fun y hy => by
        obtain ⟨y', a1, -, a3⟩ := dec y hy
        have := (show ‖φ (g * y') - φ g‖ < ‖φ g‖ / 2 from (hU _ a1).2).le
        rwa [show φ (g * y') = φ (g * y) from (DFunLike.congr_fun a3 g).symm] at this)
    rw [integral_sub (itg _ _ g) (integrable_const _), show ∫ y in U, φ (g * y) ∂Measure.haar = 0 from e, integral_const, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg measureReal_nonneg, measureReal_restrict_apply_univ] at this
    nlinarith [norm_pos_iff.2 ne, show 0 < Measure.haar.real U from ENNReal.toReal_pos
      (Measure.measure_pos_of_mem_nhds _ (C.opn _ M (lt_min e0 one_half_pos))).ne' fin.ne]
  have hcf : IsCuspForm (φ₁ : G k f.n → ℂ) := (hcu k f.n φ₁).2 φ₁.continuous m1.1 (fun z => ⟨η z, m1.2.1 z⟩)
    ⟨‖φ₁‖, φ₁.norm_coe_le_norm⟩ (fun h0 => n1 (congrFun h0 g))
  have hS : ∀ v, v ∉ S → v ∉ (S : Set (Pl k)) := fun v hv => by simpa using hv
  refine ⟨Measure.haar.restrict U, M, inferInstance, hM, ⟨hcf, ?_, M, hMu, lev⟩, lev, fun v hv => m1.2.2 v (hS v hv)⟩
  exact Filter.Eventually.mono (p := fun v => v ∉ (S : Set (Pl k))) S.finite_toSet.compl_mem_cofinite fun v hv => ⟨a v, hφ.2.2 v hv, m1.2.2 v hv⟩

end GeneralLinearForms.Proofs₂.DeterminantOperatorSeventhLemma
