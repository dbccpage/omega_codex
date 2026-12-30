import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.ParsevalUnfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.Smoothing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaSmoothVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.JacquetShalikaBound GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.RoundPart1 GeneralLinearForms.Proofs₂.SmoothVectorSmoothing

variable {k : Type} [Field k] [NumberField k]

theorem exists_modulus_eq_on_places (B : AdeleComponentProperties k) (S : Set (Pl k)) (M₀ : (Ad k)ˣ) (h : IsModulus₂ Set.univ M₀) :
    ∃ M : (Ad k)ˣ, IsModulus₂ S M ∧ ∀ v ∈ S, pv v M.val = pv v M₀.val := by
  obtain ⟨x, x1, x2⟩ := B.ex 1 (fun v => if v ∈ S then pv v M₀.val else 1) (.of_forall fun v => by
    split_ifs; exacts [h.2.1 v, by simp])
  obtain ⟨x', y1, y2⟩ := B.ex 1 (fun v => if v ∈ S then pv v M₀.inv else 1) ((B.ae M₀.inv).mono fun v hv => by
    split_ifs; exacts [hv, by simp])
  have e : x * x' = 1 := B.ext _ _ (by simp [x1, y1]) fun v => by
    rw [map_mul, x2, y2, map_one]
    split_ifs
    · rw [← map_mul, M₀.val_inv, map_one]
    · simp
  refine ⟨⟨x, x', e, by rw [mul_comm]; exact e⟩, ⟨x1, fun v => ?_, fun v hv => ?_⟩, fun v hv => ?_⟩
  · show ‖pv v x‖ ≤ 1
    rw [x2]; split_ifs; exacts [h.2.1 v, by simp]
  · show ‖pv v x‖ = 1
    rw [x2, if_neg hv]; simp
  · show pv v x = _
    rw [x2, if_pos hv]

theorem near_up {n : ℕ} (S : Set (Pl k)) {M M₀ : (Ad k)ˣ} {ε : ℝ} (hMS : ∀ v ∈ S, pv v M.val = pv v M₀.val) {y : G k n}
    (hy : Near S ε M y) : Near Set.univ ε M₀ y := by
  refine ⟨hy.1, fun v e => (e trivial).elim, fun v => ⟨(hy.2.2 v).1, fun a b => ?_⟩⟩
  by_cases hv : v ∈ S
  · rw [← hMS v hv]; exact (hy.2.2 v).2 a b
  · rw [hy.2.1 v hv]; simp

variable [AdeleTopologyProperties k]
theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → SymmetricFunctions.St_cos → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_vol → MirabolicExpansion.St_co1 → SmoothVectors₃.LevelEigenspaceClosed → St_smoothV := by
  intro hbas hc hp ha hcos ho hv h1 hsp k _ _ _ n c η S a φ g hφ ne
  have C := hc k n
  obtain ⟨T, T1, hT⟩ := (h1 k n c).clm 0
  rw [← hT] at ne
  obtain ⟨ε, M₀, e0, hM₀, hU₀⟩ := C.nhd' _ (inter_mem (ho k n).nhd ((isOpen_lt (f := fun y => ‖T φ (g * y) - T φ g‖)
    (g := fun _ => ‖T φ g‖ / 2) (continuous_norm.comp (((T φ).continuous.comp (continuous_const_mul g)).sub continuous_const)) continuous_const).mem_nhds (by simpa using ne)))
  obtain ⟨M, hM, hMS⟩ := exists_modulus_eq_on_places (hbas k) S M₀ hM₀
  have hU := fun (y : G k n) (hy : Near S ε M y) => hU₀ y (near_up S hMS hy)
  let U := {y : G k n | Near Set.univ (min ε (1 / 2)) M y}
  obtain ⟨_, _, -, mU⟩ := hv k n
  replace mU : MeasurableSet U := (mU _ M (lt_min e0 one_half_pos) (min_le_right _ _) ⟨hM.1, hM.2.1, fun _ e => (e trivial).elim⟩).1
  have l1 : Lev Sᶜ M φ := C.lev _ M φ φ.continuous fun v e y x hy => by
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
    ((ho k n).cpt 2).measure_lt_top
  have := Fact.mk fin
  obtain ⟨⟨V, cl, hV⟩, s2⟩ := hsp k n η S Set.univ a M fun v e => (hφ.2.2 v e).1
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
  have m1 : φ₁ ∈ V := (hV _).2 ⟨⟨⟨fun γ x e => integral_congr_ae (ae.mono fun y b => b.1.1 γ x e), fun i a1 a2 x => by
      simpa only [h₁, mul_one, hφ.1.2 i a1 a2, integral_zero] using average_convolution_mul (Measure.haar.restrict U) (ha k (Blk n i)) φ cont_uni (continuous_const (y := (1 : ℂ))) (by simp) x⟩,
    fun z x => (integral_congr_ae (ae.mono fun y b => b.2.1 z x)).trans (integral_const_mul _ _), fun v e => ⟨(hφ.2.2 v e).1,
      fun κ b x => integral_congr_ae (ae.mono fun y d => (d.2.2 v e).2.1 κ b x), fun ϖ b i d x => by
        obtain ⟨W, -, f⟩ := hcos k v n i ϖ b d
        have f := f.image_eq ▸ ((Finset.univ ×ˢ Finset.univ.biUnion W).finite_toSet.subset fun z hz => by
          simpa using ⟨_, hz.2⟩).image _
        refine Eq.trans ?_ ((integral_congr_ae (ae.mono fun y d' => (d'.2.2 v e).2.2 ϖ b i d x)).trans (integral_const_mul _ _))
        simp only [hecke, finsum_mem_eq_finite_toFinset_sum _ f]
        exact (integral_finsetSum _ fun h _ => itg _ φ _).symm⟩⟩, lev⟩
  have cs : φ₁ ∈ SmoothVectorOrbitMap.ContinuousVectors (pE k n) := Continuous.comp (g := fun z => RightTranslationOperator₂ z φ₁) (continuous_iff_continuousAt.2 fun z₀ => by
    have mp := fun z : G k n => measurePreserving_mul_left Measure.haar z⁻¹
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_symmDiff_preimage_nhds_zero
      ((ContinuousMap.curry ⟨fun z : G k n × G k n => z.1⁻¹ * z.2, continuous_fst.inv.mul continuous_snd⟩).continuous.tendsto z₀) (.of_forall mp) (mp z₀)
      mU.nullMeasurableSet fin.ne)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun z => (Measure.haar (symmDiff ((z⁻¹ * ·) ⁻¹' U) ((z₀⁻¹ * ·) ⁻¹' U))).toReal * ‖φ‖)
      (fun _ => norm_nonneg _) (fun z =>
      (BoundedContinuousFunction.norm_le (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).2 fun x => ?_) (by have h := this.mul_const ‖φ‖; rw [ENNReal.toReal_zero, zero_mul] at h; exact h.congr fun z => rfl))
    have ms := fun z => (mp z).measurable mU
    have fi := fun z => ((mp z).measure_preimage mU.nullMeasurableSet).trans_lt fin
    have ii := fun z => (integrable_indicator_iff (μ := Measure.haar) (ms z)).2
      (have := Fact.mk (fi z); itg (Measure.haar.restrict ((z⁻¹ * ·) ⁻¹' U)) φ x)
    refine (congrArg _ ((congrArg₂ _ (tr x z) (tr x z₀)).trans (integral_sub (ii z) (ii z₀)).symm)).trans_le
      ((norm_integral_le_of_norm_le ((integrable_indicator_iff ((ms z).symmDiff (ms z₀))).2 (integrableOn_const
        ((measure_mono Set.symmDiff_subset_union).trans_lt (measure_union_lt_top (fi z) (fi z₀))).ne)) (.of_forall fun y => ?_)).trans_eq
        (integral_indicator_const ‖φ‖ ((ms z).symmDiff (ms z₀))))
    by_cases b : z⁻¹ * y ∈ U <;> by_cases d : z₀⁻¹ * y ∈ U <;> simp [Set.indicator, Set.mem_symmDiff, b, d, φ.norm_coe_le_norm])
    C.cont.2.1
  have cw : ∀ p ≤ n - 1, co c p φ₁ = fun x => ∫ y in U, co c p φ (x * y) ∂Measure.haar := fun p hp' => by
    induction hp' using Nat.decreasingInduction with
    | self => rw [(h1 k n c).top _ _ (by omega), (h1 k n c).top _ _ (by omega)]; rfl
    | of_succ p b ih =>
      obtain ⟨L, -, hL⟩ := (h1 k n c).clm (p + 1)
      have st := fun F => show co c p F = _ from (h1 k n c).step (p + 1) F p.succ_pos (by omega)
      rw [st, st, ih, ← hL]
      exact funext fun x => average_convolution_mul _ (ha k _) (L φ) cont_col (continuous_conj.comp ((hp k).2.2.1.comp (by
        simp only [lst_eq_apply_last₂]; exact continuous_const.mul (continuous_apply _)))) (fun x => by simp [(hp k).2.1]) x
  have n1 : T φ₁ g ≠ 0 := fun e => by
    have := norm_integral_le_of_norm_le_const (f := fun y => T φ (g * y) - T φ g) ((ae_restrict_mem (μ := Measure.haar) mU).mono
      fun y hy => by
        obtain ⟨y', a1, -, a3⟩ := dec y hy
        have := (show ‖T φ (g * y') - T φ g‖ < ‖T φ g‖ / 2 from (hU _ a1).2).le
        rwa [hT, ← (h1 k n c).rt, show (fun x => φ (x * y')) = fun x => φ (x * y) from congrArg DFunLike.coe a3.symm,
          (h1 k n c).rt, ← hT] at this)
    rw [hT, cw 0 (Nat.zero_le _), ← hT] at e
    rw [integral_sub (itg _ _ g) (integrable_const _), show ∫ y in U, T φ (g * y) ∂Measure.haar = 0 from e, integral_const, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg measureReal_nonneg, measureReal_restrict_apply_univ] at this
    nlinarith [norm_pos_iff.2 ne, show 0 < Measure.haar.real U from ENNReal.toReal_pos
      (Measure.measure_pos_of_mem_nhds _ (C.opn _ M (lt_min e0 one_half_pos))).ne' fin.ne]
  obtain ⟨w, w1, w2, w3⟩ := SmoothVectorOrbitMap.garding_smooth_vectors_dense cs (half_pos (norm_pos_iff.2 n1))
  obtain ⟨w4, w5⟩ := (hV w).1 (w3 V cl (fun y x b => (hV _).2 ⟨(s2 x).1 _ (fun v _ => (C.jE y).2 v) ((hV x).1 b).1,
    (s2 x).2 y ((hV x).1 b).2⟩) m1)
  refine ⟨M, w, hM, w4, w5, smooth_iff_orbit_smooth.2 w1, fun e => ?_⟩
  have := ((T (w - φ₁)).norm_coe_le_norm g).trans (T.le_of_opNorm_le T1 _)
  rw [map_sub, BoundedContinuousFunction.sub_apply, hT w, e, zero_sub, norm_neg] at this
  linarith [norm_pos_iff.2 n1]

end GeneralLinearForms.Proofs₂.JacquetShalikaSmoothVector
