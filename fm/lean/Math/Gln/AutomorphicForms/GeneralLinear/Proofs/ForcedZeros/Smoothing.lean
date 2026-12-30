import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.PartialLFunctionZeros
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.Smoothing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.OnePlace.Part02
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.VectorLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.SameField.CharactersOfDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroSmoothing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.RoundPart1 GeneralLinearForms.Proofs₂.SmoothVectorSmoothing

section
variable {k : Type} [Field k] [NumberField k]

theorem unif_ex (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem mod_v' (hb : AdeleComponentProperties k) (v : Pl k) : ∃ M : (Ad k)ˣ, IsModulus₂ {v} M ∧ ‖pv v M.val‖ < 1 := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  have key : ∀ x y : v.adicCompletion k, x * y = 1 → (1 + ev v (x - 1)) * (1 + ev v (y - 1)) = (1 : Ad k) := by
    intro x y hxy
    apply hb.ext
    · simp [(hb.ev v _).1]
    · intro u
      by_cases hu : u = v
      · subst hu; simp [(hb.ev u _).2.1, hxy]
      · simp [(hb.ev v _).2.2 u hu]
  let w : (Ad k)ˣ := ⟨1 + ev v (ϖ.val - 1), 1 + ev v ((ϖ⁻¹ : (v.adicCompletion k)ˣ).val - 1), key _ _ ϖ.mul_inv, key _ _ ϖ.inv_mul⟩
  have hv : pv v w.val = ϖ.val := by
    show pv v (1 + ev v (ϖ.val - 1)) = _
    rw [map_add, map_one, (hb.ev v _).2.1, add_sub_cancel]
  have hn : ‖ϖ.val‖ = q v ^ (-(1 : ℤ)) := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
  have hq1 : 1 < q v := by unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hlt : ‖ϖ.val‖ < 1 := by
    rw [hn, _root_.zpow_neg, zpow_one]; exact inv_lt_one_of_one_lt₀ hq1
  have hu : ∀ u, u ≠ v → pv u w.val = 1 := fun u hu => by
    show pv u (1 + ev v (ϖ.val - 1)) = _
    rw [map_add, map_one, (hb.ev v _).2.2 u hu, add_zero]
  refine ⟨w, ⟨?_, fun u => ?_, fun u hu' => ?_⟩, by rw [hv]; exact hlt⟩
  · show pinf (1 + ev v (ϖ.val - 1)) = _
    rw [map_add, map_one, (hb.ev v _).1, add_zero]
  · by_cases h : u = v
    · subst h; rw [hv]; exact hlt.le
    · rw [hu u h, norm_one]
  · rw [hu u hu', norm_one]

theorem near_v {n : ℕ} {v : Pl k} {M M' : (Ad k)ˣ} {ε : ℝ} {y : G k n} (h : Near {v} ε M y) (hM : ‖pv v M.val‖ ≤ ‖pv v M'.val‖) : Near {v} ε M' y := by
  refine ⟨h.1, h.2.1, fun u => ⟨(h.2.2 u).1, fun a b => ?_⟩⟩
  by_cases hu : u = v
  · subst hu; exact ((h.2.2 u).2 a b).trans hM
  · rw [h.2.1 u hu]; simp
end

theorem main : AdelicAnalysis.St_bas → St_cmp → St_psi → St_avg → St_cos → ReductionTheoryDef3 → St_vol → St_co1 → LevelEigenspaceClosed → ForcedZeros.St_smoothR := by
  intro hb hc hp ha hcos ho hv h1 hsp k _ _ _ n c η S v₀ a φ g Mv α hφ hLv hray ne
  have C := hc k n
  obtain ⟨T, T1, hT⟩ := (h1 k n c).clm 0
  rw [← hT] at ne
  obtain ⟨ε, M₀, e0, hM₀, hU₀⟩ := C.nhd _ (inter_mem (ho k n).nhd ((isOpen_lt (f := fun y => ‖T φ (g * y) - T φ g‖)
    (g := fun _ => ‖T φ g‖ / 2) (continuous_norm.comp (((T φ).continuous.comp (continuous_const_mul g)).sub continuous_const)) continuous_const).mem_nhds (by simpa using ne))) S
  set S' : Finset (Pl k) := S.erase v₀ with hS'
  have hS'S : (S' : Set (Pl k)) ⊆ (S : Set (Pl k)) := fun u hu => Finset.mem_of_mem_erase hu
  obtain ⟨Mϖ, hMϖ, hMϖ1⟩ := mod_v' (hb k) v₀
  have hMvpos : 0 < ‖pv v₀ Mv.val‖ := by
    have h2 : ‖pv v₀ Mv.val‖ * ‖pv v₀ (Mv⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    rcases (norm_nonneg (pv v₀ Mv.val)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h2; exact absurd h2 zero_ne_one
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hMvpos hMϖ1
  set M : (Ad k)ˣ := M₀ * Mϖ ^ r with hMdef
  have hX : IsModulus₂ {v₀} (Mϖ ^ r) := L_c69.isModulus_pow₂ hMϖ r
  have hle : ∀ u, ‖pv u M.val‖ ≤ ‖pv u M₀.val‖ := ForcedZeros_Lib_g2.nmul_le_left _ _ hX.2.1
  have hMv : ‖pv v₀ M.val‖ ≤ ‖pv v₀ Mv.val‖ := by
    refine (ForcedZeros_Lib_g2.nmul_le_right _ _ hM₀.2.1 v₀).trans ?_
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]; exact hr.le
  have hM : IsModulus₂ ((S : Set (Pl k)) ∪ {v₀}) M := L_c69.isModulus_mul ⟨hM₀.1, hM₀.2.1, fun u hu => hM₀.2.2 u fun h => hu (Or.inl h)⟩
    ⟨hX.1, hX.2.1, fun u hu => hX.2.2 u fun h => hu (Or.inr h)⟩
  have hU : ∀ y, Near S' ε M y → _ := fun y hy => hU₀ y (ForcedZeros_Lib_g2.near_mono hy hS'S hle)
  have atS : ∀ {y : G k n}, IsTrivialOff (S' : Set (Pl k)) y → IsTrivialOff (S : Set (Pl k)) y := fun h u hu => h u fun h' => hu (hS'S h')
  let U := {y : G k n | Near Set.univ (min ε (1 / 2)) M y}
  obtain ⟨_, _, -, mU⟩ := hv k n
  replace mU : MeasurableSet U := (mU _ M (lt_min e0 one_half_pos) (min_le_right _ _) ⟨hM.1, hM.2.1, fun _ e => (e trivial).elim⟩).1
  have l1 : Lev (↑S')ᶜ M φ := C.lev _ M φ φ.continuous fun v e0' y x hy => by
    by_cases hv0 : v = v₀
    · subst hv0; exact hLv y x (near_v hy hMv)
    have e : v ∉ (S : Set (Pl k)) := fun h => e0' (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hv0, h⟩))
    rw [C.ext y (finitePlaceEmbedding v (gv v y)) ((infinite_component_eq_one_of_near_zero hy).trans (C.jF v _).1.symm) fun w => if d : w = v then d ▸ (C.jF w _).2.1.symm else
      (hy.2.1 w d).trans ((C.jF v _).2.2 w d).symm]
    exact (hφ.2.2 v e).2.1 _ (hy.2.2 v).1 x
  have dec : ∀ y ∈ U, ∃ y', Near S' ε M y' ∧ glInfiniteComponent y' = glInfiniteComponent y ∧ RightTranslationOperator₂ y φ = RightTranslationOperator₂ y' φ := fun y hy => by
    obtain ⟨y', a1, a2⟩ := C.ex (glInfiniteComponent y) (fun v => if v ∈ S' then gv v y else 1) (.of_forall fun v => by
      split_ifs; exacts [(hy.2.2 v).1, one_mem _])
    refine ⟨y', ⟨a1 ▸ hy.1.trans (min_le_left _ _), fun v e => (a2 v).trans (if_neg e), fun v => ?_⟩, a1,
      BoundedContinuousFunction.ext fun x => Eq.trans (congrArg φ (by simp)) (l1 (y'⁻¹ * y) (x * y') ⟨by simp [a1], fun v e => by
        simp [a2, show v ∈ S' by simpa using e], fun v => ?_⟩)⟩ <;> simp only [map_mul, map_inv, a2] <;> split_ifs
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
    exact a3 ▸ (s2 φ).1 y' (atS a1.2.1) hφ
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
  have comm0 : ∀ y₁ y' : G k n, glInfiniteComponent y₁ = 1 → IsTrivialOff {v₀} y₁ → gv v₀ y' = 1 → y₁ * y' = y' * y₁ := fun y₁ y' b1 b2 b3 => by
    apply C.ext
    · rw [map_mul, map_mul, b1, one_mul, mul_one]
    · intro u
      by_cases hu : u = v₀
      · subst hu; rw [map_mul, map_mul, b3, one_mul, mul_one]
      · rw [map_mul, map_mul, b2 u hu, one_mul, mul_one]
  have v0S' : v₀ ∉ (S' : Set (Pl k)) := fun h => (Finset.mem_erase.1 (Finset.mem_coe.1 h)).1 rfl
  obtain ⟨⟨V2, cl2, hV2⟩, s3⟩ := hsp k n η S {v₀} a Mv fun v e => (hφ.2.2 v e).1
  have lv1 : Lev {v₀} Mv φ₁ := fun y₁ x hy₁ => by
    refine integral_congr_ae ((ae_restrict_mem mU).mono fun y hy => ?_)
    obtain ⟨y', a1, -, a3⟩ := dec y hy
    have e1 : ∀ z, φ (z * y) = φ (z * y') := fun z => congrFun (congrArg DFunLike.coe a3) z
    show φ (x * y₁ * y) = φ (x * y)
    rw [e1, e1, mul_assoc, comm0 y₁ y' (infinite_component_eq_one_of_near_zero hy₁) hy₁.2.1 (a1.2.1 v₀ v0S'), ← mul_assoc]
    exact hLv y₁ _ hy₁
  obtain ⟨-, w6⟩ := (hV2 w).1 (w3 V2 cl2 (fun y x b => (hV2 _).2 ⟨(s3 x).1 _ (fun v _ => (C.jE y).2 v) ((hV2 x).1 b).1,
    (s3 x).2 y ((hV2 x).1 b).2⟩) ((hV2 _).2 ⟨((hV _).1 m1).1, lv1⟩))
  let V3 : Submodule ℂ (AdelicBoundedContinuous k n) :=
    { carrier := {w | ∀ y, gv v₀ y = 1 → ∀ (t : (v₀.adicCompletion k)ˣ) (j : ℕ), Valued.v t.val = WithZero.exp (-(j : ℤ)) →
        T w (y * finitePlaceEmbedding v₀ (blockScalarDiagonal 1 t)) * (√(q v₀) : ℂ) ^ (j * (n - 1)) = α ^ j * T w y}
      add_mem' := fun {a b} ha hb y hy t j ht => by
        simp only [map_add, BoundedContinuousFunction.coe_add, Pi.add_apply]
        rw [add_mul, ha y hy t j ht, hb y hy t j ht]; ring
      zero_mem' := fun y _ t j _ => by simp
      smul_mem' := fun c' a ha y hy t j ht => by
        simp only [map_smul, BoundedContinuousFunction.coe_smul, smul_eq_mul]
        rw [mul_assoc, ha y hy t j ht]; ring }
  have cl3 : IsClosed (V3 : Set (AdelicBoundedContinuous k n)) := by
    have : (V3 : Set (AdelicBoundedContinuous k n)) = ⋂ y : G k n, ⋂ _ : gv v₀ y = 1, ⋂ t : (v₀.adicCompletion k)ˣ, ⋂ j : ℕ, ⋂ _ : Valued.v t.val = WithZero.exp (-(j : ℤ)),
        {w | T w (y * finitePlaceEmbedding v₀ (blockScalarDiagonal 1 t)) * (√(q v₀) : ℂ) ^ (j * (n - 1)) = α ^ j * T w y} := by
      ext w; simp only [Set.mem_iInter, Set.mem_setOf_eq]; rfl
    rw [this]
    refine isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun t => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_eq (((continuous_eval_const (F := AdelicBoundedContinuous k n) (y * finitePlaceEmbedding v₀ (blockScalarDiagonal 1 t))).comp T.continuous).mul continuous_const)
      (continuous_const.mul ((continuous_eval_const (F := AdelicBoundedContinuous k n) y).comp T.continuous))
  have m3 : φ₁ ∈ V3 := fun y₀ hy₀ t j ht => by
    rw [hT, cw 0 (Nat.zero_le _)]
    beta_reduce
    rw [← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae ((ae_restrict_mem mU).mono fun y hy => ?_)
    obtain ⟨y', a1, -, a3⟩ := dec y hy
    have e1 : ∀ z, co c 0 φ (z * y) = co c 0 φ (z * y') := fun z => by
      rw [← (h1 k n c).rt, ← (h1 k n c).rt, show (fun x => φ (x * y)) = fun x => φ (x * y') from congrArg DFunLike.coe a3]
    have hy'v := a1.2.1 v₀ v0S'
    beta_reduce
    rw [e1, e1, mul_assoc, comm0 (finitePlaceEmbedding v₀ (blockScalarDiagonal 1 t)) y' (C.jF v₀ _).1 (fun u hu => (C.jF v₀ _).2.2 u hu) hy'v, ← mul_assoc]
    exact hray (y₀ * y') (by rw [map_mul, hy₀, hy'v, mul_one]) t j ht
  have w7 := w3 V3 cl3 (fun y' x b y₀ hy₀ t j ht => by
    have e : ∀ z, T (pE k n y' x) z = T x (z * jE y') := fun z => by
      rw [hT, hT, ← (h1 k n c).rt 0 x (jE y') z]; rfl
    have hcm : finitePlaceEmbedding v₀ (blockScalarDiagonal 1 t) * jE y' = jE y' * finitePlaceEmbedding v₀ (blockScalarDiagonal 1 t) :=
      comm0 _ _ (C.jF v₀ _).1 (fun u hu => (C.jF v₀ _).2.2 u hu) ((C.jE y').2 v₀)
    rw [e, e, mul_assoc, hcm, ← mul_assoc]
    exact b _ (by rw [map_mul, hy₀, (C.jE y').2 v₀, one_mul]) t j ht) m3
  obtain ⟨M', hM'1, hM'2, hM'3⟩ := ForcedZeroOnePlaceSecond.exists_idele_trivial_at_place (hb k) v₀ M
  refine ⟨M', w, ⟨by rw [hM'1]; exact hM.1, fun u => ?_, fun u hu => ?_⟩, w4, fun y x hy => w5 y x (L_c69.near_univ hy fun u hu => by rw [hM'3 u hu]), w6, smooth_iff_orbit_smooth.2 w1, fun e => ?_,
    fun y₀ hy₀ t j ht => by have := w7 y₀ hy₀ t j ht; rwa [hT] at this⟩
  · by_cases hu : u = v₀
    · subst hu; rw [hM'2, norm_one]
    · rw [hM'3 u hu]; exact hM.2.1 u
  · by_cases hu0 : u = v₀
    · subst hu0; rw [hM'2, norm_one]
    · rw [hM'3 u hu0]
      refine hM.2.2 u fun h => ?_
      rcases h with h | h
      · exact hu (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hu0, h⟩))
      · exact hu0 h
  have := ((T (w - φ₁)).norm_coe_le_norm g).trans (T.le_of_opNorm_le T1 _)
  rw [map_sub, BoundedContinuousFunction.sub_apply, hT w, e, zero_sub, norm_neg] at this
  linarith [norm_pos_iff.2 n1]

end GeneralLinearForms.Proofs₂.ForcedZeroSmoothing
