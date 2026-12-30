import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.TemperedBlocks
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.PureVectors
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.HilbertModel
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.ArchimedeanHeight
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.ConeSections
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockParameterCone
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification EisensteinContinuation.N RankinSelbergTheory RankinSelbergTheory.WhittakerModels ArchimedeanWhittakerTheory.Coef
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {π : Cusp K (Fin m)}
theorem place' {𝕜 : Type} [RCLike 𝕜] {j0 : GL (Fin m) 𝕜 →* RankinSelbergTheory.ArchimedeanGL₃ K m} {p : RankinSelbergTheory.ArchimedeanGL₃ K m →* GL (Fin m) 𝕜} (P : InfinitePlaceEmbedding₂ j0 p) (D : Dat π)
    (h : D.s.re = 0) {E1 : URep (RankinSelbergTheory.ArchimedeanGL₃ K m)} (hE : JS' E1 (tE D h) ≠ ⊥) {χ : Fin m → 𝕜 → ℂ} (qc : ∀ i, LocalHarmonicAnalysis.Lr.IsQuasiCharacter₂ (χ i))
    {M : Submodule ℂ (GL (Fin m) 𝕜 → ℂ)} (le : M ≤ Submodule.span ℂ (principalSeriesKFinite χ)) (gk : IsGK M)
    (mp : Maps ((MonoidHom.inl _ _).comp j0) M π.1) :
    ∃ A : URep (GL (Fin m) 𝕜), BoundedIntertwiners A (ur E1) j0 ≠ ⊥ ∧ ∀ x : A.E, A.IsKFiniteVector (UnitaryMaximalCompact 𝕜 (Fin m) : Set _) x →
      ∃ f, f ∈ M ∧ Continuous f ∧ LocalHarmonicAnalysis.Lr.Eqv χ f ∧ ∀ y : A.E, A.IsKFiniteVector (UnitaryMaximalCompact 𝕜 (Fin m) : Set _) y →
        ∃ f₀, Continuous f₀ ∧ ∀ g, ⟪y, A.ρ g x⟫_ℂ = LocalHarmonicAnalysis.Lr.pr f₀ f g := by
  rw [span_principalSeriesKFinite] at le
  obtain ⟨A, c, c0, hA, T, t, t0⟩ := RankinSelbergTheory.RankinSelbergArchimedeanGL2.exists_arch_unitary_hom_ne_bot_and_maps P D h gk mp
  refine ⟨A, hom_down StrongMultiplicityOne₂.flI.toGen2 hE hA, fun x hx => ?_⟩
  obtain ⟨f, hf, hTf⟩ := LocalHarmonicAnalysis.Lr.G.onto gk (irrGK_range_coefficient A ch1 c0) t t0 _ ⟨⟨x, hx⟩, rfl⟩
  refine ⟨f, hf, LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG (le hf).1, (le hf).2.2, fun y hy => ?_⟩
  obtain ⟨f0, hf0, H⟩ := LocalHarmonicAnalysis.Lr.standardModule_coefficients LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv m A c χ M T c0 qc le gk t ⟨y, hy⟩
  exact ⟨f0, LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG (le hf0).1, H f hf ⟨x, hx⟩ hTf⟩
theorem exists_coefficient_eq_integral_fP {e u l z} {MR : RP K → Submodule ℂ (GL (Fin m) ℝ → ℂ)} {MC : CP K → Submodule ℂ (GL (Fin m) ℂ → ℂ)}
    (hR : ∀ w, MR w ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e w i) (u w i)) ∧ IsGK (MR w) ∧ Maps (jR w) (MR w) π.1)
    (hC : ∀ w, MC w ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chC (l w i) (z w i)) ∧ IsGK (MC w) ∧ Maps (jC w) (MC w) π.1)
    (D : Dat π) (h : D.s.re = 0) {E1 : URep (RankinSelbergTheory.ArchimedeanGL₃ K m)}
    (hE : JS' E1 (tE D h) ≠ ⊥) : ∃ (x : E1.E) (fR : RP K → GL (Fin m) ℝ → ℂ) (fC : CP K → GL (Fin m) ℂ → ℂ), x ≠ 0 ∧
      (∀ w, fR w ∈ MR w) ∧ Sect e l (u, z) (fP fR fC) ∧
      ∀ z' : E1.E, z' ≠ 0 → ∃ (U : E1.E) (F₀ : ArchimedeanMaximalCompact K m → ℂ), Continuous F₀ ∧ ⟪U, z'⟫_ℂ ≠ 0 ∧
        ∀ g, ⟪U, E1.ρ g x⟫_ℂ = ∫ k, F₀ k * fP fR fC (kI k * g) ∂μK K m := by
  choose AR hAR kR using fun w => place' (plR w) D h hE (fun i => LocalHarmonicAnalysis.Lr.C.qcR _ _) (hR w).1 (hR w).2.1 (hR w).2.2
  choose AC hAC kC using fun w => place' (plC w) D h hE (fun i => LocalHarmonicAnalysis.Lr.C.qcC _ _) (hC w).1 (hC w).2.1 (hC w).2.2
  have h0 : ∀ i, BoundedIntertwiners (ArchimedeanFactorRep AR AC i) (ur E1) (jj pS i) ≠ ⊥ := fun i => match i with
    | .inl w => by rw [jjR]; exact hAR w
    | .inr w => by rw [jjC]; exact hAC w
  have hS : ∀ i, Dense {b | (ArchimedeanFactorRep AR AC i).IsKFiniteVector (ArchimedeanCompactFactor i) b} := fun i => match i with
    | .inl w => WhittakerFunctionals.dense_kFinite_vectors (AR w) (UnitaryMaximalCompact ℝ (Fin m)) Loc.isCompact_unitaryMaximalCompact
    | .inr w => WhittakerFunctionals.dense_kFinite_vectors (AC w) (UnitaryMaximalCompact ℂ (Fin m)) Loc.isCompact_unitaryMaximalCompact
  have := E1.nontriv
  obtain ⟨z0, hz0⟩ := exists_ne (0 : E1.E)
  obtain ⟨a, ha, x, x0, hx, -⟩ := pure pS_surj hS h0 hz0
  choose fR hfM hfR using fun w => kR w (a (.inl w)) (ha (.inl w)).1
  choose fC hfMC hfC using fun w => kC w (a (.inr w)) (ha (.inr w)).1
  refine ⟨x, fR, fC, x0, hfM, sect_fP (fun w => ⟨(hfR w).1, (hfR w).2.1⟩) (fun w => ⟨(hfC w).1, (hfC w).2.1⟩),
    fun z' z0' => ?_⟩
  obtain ⟨b, hb, U, U0, hU, hUz⟩ := pure pS_surj hS h0 z0'
  choose f0R hf0R using fun w => (hfR w).2.2 (b (.inl w)) (hb (.inl w)).1
  choose f0C hf0C using fun w => (hfC w).2.2 (b (.inr w)) (hb (.inr w)).1
  obtain ⟨C, hC⟩ := exists_matrixCoefficient_eq_prod pS_surj (fun i => (ha i).2) (fun i => (hb i).2) hU hx
  refine ⟨U, fun k => C * ((∏ w, conj (f0R w (k.1 w).1)) * ∏ w, conj (f0C w (k.2 w).1)), ?_, hUz, fun g => ?_⟩
  · exact continuous_const.mul ((continuous_finsetProd _ fun w _ => Complex.continuous_conj.comp ((hf0R w).1.comp
      (continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)))).mul
      (continuous_finsetProd _ fun w _ => Complex.continuous_conj.comp ((hf0C w).1.comp
      (continuous_subtype_val.comp ((continuous_apply w).comp continuous_snd)))))
  · rw [← coef_prod]
    show ⟪U, E1.ρ (pS (sp g)) x⟫_ℂ = _
    rw [hC (sp g), Fintype.prod_sum_type]
    exact congrArg _ (congrArg₂ _ (Finset.prod_congr rfl fun w _ => (hf0R w).2 (g.1 w))
      (Finset.prod_congr rfl fun w _ => (hf0C w).2 (g.2 w)))
theorem blk_fP {k : RP K → Fin m → ℕ} {fR : RP K → GL (Fin m) ℝ → ℂ} {fC : CP K → GL (Fin m) ℂ → ℂ}
    (h : ∀ w, ∀ i j : Fin m, 0 < k w i → j.val = i.val + 1 → Loc.Four i j (k w i) (fR w)) : Blk k (fP fR fC) := by
  intro w i j hk hj r hr p g hp
  have e : ∀ θ : ℝ, fP fR fC ((jR w (r θ)).1 * g) * Complex.exp (-(p * θ * Complex.I)) =
      (((∏ w' ∈ Finset.univ.erase w, fR w' (g.1 w')) * ∏ w', fC w' (g.2 w'))) *
        (fR w (r θ * g.1 w) * Complex.exp (-(p * θ * Complex.I))) := fun θ => by
    have e1 : ((jR w (r θ)).1 * g).1 w = r θ * g.1 w := by
      show (Pi.mulSingle w (r θ) : RP K → GL (Fin m) ℝ) w * g.1 w = _
      rw [Pi.mulSingle_eq_same]
    have e2 : ∀ w' ∈ Finset.univ.erase w, ((jR w (r θ)).1 * g).1 w' = g.1 w' := fun w' hw => by
      show (Pi.mulSingle w (r θ) : RP K → GL (Fin m) ℝ) w' * g.1 w' = _
      rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hw), one_mul]
    have e3 : ∀ w', ((jR w (r θ)).1 * g).2 w' = g.2 w' := fun w' => by
      show (1 : GL (Fin m) ℂ) * g.2 w' = _
      rw [one_mul]
    have p1 : ∏ w', fR w' (((jR w (r θ)).1 * g).1 w') = fR w (r θ * g.1 w) * ∏ w' ∈ Finset.univ.erase w, fR w' (g.1 w') := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), e1]
      exact congrArg _ (Finset.prod_congr rfl fun w' hw => by rw [e2 w' hw])
    have p2 : ∏ w', fC w' (((jR w (r θ)).1 * g).2 w') = ∏ w', fC w' (g.2 w') :=
      Finset.prod_congr rfl fun w' _ => by rw [e3 w']
    simp only [fP]
    rw [p1, p2]
    ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, h w i j hk hj r hr p (g.1 w) hp, mul_zero]
end UnitaryWhittaker.BlockParameterCone
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockParameterCone
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification EisensteinContinuation.N RankinSelbergTheory RankinSelbergTheory.WhittakerModels ArchimedeanWhittakerTheory.Coef
open ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem r_cont {i j : Fin m} {r : ℝ → GL (Fin m) ℝ} (hr : ∀ θ, IsRot i j θ (r θ)) : Continuous r :=
  NumberFieldFlath.val_emb.continuous_iff.2 (continuous_matrix fun a b => by
    simp only [Function.comp, hr _ a b]; split_ifs <;> fun_prop)
theorem blk_smoothing (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K m)) [ν.IsHaarMeasure] {k : AutomorphicRepresentationsGL.RP K → Fin m → ℕ} {a} (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (AutomorphicRepresentationsGL.RP K) (CP K) m).Test a)
    {f : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ} (hf : Continuous f) (hb : Blk k f) : Blk k (sm ν a f) := by
  intro w i j hk hj r hr p g hp
  have hc := WhittakerModels.tc ha
  have rc := r_cont hr
  have Rc : Continuous fun θ : ℝ => (jR w (r θ)).1 := continuous_fst.comp ((NumberFieldFlath.continuous_realPlaceEmbedding₂ w).comp rc)
  set E : ℝ → ℂ := fun θ => Complex.exp (-(p * θ * Complex.I)) with hE
  have Ec : Continuous E := by fun_prop
  have hcont : Continuous fun q : ℝ × RankinSelbergTheory.ArchimedeanGL₃ K m => f ((jR w (r q.1)).1 * g * q.2) * E q.1 :=
    (hf.comp (((Rc.comp continuous_fst).mul continuous_const).mul continuous_snd)).mul (Ec.comp continuous_fst)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod hc.2).exists_bound_of_continuousOn hcont.continuousOn
  haveI : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, uIoc_of_le (by positivity)]; exact measure_Ioc_lt_top⟩
  have I : Integrable (Function.uncurry fun (θ : ℝ) h => a (rI h) * (f ((jR w (r θ)).1 * g * h) * E θ))
      ((volume.restrict (uIoc 0 (2 * Real.pi))).prod ν) := by
    refine Integrable.mono' (g := fun q => ‖a (rI q.2)‖ * C) ((hc.1.integrable_of_hasCompactSupport hc.2).norm.mul_const C
      |>.comp_snd _) ((hc.1.comp continuous_snd).mul hcont).aestronglyMeasurable ?_
    have m1 : ∀ᵐ q ∂((volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))).prod ν), q.1 ∈ uIoc (0 : ℝ) (2 * Real.pi) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)
    filter_upwards [m1] with q hq
    show ‖a (rI q.2) * (f ((jR w (r q.1)).1 * g * q.2) * E q.1)‖ ≤ ‖a (rI q.2)‖ * C
    rw [norm_mul]
    by_cases hq2 : q.2 ∈ tsupport fun h => a (rI h)
    · refine mul_le_mul_of_nonneg_left (hC q ⟨?_, hq2⟩) (norm_nonneg _)
      have := uIoc_subset_uIcc hq
      rwa [uIcc_of_le (by positivity)] at this
    · rw [image_eq_zero_of_notMem_tsupport hq2]; simp
  have e : ∀ θ : ℝ, sm ν a f ((jR w (r θ)).1 * g) * E θ = ∫ h, a (rI h) * (f ((jR w (r θ)).1 * g * h) * E θ) ∂ν := fun θ => by
    simp only [sm, ← integral_mul_const, mul_assoc]
  show ∫ θ in (0 : ℝ)..2 * Real.pi, sm ν a f ((jR w (r θ)).1 * g) * E θ = 0
  simp only [e]
  rw [intervalIntegral_integral_swap I]
  refine (integral_congr_ae (.of_forall fun h => ?_)).trans (integral_zero _ _)
  show ∫ θ in (0 : ℝ)..2 * Real.pi, a (rI h) * (f ((jR w (r θ)).1 * g * h) * E θ) = 0
  rw [intervalIntegral.integral_const_mul]
  have z : ∫ θ in (0 : ℝ)..2 * Real.pi, f ((jR w (r θ)).1 * g * h) * E θ = 0 := by
    have := hb w i j hk hj r hr p (g * h) hp
    simpa only [mul_assoc, hE] using this
  rw [z, mul_zero]
variable {ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {E1 : URep (RankinSelbergTheory.ArchimedeanGL₃ K m)}
theorem av {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {a : ArchimedeanMatrixAlgebra₂ K m → ℝ}
    (a1 : (glL (AutomorphicRepresentationsGL.RP K) (CP K) m).Test fun M => (a M : ℂ)) (a2 : ∀ M, 0 ≤ a M) (a3 : ∫ g, a (rI g) ∂ν = 1)
    {U : Set (RankinSelbergTheory.ArchimedeanGL₃ K m)} (a4 : ∀ g, a (rI g) ≠ 0 → g ∈ U) {f : RankinSelbergTheory.ArchimedeanGL₃ K m → B} (hf : Continuous f) {c : B} {δ : ℝ}
    (h : ∀ g ∈ U, ‖f g - c‖ ≤ δ) : ‖∫ g, ((a (rI g) : ℝ) : ℂ) • f g ∂ν - c‖ ≤ δ := by
  have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.isMulRightInvariant_archimedeanGL ν
  have ia : Integrable (fun g => a (rI g)) ν := by
    have h : Integrable (fun g => a ((glL (AutomorphicRepresentationsGL.RP K) (CP K) m).r g)) ν := by
      simpa using (a1.cont.integrable_of_hasCompactSupport (μ := ν) a1.2).re
    exact h
  have e : ∫ g, ((a (rI g) : ℝ) : ℂ) • f g ∂ν - c = ∫ g, ((a (rI g) : ℝ) : ℂ) • (f g - c) ∂ν := by
    have i1 : Integrable (fun g => ((a (rI g) : ℝ) : ℂ) • f g) ν := IntertwinerWhittakerLemmas.int_t (μ := ν) a1 hf
    have i2 : Integrable (fun g => ((a (rI g) : ℝ) : ℂ) • c) ν := IntertwinerWhittakerLemmas.int_t (μ := ν) a1 continuous_const
    simp only [smul_sub]
    rw [integral_sub i1 i2, integral_smul_const, integral_complex_ofReal, a3]
    simp
  rw [e]
  refine (norm_integral_le_of_norm_le (ia.mul_const δ) (.of_forall fun g => ?_)).trans_eq (by
    rw [integral_mul_const, a3, one_mul])
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (a2 _)]
  by_cases z : a (rI g) = 0
  · simp [z]
  · exact mul_le_mul_of_nonneg_left (h g (a4 g z)) (a2 _)
theorem ex2 {x : E1.E} (x0 : x ≠ 0) {v : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ} (hv : Continuous v) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, (glL (AutomorphicRepresentationsGL.RP K) (CP K) m).Test a ∧ ∫ g, a (rI g) • E1.ρ g x ∂ν ≠ 0 ∧ ∀ κ, ‖sm ν a v (kI κ) - v (kI κ)‖ ≤ ε := by
  have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.isMulRightInvariant_archimedeanGL ν
  have p1 : 0 < ‖x‖ := norm_pos_iff.2 x0
  have c1 : Continuous fun g => E1.ρ g x := E1.cont x
  have u1 : ∀ᶠ g in 𝓝 (1 : RankinSelbergTheory.ArchimedeanGL₃ K m), ‖E1.ρ g x - x‖ ≤ ‖x‖ / 2 :=
    ((c1.sub continuous_const).norm.tendsto' 1 0 (by simp)).eventually_le_const (by positivity)
  have u2 : ∀ᶠ g in 𝓝 (1 : RankinSelbergTheory.ArchimedeanGL₃ K m), ∀ κ ∈ (univ : Set (ArchimedeanMaximalCompact K m)), ‖v (kI κ * g) - v (kI κ)‖ ≤ ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun κ _ => ?_
    have cc : Continuous fun q : RankinSelbergTheory.ArchimedeanGL₃ K m × ArchimedeanMaximalCompact K m => ‖v (kI q.2 * q.1) - v (kI q.2)‖ :=
      ((hv.comp ((ckI.comp continuous_snd).mul continuous_fst)).sub (hv.comp (ckI.comp continuous_snd))).norm
    exact (cc.tendsto' (1, κ) 0 (by simp)).eventually_le_const hε
  obtain ⟨a, a1, a2, a3, a4⟩ := IntertwinerWhittakerLemmas.approx (glL (AutomorphicRepresentationsGL.RP K) (CP K) m) ν (u1.and u2)
  refine ⟨_, a1, fun z => ?_, fun κ => ?_⟩
  · have := av a1 a2 a3 a4 c1 (c := x) (δ := ‖x‖ / 2) fun g hg => hg.1
    have z' : ∫ g, ((a (rI g) : ℝ) : ℂ) • E1.ρ g x ∂ν = 0 := z
    rw [z', zero_sub, norm_neg] at this
    linarith
  · exact av a1 a2 a3 a4 (hv.comp (continuous_const.mul continuous_id)) (c := v (kI κ)) (δ := ε)
      fun g hg => hg.2 κ (mem_univ _)
theorem integral_eq_sm_mul (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K m)) (a : ArchimedeanMatrixAlgebra₂ K m → ℂ) (f F : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ)
    (g : RankinSelbergTheory.ArchimedeanGL₃ K m) (c : ℂ) (h : ∀ x, F x = f (g * x) * c) : ∫ x, a (rI x) * F x ∂ν = sm ν a f g * c := by
  unfold sm; simp only [h, ← mul_assoc]; exact integral_mul_const _ _
set_option maxHeartbeats 1000000 in
theorem coefBlk {π : Cusp K (Fin m)} {e u l z} {k : AutomorphicRepresentationsGL.RP K → Fin m → ℕ} {MR : AutomorphicRepresentationsGL.RP K → Submodule ℂ (GL (Fin m) ℝ → ℂ)}
    {MC : CP K → Submodule ℂ (GL (Fin m) ℂ → ℂ)}
    (hR : ∀ w, MR w ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e w i) (u w i)) ∧ IsGK (MR w) ∧ Maps (jR w) (MR w) π.1)
    (hC : ∀ w, MC w ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chC (l w i) (z w i)) ∧ IsGK (MC w) ∧ Maps (jC w) (MC w) π.1)
    (hfour : ∀ w, ∀ f ∈ MR w, ∀ i j : Fin m, 0 < k w i → j.val = i.val + 1 → Loc.Four i j (k w i) f)
    (hn : 0 < m) (hu : π.Unitary) {v : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ} (hv : Continuous v) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : G K m → ℂ) (f : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ) (a : ArchimedeanMatrixAlgebra₂ K m → ℂ) (w : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ) (W : _)
    (M : Measure (G1 K (Fin m))), IsSmoothBoundedCuspidal φ ∧ Sect e l (u, z) f ∧ (glL (AutomorphicRepresentationsGL.RP K) (CP K) m).Test a ∧ Continuous w ∧ w ≠ 0 ∧
    Fac false π w ∧ (∀ v, W v 1 = 1) ∧ (∀ g α, ∫ x, a (rI x) * PartialWhittakerCoefficient (χb K false) 1 φ (g * x, α) ∂ν = pW w W (g, α)) ∧
    IsFiniteMeasure M ∧ Blk k f ∧ (∀ κ, ‖sm ν a v (kI κ) - v (kI κ)‖ ≤ ε) ∧ ∀ κ : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ, Integrable κ ν → (∃ y : G K m, ∫ x, κ x * φ (y * (x, 1)) ∂ν ≠ 0) →
      ∃ (η : G1 K (Fin m) → ℂ) (F₀ : ArchimedeanMaximalCompact K m → ℂ), Integrable η M ∧ Continuous F₀ ∧
        (∀ g, ∫ y, φ (y.1 * (g, 1)) * η y ∂M = ∫ k, F₀ k * f (kI k * g) ∂μK K m) ∧
        ∫ y, (∫ x, κ x * φ (y.1 * (x, 1)) ∂ν) * η y ∂M ≠ 0 := by
  have hν : ν.IsHaarMeasure := inferInstance
  have sc : ScOf := _root_.RankinSelbergTheory.S1.scOf
  obtain ⟨D, h, W, M, Mm, fm, hL2⟩ := exists_hilbert_model_with_L2_pairing hn hu false ν
  obtain ⟨μ', _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨⟨E1, hE⟩, -⟩ := unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE D h) μ' ca
  obtain ⟨ip, P⟩ := (unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE D h) μ' ca).2 E1 (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  have := E1.nontriv
  obtain ⟨x1, hx1⟩ := exists_ne (0 : E1.E)
  obtain ⟨b0, tb, x0⟩ := ex_t (ν := ν) hx1
  obtain ⟨κ, a0, t0, n0⟩ := M.nz hn hE x0
  have hΛ := M.wf E1 κ
  have F := M.fac sc hn hu (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE) hΛ t0 n0
  obtain ⟨rp, hr⟩ := M.rp
  obtain ⟨lf, l0, hl⟩ := M.core hr sc hn hu hE hΛ t0 n0
  obtain ⟨Φ0, -, e0, -, w0⟩ := hl a0 _ t0
  obtain ⟨-, g2⟩ := fin_fac (b := false) P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩ l0 e0 n0 fun y k => by
    simpa only [inv_one, one_mul] using w0 y 1 k
  obtain ⟨W0, p0, q0⟩ := RankinSelbergTheory.CuspidalMatrixCoefficients.ex_one (b := false) (π := π) fun v => C4.ψf v ▸ (C4.gw (facEx sc) hn hu v).inv
  obtain ⟨y, hy⟩ := g2 W0 p0
  have y0 : ip y y ≠ 0 := fun zz => by
    have := P.pd.1 y (by rintro rfl; simpa [q0] using hy 1)
    rw [zz] at this; exact lt_irrefl _ this
  have y_injective : ∀ v, y.1 v = 0 → v = 0 := fun v hv => by
    have := P.inner_eq y y v v
    rw [hv, inner_zero_left, eq_comm, mul_eq_zero, or_iff_right y0] at this
    exact inner_self_eq_zero.1 this
  obtain ⟨x, fR, fC, xne, hfM, sx, hcoef⟩ := exists_coefficient_eq_integral_fP hR hC D h hE
  obtain ⟨fx, hfx⟩ : ∃ fx, fx = fP fR fC := ⟨_, rfl⟩
  rw [← hfx] at sx hcoef
  have bx : Blk k fx := hfx ▸ blk_fP fun w i j hk hj => hfour w _ (hfM w) i j hk hj
  obtain ⟨a1, t1, n1⟩ := ex_t (ν := ν) xne
  obtain ⟨a2, t2, n2⟩ := ex_t (ν := ν) n1
  obtain ⟨a3, t3, n3, q3⟩ := ex2 (ν := ν) n2 hv hε
  obtain ⟨x', hx'⟩ : ∃ x', x' = ∫ g, a1 (rI g) • E1.ρ g x ∂ν := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2, X2 = ∫ g, a2 (rI g) • E1.ρ g x' ∂ν := ⟨_, rfl⟩
  rw [← hx'] at n1 n2 n3
  rw [← hX2] at n2 n3
  obtain ⟨Φ, f1, -, f2, f3⟩ := hl a2 x' t2
  rw [← hX2] at f1
  have gd : Gd ν E1 x' := ⟨fun g => a1 (rI g), x, tc t1, hx'⟩
  obtain ⟨w0, hw0⟩ : ∃ w0 : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ, ∀ g, w0 g = W (archimedeanConvolutionOperator ν (tE D h) (fun y => a2 (rI (g⁻¹ * y))) (κ.1 x')) :=
    ⟨_, fun g => rfl⟩
  have cw0 : Continuous w0 := (F.2 a2 x' t2).1.congr fun g => (hw0 g).symm
  have key : ∀ y', ∃ ψ : π.1, IsSmoothBoundedCuspidal ψ.1 ∧ D.i ψ = y'.1 (∫ g, a3 (rI g) • E1.ρ g X2 ∂ν) ∧
      ∀ g k, PartialWhittakerCoefficient (χb K false) 1 ψ.1 (g, k) = sm ν a3 w0 g * lf (IntertwinerRepresentation E1 (tE D h) k y') := fun y' => by
    obtain ⟨ψ, e1, e2⟩ := M.conv _ (tc t3) (Φ y')
    obtain ⟨U, Uo, hU⟩ := (f2 (.inl gd) y').lev
    have hs : IsSmoothBoundedCuspidal (fun g => ∫ x, a3 (rI x) * (Φ y').1 (g * (x, 1)) ∂ν) := sc K m π hn hu ν hν _ (Φ y').2 U Uo hU a3 t3
    have e1' : ψ.1 = fun g => ∫ x, a3 (rI x) * (Φ y').1 (g * (x, 1)) ∂ν := e1
    refine ⟨ψ, by rw [e1']; exact hs, ?_, fun g k => ?_⟩
    · rw [e2, f1, oT_intertwiner_eq_integral y' (tc t3)]
    · have hw := WK_integral_mul_archimedean_convolution (χ := χb K false) (additiveCharacter_property false) ν (η := fun x => a3 (rI x)) (tc t3).1 (tc t3).2
        (φ := (Φ y').1) (π.cont (Φ y').2) 1 (g, k)
      rw [e1']
      refine hw.trans (integral_eq_sm_mul ν a3 w0 _ g _ fun x => ?_)
      have e4 : ((g, k) : G K m) * (x, 1) = (g * x, k) := Prod.ext rfl (mul_one k)
      exact (congrArg _ e4).trans ((f3 y' (g * x) k).trans (congrArg (· * _) (hw0 (g * x)).symm))
  obtain ⟨ψ3, -, i3, wk3⟩ := key y
  have wne : sm ν a3 w0 ≠ 0 := fun hw => by
    have z : ψ3 = 0 := Subtype.ext (eq_zero_of_WK_eq_zero hn (additiveCharacter_property false) ψ3.2 fun q => by
      rw [show q = (q.1, q.2) from rfl, wk3, hw]; simp)
    exact n3 (y_injective _ (i3.symm.trans (by rw [z, map_zero])))
  have fac : Fac false π (sm ν a3 w0) := fun W' hW' => by
    obtain ⟨y', hy'⟩ := g2 W' hW'
    obtain ⟨ψ, s, -, wk⟩ := key y'
    exact ⟨ψ.1, ψ.2, s, funext fun q => (wk q.1 q.2).trans (congrArg _ (hy' q.2))⟩
  refine ⟨(Φ y).1, sm ν a2 (sm ν a1 fx), a3, sm ν a3 w0, W0, Mm, f2 (.inl gd) y, section_smoothing ν (section_smoothing ν sx t1) t2, t3,
    continuous_smoothing ν t3 cw0, wne, fac, q0, fun g α => ?_, fm, blk_smoothing ν t2 (continuous_smoothing ν t1 sx.1) (blk_smoothing ν t1 sx.1 bx), q3, ?_⟩
  · exact integral_eq_sm_mul ν a3 w0 _ g _ fun x => (f3 y (g * x) α).trans (congrArg₂ (· * ·) (hw0 (g * x)).symm (hy α))
  refine kap D h hL2 y.1 y.2.1 y0 (P.inner_eq y y) (f2 (.inl gd) y) (f1 y) fun z' hz' => ?_
  obtain ⟨U, F₀, cF, Uz, hU⟩ := hcoef z' hz'
  refine ⟨U, F₀, cF, Uz, ?_⟩
  rw [hX2]
  refine coef_step cF (section_smoothing ν sx t1).1 t2 ?_
  rw [hx']
  exact coef_step cF sx.1 t1 hU
end UnitaryWhittaker.BlockParameterCone
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.BlockParameterCone
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ν : Measure (ArchimedeanGL₃ K (n + 1))} [SFinite ν]
theorem rep' (hK : KirillovOperatorKernel) (hC : CuspFunctionWhittakerInjectivity) (hν : ν.IsHaarMeasure) {π : Cusp K (Fin (n + 1))} {φ : G K (n + 1) → ℂ} {f : ArchimedeanGL₃ K (n + 1) → ℂ}
    {a : ArchimedeanMatrixAlgebra₂ K (n + 1) → ℂ} {w : ArchimedeanGL₃ K (n + 1) → ℂ} {W : _} {M : Measure (G1 K (Fin (n + 1)))} (hφ : IsSmoothBoundedCuspidal φ)
    (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) (n + 1)).Test a) (hwc : Continuous w) (hw0 : w ≠ 0) (hW1 : ∀ v, W v 1 = 1)
    (hrep : ∀ g α, ∫ x, a (rI x) * PartialWhittakerCoefficient (χb K false) 1 φ (g * x, α) ∂ν = pW w W (g, α)) (hM : IsFiniteMeasure M)
    (hη : ∀ κ : ArchimedeanGL₃ K (n + 1) → ℂ, Integrable κ ν → (∃ y : G K (n + 1), ∫ x, κ x * φ (y * (x, 1)) ∂ν ≠ 0) →
      ∃ (η : G1 K (Fin (n + 1)) → ℂ) (F₀ : ArchimedeanMaximalCompact K (n + 1) → ℂ), Integrable η M ∧ Continuous F₀ ∧
        (∀ g, ∫ y, φ (y.1 * (g, 1)) * η y ∂M = ∫ k, F₀ k * f (kI k * g) ∂μK K (n + 1)) ∧
        ∫ y, (∫ x, κ x * φ (y.1 * (x, 1)) ∂ν) * η y ∂M ≠ 0) :
    ∃ (Fk : ArchimedeanGL₃ K n → ℂ) (k : ArchimedeanGL₃ K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ) (F₀ : ArchimedeanMaximalCompact K (n + 1) → ℂ) (C₀ : ℂ),
      Measurable (Function.uncurry k) ∧
      (∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν ∧
        ∫ x, ‖k g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N) ∧
      (∀ W, Continuous W → IsPolynomiallyBounded W → IsArchimedeanUnipotentEquivariant false W → ∀ g h,
        RightConvolution₃ ν (k g) W (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * RightConvolution₃ ν (fun x => a (rI x)) W g) ∧
      Continuous F₀ ∧ ∀ g, w g = C₀ * ∫ x, k g x * cF F₀ f x ∂ν := by
  obtain ⟨Fk, Fk1, hk⟩ := hK K n false ν hν
  obtain ⟨k, hkm, hkd, hkW⟩ := hk a ha
  obtain ⟨B, hB0⟩ := hφ.bd 0
  have hB : ∀ g, ‖φ g‖ ≤ B := A1.RightDerivativesBounded.norm hB0
  have ik := int_k hkm hkd
  have wh : ∀ g h α, PartialWhittakerCoefficient (χb K false) 1 (psK ν (k g) φ) (archimedeanEmbedding (Nat.le_succ n) h, α) =
      Fk h * (w g * ∏ᶠ v, W v (Loc.cp v α)) := by
    intro g h α
    obtain ⟨c1, c2, c3, c4⟩ := whittaker_WK_norm_le hφ hB α
    rw [whittaker_kernelSmoothing_eq_integral (L2.ps_χb false) (ik g) hφ.cont hB]
    have := hkW _ c1 c2 c3 g h
    simp only [RightConvolution₃] at this
    simp only [Prod.mk_mul_mk, mul_one, this, hrep g α, pW]
  have key : ∀ g g0 y, w g0 * psK ν (k g) φ y = w g * psK ν (k g0) φ y := by
    intro g g0
    have i' : Integrable (fun x => w g0 * k g x - w g * k g0 x) ν := ((ik g).const_mul (w g0)).sub ((ik g0).const_mul (w g))
    have hz := hC K n false (psK ν (fun x => w g0 * k g x - w g * k g0 x) φ) (cuspidal_kernelSmoothing i' hφ.toCu hB) fun h α => by
      obtain ⟨c1, c2, c3, c4⟩ := whittaker_WK_norm_le hφ hB α
      rw [whittaker_kernelSmoothing_eq_integral (L2.ps_χb false) i' hφ.cont hB, integral_linear_combination_mul_bounded (ik g) (ik g0)
        ((c1.comp (continuous_const_mul (archimedeanEmbedding (Nat.le_succ n) h))).aestronglyMeasurable.congr (.of_forall fun x => by
          simp [Prod.mk_mul_mk]))
        (fun x => by simpa [Prod.mk_mul_mk] using c4 (archimedeanEmbedding (Nat.le_succ n) h * x)),
        ← whittaker_kernelSmoothing_eq_integral (L2.ps_χb false) (ik g) hφ.cont hB, ← whittaker_kernelSmoothing_eq_integral (L2.ps_χb false) (ik g0) hφ.cont hB, wh, wh]
      ring
    intro y
    have := congrFun hz y
    rw [psK_linear_combination hB hφ.cont (ik g) (ik g0)] at this
    simpa [sub_eq_zero] using this
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 hw0
  have hy : ∃ y, ∫ x, k g0 x * φ (y * (x, 1)) ∂ν ≠ 0 := by
    by_contra hc
    push Not at hc
    have z : psK ν (k g0) φ = 0 := funext hc
    have := wh g0 1 1
    rw [z, Fk1] at this
    simp only [map_one, hW1, finprod_one, mul_one, one_mul] at this
    exact hg0 (by rw [← this]; simp [PartialWhittakerCoefficient])
  have := hM
  obtain ⟨η, F₀, hηi, hF₀, hcη, hne⟩ := hη (k g0) (ik g0) hy
  have hI : ∀ g, ∫ y, psK ν (k g) φ y.1 * η y ∂M = ∫ x, k g x * cF F₀ f x ∂ν := fun g => by
    rw [fubini_kernel_convolution (ik g) hφ.cont hB M continuous_subtype_val.measurable hηi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [cF, ← hcη, ← integral_const_mul, mul_assoc]
  have hI' : ∀ g, w g0 * ∫ y, psK ν (k g) φ y.1 * η y ∂M = w g * ∫ y, psK ν (k g0) φ y.1 * η y ∂M := fun g => by
    simp only [← integral_const_mul, ← mul_assoc, key g g0]
  refine ⟨Fk, k, F₀, w g0 / ∫ x, k g0 x * cF F₀ f x ∂ν, hkm, hkd, hkW, hF₀, fun g => ?_⟩
  have h1 := hI' g
  rw [hI, hI] at h1
  have hne' : ∫ y, psK ν (k g0) φ y.1 * η y ∂M ≠ 0 := hne
  rw [hI] at hne'
  rw [div_mul_eq_mul_div, eq_div_iff hne', h1]
end UnitaryWhittaker.BlockParameterCone
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.BlockParameterCone
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem sup_K {f : ArchimedeanGL₃ K m → ℂ} (hf : Continuous f) : ∃ M : ℝ, ∀ κ, ‖f (kI κ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := ArchimedeanMaximalCompact K m)).exists_bound_of_continuousOn (hf.comp continuous_maximalCompactInclusion₂).continuousOn
  exact ⟨M, fun κ => hM κ (mem_univ _)⟩
theorem near_ne {lN : Measure (ArchUnipotent K m)} [SFinite lN] {μ : Par K m} {e l} {C : ℝ}
    (H : ∀ e l f (M : ℝ), Sect e l μ f → (∀ κ, ‖f (kI κ)‖ ≤ M) → ∀ g,
      Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) lN ∧ ∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lN ≤ C * M * phI μ g)
    {s v : ArchimedeanGL₃ K m → ℂ} (hs : Sect e l μ s) (hv : Sect e l μ v) {g₀ : ArchimedeanGL₃ K m} {ε : ℝ}
    (hε : ∀ κ, ‖s (kI κ) - v (kI κ)‖ ≤ ε) (small : C * ε * phI μ g₀ < ‖Jac lN v g₀‖) : Jac lN s g₀ ≠ 0 := by
  intro z
  obtain ⟨M₁, h₁⟩ := sup_K hs.1
  obtain ⟨M₂, h₂⟩ := sup_K hv.1
  have i₁ := (H e l s M₁ hs h₁ g₀).1
  have i₂ := (H e l v M₂ hv h₂ g₀).1
  have S : Sect e l μ fun x => 1 * s x - 1 * v x := sect_lin hs hv 1 1
  have b := H e l _ ε S (fun κ => by simpa using hε κ) g₀
  have e1 := jac_lin (lN := lN) i₁ i₂ 1 1
  rw [z] at e1
  have : ‖Jac lN v g₀‖ ≤ C * ε * phI μ g₀ := by
    have n1 : ‖Jac lN (fun x => 1 * s x - 1 * v x) g₀‖ ≤ ∫ u, ‖1 * s (ArchimedeanAntidiagonal K m * u.1 * g₀) - 1 * v (ArchimedeanAntidiagonal K m * u.1 * g₀)‖ ∂lN :=
      norm_integral_le_of_norm_le b.1.norm (.of_forall fun u => by
        rw [norm_mul, Complex.norm_conj, LocalIntegrandEulerProduct.norm_archimedeanCharacter, mul_one])
    rw [e1] at n1
    simpa using n1.trans b.2
  linarith
variable {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure]
theorem ex_b {w : ArchimedeanGL₃ K m → ℂ} (hw : Continuous w) {g₁ : ArchimedeanGL₃ K m} (h1 : w g₁ ≠ 0) :
    ∃ b, (glL (RP K) (CP K) m).Test b ∧ RightConvolution₃ ν (fun x => b (rI x)) w g₁ ≠ 0 := by
  have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.isMulRightInvariant_archimedeanGL ν
  have p1 : 0 < ‖w g₁‖ := norm_pos_iff.2 h1
  have c1 : Continuous fun x => w (g₁ * x) := hw.comp (continuous_const.mul continuous_id)
  have u1 : ∀ᶠ x in 𝓝 (1 : ArchimedeanGL₃ K m), ‖w (g₁ * x) - w g₁‖ ≤ ‖w g₁‖ / 2 :=
    ((c1.sub continuous_const).norm.tendsto' 1 0 (by simp)).eventually_le_const (by positivity)
  obtain ⟨a, a1, a2, a3, a4⟩ := LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.approx (glL (RP K) (CP K) m) ν u1
  refine ⟨_, a1, fun z => ?_⟩
  have := av a1 a2 a3 a4 c1 (c := w g₁) (δ := ‖w g₁‖ / 2) fun g hg => hg
  have z' : ∫ g, ((a (rI g) : ℝ) : ℂ) • w (g₁ * g) ∂ν = 0 := z
  rw [z', zero_sub, norm_neg] at this
  linarith
end UnitaryWhittaker.BlockParameterCone
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace BlockParameterCone
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R ArchimedeanWhittakerTheory.ArchimedeanHeightBounds UnitaryWhittaker.SectionKernelFamily
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem deep_t {ν : Measure (ArchimedeanGL₃ K (n + 1))} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {lN : Measure (ArchUnipotent K (n + 1))} [SFinite lN] {F₀ : ArchimedeanMaximalCompact K (n + 1) → ℂ} {f : ArchimedeanGL₃ K (n + 1) → ℂ}
    {k : ArchimedeanGL₃ K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ} {a : ArchimedeanMatrixAlgebra₂ K (n + 1) → ℂ} {Fk : ArchimedeanGL₃ K n → ℂ} {e l μ} {B0 Kb C : ℝ} {r : ℕ}
    (hkm : Measurable (Function.uncurry k))
    (hkd : ∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν ∧
      ∫ x, ‖k g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N)
    (ha : (glL (RP K) (CP K) (n + 1)).Test a)
    (hkW : ∀ W, Continuous W → IsPolynomiallyBounded W → IsArchimedeanUnipotentEquivariant false W → ∀ g h,
      RightConvolution₃ ν (k g) W (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * RightConvolution₃ ν (fun x => a (rI x)) W g)
    (hF₀c : Continuous F₀) (hF₀ : ∀ k, ‖F₀ k‖ ≤ B0) (hKb : ∀ k, ht (kI (K := K) (m := n + 1) k) ≤ Kb)
    (hJ : ∀ f', Sect (K := K) e l μ f' → Continuous (Jac lN f') ∧ IsArchimedeanUnipotentEquivariant false (Jac lN f') ∧ ∃ (C : ℝ) (r : ℕ), ∀ g,
      Integrable (fun u : ArchUnipotent K (n + 1) => f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)) lN ∧
        ∫ u, ‖f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)‖ ∂lN ≤ C * ht g ^ r)
    (hP : ∀ f', Sect (K := K) e l μ f' → (∀ h, Jac lN f' (archimedeanEmbedding (Nat.le_succ n) h) = 0) → f' = 0)
    (hf : Sect e l μ f) (hfb : ∀ g, ‖f g‖ ≤ C * ht g ^ r) :
    ∃ t : ℂ, ∀ g, ∫ x, k g x * cF F₀ f x ∂ν = t * Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g := by
  by_cases hz : ∃ g1, Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g1 ≠ 0
  · obtain ⟨g1, h1⟩ := hz
    refine ⟨(∫ x, k g1 x * cF F₀ f x ∂ν) / Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g1, fun g => ?_⟩
    have := rel hkm hkd ha hkW hF₀c hF₀ hKb hJ hP hf hfb hf hfb g g1
    field_simp
    exact this
  · push Not at hz
    refine ⟨0, fun g => ?_⟩
    obtain ⟨Jc, JN, CJ, rJ, hJb⟩ := hJ f hf
    have hkm' : AEStronglyMeasurable (k g) ν := (hkm.comp measurable_prodMk_left).aestronglyMeasurable
    have hkr : ∀ r, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν := fun r => by
      obtain ⟨_, _, h⟩ := hkd r; exact (h g).1
    have z : RightConvolution₃ ν (k g) f = 0 := hP _ (rk_sect hf hfb hkm' (hkr r)) fun h => by
      rw [jac_rk hf.1 hJb hkm' (hkr rJ), hkW _ Jc ⟨CJ, rJ, norm_jacquetIntegral_le_height_pow hJb⟩ JN g h,
        ← jac_rk hf.1 hJb (testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha 0).1 (testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha rJ).2, hz g, mul_zero]
    rw [fubini_kernel_maximalCompact hkm hF₀c hF₀ hKb hf.1 hfb g (hkr r), z]
    simp
end BlockParameterCone
open BlockParameterCone AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R ArchimedeanWhittakerTheory.ArchimedeanHeightBounds UnitaryWhittaker.SectionKernelFamily
set_option synthInstance.maxHeartbeats 200000
theorem coefficientFamily_of_jacquet : KirillovOperatorKernel → CuspFunctionWhittakerInjectivity → JacquetIntegralConeConvergence → PrincipalSeriesKirillovFaithful → JacquetGindikinKarpelevichOpenCone → BlockJacquetIntegralOfParity → NzB → TemperedCuspFormFamily := by
  intro hK hC hJP hIP h0 hB hNz K _ _ m ρ lN ν hm hu hT hlN hν
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  haveI := hν
  haveI := hlN
  obtain ⟨e, l, k, c, MR, MC, hBD, descentField1, hpar, hR, hCc⟩ := params ρ hT
  obtain ⟨c₁, v₀, hbp, hsv, -, hJv⟩ := hNz K (n + 1) lN e l k hlN hBD hpar
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, Jac lN v₀ g₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hJv (funext h)
  obtain ⟨C, hCb⟩ := jac_bd h0 lN hbp
  have hn : 0 < ‖Jac lN v₀ g₀‖ := norm_pos_iff.2 hg₀
  obtain ⟨P, hP⟩ : ∃ P, P = phI (bp k c₁) g₀ := ⟨_, rfl⟩
  have P0 : 0 ≤ P := hP ▸ phI_nonneg _ _
  have D0 : 0 < 2 * (|C| * P + 1) := by positivity
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = ‖Jac lN v₀ g₀‖ / (2 * (|C| * P + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := hεd ▸ div_pos hn D0
  have small : C * ε * phI (bp k c₁) g₀ < ‖Jac lN v₀ g₀‖ := by
    have e1 : ‖Jac lN v₀ g₀‖ = 2 * (ε * (|C| * P)) + 2 * ε := by
      rw [hεd]; field_simp
    have e2 : ε * (C * P) ≤ ε * (|C| * P) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) P0) hε.le
    have e3 : 0 ≤ ε * (|C| * P) := by positivity
    rw [← hP, e1, show C * ε * P = ε * (C * P) by ring]
    linarith
  obtain ⟨φ, f, a, w, Wv, M, hφ, hf, ha, hwc, hw0, hfac, hW1, hrep, hMf, hblk, hcl, hη⟩ :=
    coefBlk (ν := ν) (k := k) (π := ρ) (e := e) (u := (bp k c).1) (l := l) (z := (bp k c).2)
      (fun w => ⟨(hR w).1, (hR w).2.1, (hR w).2.2.1⟩) hCc (fun w => (hR w).2.2.2) n.succ_pos hu hsv.1 hε
  have hf' : Sect e l (bp k c) f := hf
  have hne : Jac lN (ArchimedeanWhittakerTheory.Coef.sm ν a v₀) g₀ ≠ 0 := near_ne hCb (ArchimedeanWhittakerTheory.Coef.section_smoothing ν hsv ha) hsv hcl small
  obtain ⟨Fk, kr, F₀, C₀, hkm, hkd, hkW, hF₀c, hwe⟩ := rep' (π := ρ) hK hC hν hφ ha hwc hw0 hW1 hrep hMf hη
  obtain ⟨B0, hB0⟩ := F0_bd hF₀c
  obtain ⟨Kb, hKb⟩ := exists_ht_kI_bound (K := K) (m := n + 1)
  obtain ⟨g₂, hg₂⟩ : ∃ g, w g ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (funext h)
  have hw' : ∫ x, kr g₂ x * cF F₀ f x ∂ν ≠ 0 := fun z => hg₂ (by rw [hwe, z, mul_zero])
  obtain ⟨d₁, hd₁⟩ := hJP K (n + 1) lN hlN
  obtain ⟨d₂, hd₂⟩ := hIP K n lN hlN
  have dJ : ∀ μ, Cone (max d₁ d₂) μ → ∀ f', Sect (K := K) e l μ f' → Continuous (Jac lN f') ∧ IsArchimedeanUnipotentEquivariant false (Jac lN f') ∧
      ∃ (C : ℝ) (r : ℕ), ∀ g, Integrable (fun u : ArchUnipotent K (n + 1) => f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)) lN ∧
        ∫ u, ‖f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)‖ ∂lN ≤ C * ht g ^ r :=
    fun μ h f' s => hd₁ e l μ f' (cone_mono h (le_max_left _ _)) s
  have dP : ∀ μ, Cone (max d₁ d₂) μ → ∀ f', Sect (K := K) e l μ f' → (∀ h, Jac lN f' (archimedeanEmbedding (Nat.le_succ n) h) = 0) → f' = 0 :=
    fun μ h f' s => hd₂ e l μ f' (cone_mono h (le_max_right _ _)) s
  obtain ⟨c₂, -, hbp₂, g₁, hJ₁⟩ := nz hB hlN hBD hf' hsv hbp hkm hkd ha hkW hF₀c
    ⟨max d₁ d₂, fun μ h => ⟨dJ μ h, dP μ h⟩⟩ hne hw'
  obtain ⟨b, tb, hb⟩ := ex_b (ν := ν) hwc hg₂
  have aF : Fa (Fl f (bp k c)) := fa_section_mul_Ph hf'
  obtain ⟨W0, hW0⟩ : ∃ W0 : Par K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ, W0 = fun μ g => C₀ * ∫ x, kr g x * cF F₀ (Fl f (bp k c) μ) x ∂ν := ⟨_, rfl⟩
  have hol : ∀ g, Differentiable ℂ fun μ => W0 μ g := fun g => by
    rw [hW0]; exact (w_hol hkm hkd aF.hol aF.c1 aF.bd hF₀c hB0 hKb g).const_mul C₀
  have hme : ∀ μ, Measurable (W0 μ) := fun μ => by
    obtain ⟨C', r, hr⟩ := aF.b1 μ
    rw [hW0]
    exact (w_meas hkm (continuous_extendedFunction hF₀c hB0 hKb (aF.c1 μ) hr)).const_mul C₀
  have hbd : ∀ R : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖W0 μ g‖ ≤ C * ht g ^ N := fun R => by
    obtain ⟨C', N, h⟩ := w_bd hkd aF.bd hB0 hKb R
    refine ⟨‖C₀‖ * C', N, fun μ hμ g => ?_⟩
    rw [hW0, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h μ hμ g) (norm_nonneg _)
  have deep : ∃ d : ℝ, ∀ μ, Cone d μ → ∃ t : ℂ, ∀ g, W0 μ g = t * Jac lN (SmoothedFlatTwist ν a f (bp k c) μ) g :=
    ⟨max d₁ d₂, fun μ h => by
      obtain ⟨C', r, hr⟩ := aF.b1 μ
      obtain ⟨t, ht⟩ := deep_t (f := Fl f (bp k c) μ) hkm hkd ha hkW hF₀c hB0 hKb (dJ μ h) (dP μ h) (sect_mul_Ph hf' μ) hr
      exact ⟨C₀ * t, fun g => by rw [hW0]; simp only; rw [ht g, mul_assoc]; rfl⟩⟩
  have WFc := wf_core (lN := lN) (ν := ν) h0 hJP hB hBD hpar hf' hblk ha tb hol hme hbd deep hbp₂ (g₁ := g₁) hJ₁
  have e0 : W0 (bp k c) = w := funext fun g => by
    have : Fl f (bp k c) (bp k c) = f := funext fun x => by simp [Fl, HolomorphicParameterIntegrals.archimedeanIwasawaPower_zero]
    rw [hW0]
    simp only
    rw [this, hwe]
  refine ⟨e, l, k, _, c, hBD, WFc, descentField1, hpar, ⟨fun v => ⟨MR v, (hR v).1, (hR v).2.1, (hR v).2.2.1⟩,
    fun v => ⟨MC v, (hCc v).1, (hCc v).2.1, (hCc v).2.2⟩⟩, fun z => ?_, ?_⟩
  · have := congrFun z g₂
    rw [e0] at this
    exact hb this
  · simp only [e0]
    exact RankinSelbergArchimedeanGL2.fac_op hu hfac (S1.goodOp_convolution tb)
end UnitaryWhittaker
end
end
