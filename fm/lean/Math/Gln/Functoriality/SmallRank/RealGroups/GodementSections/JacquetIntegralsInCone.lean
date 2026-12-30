import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalIntegrands
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.Injectivity
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.FourierInjectivity
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL genericUnipotentCharacter)
open LocalHarmonicAnalysis.Lr (gM gB)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

instance scR : SecondCountableTopology (GL (Fin m) ℝ) := LocalHarmonicAnalysis.NumberFieldFlath.val_emb.secondCountableTopology
instance scC : SecondCountableTopology (GL (Fin m) ℂ) := LocalHarmonicAnalysis.NumberFieldFlath.val_emb.secondCountableTopology
theorem continuous_maximalCompactInclusion : Continuous (kI : ArchimedeanMaximalCompact K m → ArchimedeanGL₃ K m) := by unfold kI; fun_prop
def IsBoundedOnMaximalCompact (f : ArchimedeanGL₃ K m → ℂ) (M : ℝ) : Prop := ∀ κ, ‖f (kI κ)‖ ≤ M
theorem exists_isBoundedOnMaximalCompact {f : ArchimedeanGL₃ K m → ℂ} (h : Continuous f) : ∃ M, IsBoundedOnMaximalCompact f M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (h.comp continuous_maximalCompactInclusion).continuousOn
  exact ⟨M, fun κ => hM κ trivial⟩
theorem IsBoundedOnMaximalCompact.nn {f : ArchimedeanGL₃ K m → ℂ} {M} (h : IsBoundedOnMaximalCompact f M) : 0 ≤ M := (norm_nonneg _).trans (h 1)
theorem continuous_archimedeanGauge (c : Par K m) : Continuous (phI c) :=
  (continuous_finsetProd _ fun w _ => (LocalHarmonicAnalysis.Lr.L.continuous_ph LocalHarmonicAnalysis.Lr.ext _).comp ((continuous_apply w).comp continuous_fst)).mul
    (continuous_finsetProd _ fun w _ => (LocalHarmonicAnalysis.Lr.L.continuous_ph LocalHarmonicAnalysis.Lr.ext _).comp ((continuous_apply w).comp continuous_snd))
theorem archimedeanGauge_pos (c : Par K m) (g) : 0 < phI c g :=
  mul_pos (Finset.prod_pos fun _ _ => LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _) (Finset.prod_pos fun _ _ => LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _)
theorem simpleRootSize_pos (g : ArchimedeanGL₃ K m) : 0 < simpleRootProduct g := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => by
  split_ifs
  · exact mul_pos (Finset.prod_pos fun w _ => by
      have := LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos (g.1 w) i; have := LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos (g.1 w) j; positivity) (Finset.prod_pos fun w _ => by
      have := LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos (g.2 w) i; have := LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos (g.2 w) j; positivity)
  · exact one_pos
section
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {μ : Par K m} {f f' : ArchimedeanGL₃ K m → ℂ}
theorem s_add (h : Sect e l μ f) (h' : Sect e l μ f') : Sect e l μ (f + f') :=
  ⟨h.1.add h'.1, fun b g hb => by simp only [Pi.add_apply, h.2 b g hb, h'.2 b g hb, mul_add]⟩
theorem s_smul (c : ℂ) (h : Sect e l μ f) : Sect e l μ (c • f) :=
  ⟨h.1.const_smul c, fun b g hb => by simp only [Pi.smul_apply, h.2 b g hb, smul_eq_mul]; ring⟩
theorem section_comp_mul_right (h : Sect e l μ f) (x) : Sect e l μ fun g => f (g * x) :=
  ⟨h.1.comp (continuous_id.mul continuous_const), fun b g hb => by simp only [mul_assoc, h.2 b _ hb]⟩
theorem rk_int {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {a F : ArchimedeanGL₃ K m → ℂ} (ha : Continuous a) (hc : HasCompactSupport a)
    (hF : Continuous F) (g) : Integrable (fun x => a x * F (g * x)) ν :=
  (ha.mul (hF.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hc.mul_right
theorem rk_cont {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {a F : ArchimedeanGL₃ K m → ℂ} (ha : Continuous a) (hc : HasCompactSupport a)
    (hF : Continuous F) : Continuous (RightConvolution₃ ν a F) := by
  have e : RightConvolution₃ ν a F = fun g => ∫ x in tsupport a, a x * F (g * x) ∂ν := funext fun g =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]).symm
  rw [e]
  exact continuous_parametric_integral_of_continuous (f := fun g x => a x * F (g * x))
    ((ha.comp continuous_snd).mul (hF.comp (continuous_fst.mul continuous_snd))) hc
theorem s_rk {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {a : ArchimedeanGL₃ K m → ℂ} (ha : Continuous a) (hc : HasCompactSupport a)
    (h : Sect e l μ f) : Sect e l μ (RightConvolution₃ ν a f) := ⟨rk_cont ha hc h.1, fun b g hb => by
  rw [RightConvolution₃, RightConvolution₃, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mul_assoc, h.2 b _ hb]; ring⟩
def JacquetIntegralBound (lN : Measure (ArchUnipotent K m)) (μ : Par K m) (C : ℝ) : Prop := ∀ e l f (M : ℝ), Sect e l μ f → IsBoundedOnMaximalCompact f M → ∀ g,
  Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) lN ∧ ∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lN ≤ C * M * phI μ g
variable {lN : Measure (ArchUnipotent K m)} [lN.IsHaarMeasure] {C : ℝ}
theorem cc : Continuous fun u : ArchUnipotent K m => conj (cb false u.1) :=
  Complex.continuous_conj.comp ((RankinSelbergTheory.A1.continuous_cb false).comp continuous_subtype_val)
theorem n1 (u : ArchUnipotent K m) : ‖conj (cb false u.1)‖ = 1 := by rw [RCLike.norm_conj, Jac.norm_unipotentCharacter]
theorem JacquetIntegralBound.int (J : JacquetIntegralBound lN μ C) (h : Sect e l μ f) (g) :
    Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g) * conj (cb false u.1)) lN := by
  obtain ⟨M, hM⟩ := exists_isBoundedOnMaximalCompact h.1
  exact (J e l f M h hM g).1.mul_bdd cc.aestronglyMeasurable (.of_forall fun u => (n1 u).le)
theorem JacquetIntegralBound.bd (J : JacquetIntegralBound lN μ C) (h : Sect e l μ f) {M} (hM : IsBoundedOnMaximalCompact f M) (g) : ‖Jac lN f g‖ ≤ C * M * phI μ g :=
  (norm_integral_le_integral_norm _).trans (by simpa only [norm_mul, n1, mul_one] using (J e l f M h hM g).2)
theorem JacquetIntegralBound.add (J : JacquetIntegralBound lN μ C) (h : Sect e l μ f) (h' : Sect e l μ f') : Jac lN (f + f') = Jac lN f + Jac lN f' :=
  funext fun g => by
    rw [Pi.add_apply, Jac, Jac, Jac, ← integral_add (J.int h g) (J.int h' g)]
    simp only [Pi.add_apply, add_mul]
theorem jac_smul (c : ℂ) (f : ArchimedeanGL₃ K m → ℂ) : Jac lN (c • f) = c • Jac lN f := funext fun g => by
  rw [Pi.smul_apply, Jac, Jac, smul_eq_mul, ← integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
theorem JacquetIntegralBound.cont (J : JacquetIntegralBound lN μ C) (h : Sect e l μ f) : Continuous (Jac lN f) := by
  refine continuous_iff_continuousAt.2 fun g₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  let F : C(ArchimedeanGL₃ K m × ArchimedeanMaximalCompact K m, ℂ) := ⟨fun p => f (kI p.2 * p.1), h.1.comp ((continuous_maximalCompactInclusion.comp continuous_snd).mul continuous_fst)⟩
  have c : Continuous fun g => C * ‖F.curry g - F.curry g₀‖ * phI μ 1 :=
    (continuous_const.mul (F.curry.continuous.sub continuous_const).norm).mul continuous_const
  have t := c.tendsto g₀
  rw [sub_self, norm_zero, mul_zero, zero_mul] at t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) t
  have s := s_add (section_comp_mul_right h g) (s_smul (-1) (section_comp_mul_right h g₀))
  have b := J.bd s (M := ‖F.curry g - F.curry g₀‖) (fun κ => by
    have := (F.curry g - F.curry g₀).norm_coe_le_norm κ
    simpa [F, sub_eq_add_neg] using this) 1
  rw [J.add (section_comp_mul_right h g) (s_smul (-1) (section_comp_mul_right h g₀)), jac_smul] at b
  simpa [Jac, sub_eq_add_neg] using b
theorem jac_ne (f : ArchimedeanGL₃ K m → ℂ) : IsArchimedeanUnipotentEquivariant false (Jac lN f) := by
  intro u hu g
  let v : ArchUnipotent K m := ⟨u, L1.mem_archimedeanUnipotent_iff.2 hu⟩
  have := L1.archimedeanUnipotent_haar_isMulRightInvariant lN
  have : MeasurableMul (ArchUnipotent K m) := ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
  have e := integral_mul_right_eq_self (μ := lN)
    (fun x : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * x.1 * g) * conj (cb false (x.1 * u⁻¹))) v
  have e2 : (fun x : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * (x * v).1 * g) * conj (cb false ((x * v).1 * u⁻¹))) =
      fun x : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * x.1 * (u * g)) * conj (cb false x.1) := funext fun x => by
    have : (x * v).1 = x.1 * u := rfl
    rw [this, mul_inv_cancel_right]; simp only [mul_assoc]
  rw [e2] at e
  rw [Jac, Jac, e, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show f (ArchimedeanAntidiagonal K m * x.1 * g) * conj (cb false (x.1 * u⁻¹)) = cb false u * (f (ArchimedeanAntidiagonal K m * x.1 * g) * conj (cb false x.1))
  rw [Jac.conj_unipotentCharacter_mul_inv (L1.mem_archimedeanUnipotent_iff.1 x.2) hu]
  ring
theorem JacquetIntegralBound.rk (J : JacquetIntegralBound lN μ C) (h : Sect e l μ f) {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {a : ArchimedeanGL₃ K m → ℂ} (ha : Continuous a)
    (hc : HasCompactSupport a) : Jac lN (RightConvolution₃ ν a f) = RightConvolution₃ ν a (Jac lN f) := funext fun g => by
  obtain ⟨M, hM⟩ := exists_isBoundedOnMaximalCompact h.1
  have c : Continuous fun p : ArchimedeanGL₃ K m × ArchUnipotent K m => a p.1 * (f (ArchimedeanAntidiagonal K m * p.2.1 * (g * p.1)) * conj (cb false p.2.1)) :=
    (ha.comp continuous_fst).mul ((h.1.comp (by fun_prop)).mul (cc.comp continuous_snd))
  have i : Integrable (Function.uncurry fun (x : ArchimedeanGL₃ K m) (u : ArchUnipotent K m) =>
      a x * (f (ArchimedeanAntidiagonal K m * u.1 * (g * x)) * conj (cb false u.1))) (ν.prod lN) := by
    refine (integrable_prod_iff c.aestronglyMeasurable).2 ⟨.of_forall fun x => (J.int h (g * x)).const_mul (a x), ?_⟩
    have j : Integrable (fun x => ‖a x‖ * (C * M * phI μ (g * x))) ν :=
      (ha.norm.mul (continuous_const.mul ((continuous_archimedeanGauge μ).comp (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport
        hc.norm.mul_right
    refine j.mono' c.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry, norm_mul, n1, mul_one, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (J e l f M h hM _).2 (norm_nonneg _)
  have := integral_integral_swap i
  simp only [integral_const_mul] at this
  rw [RightConvolution₃]
  refine Eq.trans ?_ this.symm
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [RightConvolution₃, ← integral_mul_const, mul_assoc]
end
structure IsBoundedSectionFunctional (S : (ArchimedeanGL₃ K m → ℂ) → Prop) (L : (ArchimedeanGL₃ K m → ℂ) → ℂ) : Prop where
  add : ∀ f g, S f → S g → L (f + g) = L f + L g
  smul : ∀ (c : ℂ) f, L (c • f) = c * L f
  bd : ∃ C : ℝ, ∀ f M, S f → IsBoundedOnMaximalCompact f M → ‖L f‖ ≤ C * M
theorem IsBoundedSectionFunctional.sub {S} {L L' : (ArchimedeanGL₃ K m → ℂ) → ℂ} (h : IsBoundedSectionFunctional S L) (h' : IsBoundedSectionFunctional S L') (γ : ℂ) : IsBoundedSectionFunctional S fun f => L f - γ * L' f where
  add f g a b := by rw [h.add f g a b, h'.add f g a b]; ring
  smul c f := by rw [h.smul, h'.smul]; ring
  bd := by
    obtain ⟨C, hC⟩ := h.bd
    obtain ⟨C', hC'⟩ := h'.bd
    refine ⟨C + ‖γ‖ * C', fun f M a b => (norm_sub_le _ _).trans ?_⟩
    rw [norm_mul, add_mul, mul_assoc]
    exact add_le_add (hC f M a b) (mul_le_mul_of_nonneg_left (hC' f M a b) (norm_nonneg _))
theorem IsBoundedSectionFunctional.int {X : Type} [MeasurableSpace X] {ν : Measure X} {S : (ArchimedeanGL₃ K m → ℂ) → Prop} {A : (ArchimedeanGL₃ K m → ℂ) → X → ℂ} {H : X → ℝ}
    (hS : ∀ f, S f → Continuous f) (add : ∀ f g, S f → S g → ∀ x, A (f + g) x = A f x + A g x)
    (smul : ∀ (c : ℂ) f x, A (c • f) x = c * A f x) (ms : ∀ f, S f → AEStronglyMeasurable (A f) ν) (hH : Integrable H ν)
    (bd : ∀ f M, S f → IsBoundedOnMaximalCompact f M → ∀ x, ‖A f x‖ ≤ M * H x) : IsBoundedSectionFunctional S fun f => ∫ x, A f x ∂ν := by
  have i : ∀ f, S f → Integrable (A f) ν := fun f a => by
    obtain ⟨M, hM⟩ := exists_isBoundedOnMaximalCompact (hS f a)
    exact (hH.const_mul M).mono' (ms f a) (.of_forall (bd f M a hM))
  refine ⟨fun f g a b => ?_, fun c f => ?_, ∫ x, H x ∂ν, fun f M a b => ?_⟩
  · simp only [add f g a b, integral_add (i f a) (i g b)]
  · simp only [smul, integral_const_mul]
  · rw [mul_comm, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hH.const_mul M) (.of_forall (bd f M a b))
theorem IsBoundedSectionFunctional.dens {e l} {μ : Par K m} {L} (h : IsBoundedSectionFunctional (Sect e l μ) L) {D : Set (ArchimedeanGL₃ K m → ℂ)} (hD : ∀ f ∈ D, Sect e l μ f ∧ L f = 0)
    {f} (hf : Sect e l μ f) (d : ∀ ε > (0 : ℝ), ∃ f₀ ∈ Submodule.span ℂ D, IsBoundedOnMaximalCompact (f + (-1 : ℂ) • f₀) ε) : L f = 0 := by
  have s : ∀ f₀ ∈ Submodule.span ℂ D, Sect e l μ f₀ ∧ L f₀ = 0 := fun f₀ h₀ => by
    induction h₀ using Submodule.span_induction with
    | mem x hx => exact hD x hx
    | zero => exact ⟨by simpa using s_smul 0 hf, by simpa using h.smul 0 f⟩
    | add x y _ _ a b => exact ⟨s_add a.1 b.1, by rw [h.add _ _ a.1 b.1, a.2, b.2, add_zero]⟩
    | smul c x _ a => exact ⟨s_smul c a.1, by rw [h.smul, a.2, mul_zero]⟩
  obtain ⟨C, hC⟩ := h.bd
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e0 => ?_)
  obtain ⟨f₀, a, b⟩ := d (ε / (|C| + 1)) (by positivity)
  have := hC _ _ (s_add hf (s_smul (-1) (s f₀ a).1)) b
  rw [h.add _ _ hf (s_smul (-1) (s f₀ a).1), h.smul, (s f₀ a).2, mul_zero, add_zero] at this
  refine this.trans ?_
  rw [zero_add, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self C]
end ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL genericUnipotentCharacter)
open LocalHarmonicAnalysis.Lr (gM gB)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem toGL_alternatingDiagonal_val : (toGL (diagonal fun i : Fin m => (-1 : K) ^ i.val)).val = diagonal fun i : Fin m => (-1 : K) ^ i.val :=
  Classical.epsilon_spec (p := fun g : GL (Fin m) K => g.val = diagonal fun i : Fin m => (-1 : K) ^ i.val)
    ⟨GeneralLinearGroup.mkOfDetNeZero (diagonal fun i : Fin m => (-1 : K) ^ i.val) (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => by simp), rfl⟩
theorem alternatingDiagonal_fst (w) : ((eI K m).1 w).val = diagonal fun i : Fin m => (-1 : ℝ) ^ i.val := by
  show (toGL (diagonal fun i : Fin m => (-1 : K) ^ i.val)).val.map (reE w) = _
  rw [toGL_alternatingDiagonal_val, diagonal_map (map_zero _)]; simp
theorem alternatingDiagonal_snd (w) : ((eI K m).2 w).val = diagonal fun i : Fin m => (-1 : ℂ) ^ i.val := by
  show (toGL (diagonal fun i : Fin m => (-1 : K) ^ i.val)).val.map (coE w) = _
  rw [toGL_alternatingDiagonal_val, diagonal_map (map_zero _)]; simp
theorem generalLinearGroup_map_neg_one {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : GeneralLinearGroup.map f (-1 : GL (Fin m) A) = -1 :=
  Units.ext (by ext i j; simp [Matrix.one_apply, apply_ite f])
theorem archimedeanSign_fst (w) : (TotallyRealFunctoriality.sgI K m).1 w = (-1) ^ m := by
  show GeneralLinearGroup.map (reE w) _ = _
  rw [map_pow, generalLinearGroup_map_neg_one]
theorem archimedeanSign_snd (w) : (TotallyRealFunctoriality.sgI K m).2 w = (-1) ^ m := by
  show GeneralLinearGroup.map (coE w) _ = _
  rw [map_pow, generalLinearGroup_map_neg_one]
theorem archimedeanInvTranspose_fst (g : ArchimedeanGL₃ K m) (w) : (tI g).1 w = GodementSections.tr (g.1 w) := Units.ext (Matrix.ext fun i j => rfl)
theorem archimedeanInvTranspose_snd (g : ArchimedeanGL₃ K m) (w) : (tI g).2 w = GodementSections.tr (g.2 w) := Units.ext (Matrix.ext fun i j => rfl)
theorem continuous_archimedeanInvTranspose : Continuous (tI : ArchimedeanGL₃ K m → ArchimedeanGL₃ K m) :=
  continuous_fst.comp (RankinSelbergTheory.continuous_adelicInvTranspose.comp (continuous_id.prodMk continuous_const))
theorem dI_neg_one_pow_mul {𝕜 : Type} [RCLike 𝕜] (k : ℕ) (g : GL (Fin m) 𝕜) : LocalHarmonicAnalysis.Lr.dI ((-1) ^ k * g) = LocalHarmonicAnalysis.Lr.dI g := by
  rcases neg_one_pow_eq_or (GL (Fin m) 𝕜) k with h | h <;> rw [h]
  · rw [one_mul]
  · exact dI_mul_left_of_norm_diag_eq_one (e := (-1 : GL (Fin m) 𝕜)) blockTriangular_one.neg (fun a => by simp) g
theorem dI_diagonal_neg_one_pow_mul {𝕜 : Type} [RCLike 𝕜] {e : GL (Fin m) 𝕜} (h : e.val = diagonal fun i : Fin m => (-1 : 𝕜) ^ i.val) (g) :
    LocalHarmonicAnalysis.Lr.dI (e * g) = LocalHarmonicAnalysis.Lr.dI g := dI_mul_left_of_norm_diag_eq_one (h ▸ blockTriangular_diagonal _) (fun a => by simp [h]) g
theorem gauge_simpleRootSize_alternatingDiagonal_mul (c : Par K m) (g) : phI c (eI K m * g) = phI c g ∧ simpleRootProduct (eI K m * g) = simpleRootProduct g := by
  simp only [phI, simpleRootProduct, LocalHarmonicAnalysis.Lr.ph, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, dI_diagonal_neg_one_pow_mul (alternatingDiagonal_fst _), dI_diagonal_neg_one_pow_mul (alternatingDiagonal_snd _), and_self]
theorem phI_sgI_mul (c : Par K m) (g) : phI c (TotallyRealFunctoriality.sgI K m * g) = phI c g := by
  simp only [phI, LocalHarmonicAnalysis.Lr.ph, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, archimedeanSign_fst, archimedeanSign_snd, dI_neg_one_pow_mul]
structure IsGaugedSectionOperator (S : (ArchimedeanGL₃ K m → ℂ) → Prop) (A : (ArchimedeanGL₃ K m → ℂ) → ArchimedeanGL₃ K m → ℂ) (Ω : ArchimedeanGL₃ K m → ℝ) : Prop where
  sc : ∀ f, S f → Continuous f
  add : ∀ f g, S f → S g → A (f + g) = A f + A g
  smul : ∀ (c : ℂ) f, A (c • f) = c • A f
  cont : ∀ f, S f → Continuous (A f)
  bd : ∃ C : ℝ, ∀ f M, S f → IsBoundedOnMaximalCompact f M → ∀ g, ‖A f g‖ ≤ C * M * Ω g
theorem IsGaugedSectionOperator.comp {S A} {Ω Ω' : ArchimedeanGL₃ K m → ℝ} (h : IsGaugedSectionOperator S A Ω) {τ : ArchimedeanGL₃ K m → ArchimedeanGL₃ K m} (c : Continuous τ) (e : ∀ g, Ω (τ g) = Ω' g) :
    IsGaugedSectionOperator S (fun f g => A f (τ g)) Ω' where
  sc := h.sc
  add f g a b := by rw [h.add f g a b]; rfl
  smul c f := by rw [h.smul]; rfl
  cont f a := (h.cont f a).comp c
  bd := let ⟨C, hC⟩ := h.bd; ⟨C, fun f M a b g => e g ▸ hC f M a b _⟩
theorem continuous_archimedeanAbsDet_cpow (z : ℂ) : Continuous fun h : ArchimedeanGL₃ K n => (adI h : ℂ) ^ z :=
  (Complex.continuous_ofReal.comp LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂).cpow continuous_const fun h => Or.inl (by simpa using LocalIntegrandEulerProduct.archimedeanAbsDet_pos h)
theorem zetaIntegral_isBoundedSectionFunctional {S A Ω S' B Ω'} {ν : Measure (ArchimedeanGL₃ K n)} {s : ℂ} (h : IsGaugedSectionOperator (m := n + 1) S A Ω) (h' : IsGaugedSectionOperator (m := n) S' B Ω')
    (i : Integrable (fun h => Ω (archimedeanEmbedding n.le_succ h) * Ω' h * adI h ^ (s.re - 1 / 2)) ν) :
    (∀ f', S' f' → IsBoundedSectionFunctional S fun f => PsI ν (A f) (B f') s) ∧ ∀ f, S f → IsBoundedSectionFunctional S' fun f' => PsI ν (A f) (B f') s := by
  obtain ⟨C, hC⟩ := h.bd
  obtain ⟨C', hC'⟩ := h'.bd
  have ms : ∀ f f', S f → S' f' → AEStronglyMeasurable
      (fun x => A f (archimedeanEmbedding n.le_succ x) * B f' x * (adI x : ℂ) ^ (s - 1 / 2)) ν := fun f f' a b =>
    ((((h.cont f a).comp (JacquetIntegralInjectivity.continuous_archimedeanEmbedding₂ _)).mul (h'.cont f' b)).mul (continuous_archimedeanAbsDet_cpow _)).aestronglyMeasurable
  have bd : ∀ f f' M M', S f → S' f' → IsBoundedOnMaximalCompact f M → IsBoundedOnMaximalCompact f' M' → ∀ x, ‖A f (archimedeanEmbedding n.le_succ x) * B f' x * (adI x : ℂ) ^ (s - 1 / 2)‖ ≤
      C * M * (C' * M') * (Ω (archimedeanEmbedding n.le_succ x) * Ω' x * adI x ^ (s.re - 1 / 2)) := fun f f' M M' a b p q x => by
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (LocalIntegrandEulerProduct.archimedeanAbsDet_pos x), show (s - 1 / 2).re = s.re - 1 / 2 by simp]
    have p1 := hC f M a p (archimedeanEmbedding n.le_succ x)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul p1 (hC' f' M' b q x) (norm_nonneg _) ((norm_nonneg _).trans p1))
      (Real.rpow_nonneg (LocalIntegrandEulerProduct.archimedeanAbsDet_pos x).le _)).trans (le_of_eq (by ring))
  refine ⟨fun f' b => ?_, fun f a => ?_⟩
  · obtain ⟨M', q⟩ := exists_isBoundedOnMaximalCompact (h'.sc f' b)
    refine IsBoundedSectionFunctional.int (A := fun f x => A f (archimedeanEmbedding n.le_succ x) * B f' x * (adI x : ℂ) ^ (s - 1 / 2)) h.sc (fun f g a a' x => ?_)
      (fun c f x => ?_) (fun f a => ms f f' a b) (i.const_mul (C * (C' * M'))) fun f M a p x =>
        (bd f f' M M' a b p q x).trans (le_of_eq (by ring))
    · simp only [h.add f g a a', Pi.add_apply, add_mul]
    · simp only [h.smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · obtain ⟨M, p⟩ := exists_isBoundedOnMaximalCompact (h.sc f a)
    refine IsBoundedSectionFunctional.int (A := fun f' x => A f (archimedeanEmbedding n.le_succ x) * B f' x * (adI x : ℂ) ^ (s - 1 / 2)) h'.sc (fun f g a a' x => ?_)
      (fun c f x => ?_) (fun f' b => ms f f' a b) (i.const_mul (C * M * C')) fun f' M' b q x =>
        (bd f f' M M' a b p q x).trans (le_of_eq (by ring))
    · simp only [h'.add f g a a', Pi.add_apply, add_mul, mul_add]
    · simp only [h'.smul, Pi.smul_apply, smul_eq_mul]; ring
section
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {μ : Par K m} {lN : Measure (ArchUnipotent K m)} [lN.IsHaarMeasure] {C : ℝ}
theorem lo_jac (J : JacquetIntegralBound lN μ C) : IsGaugedSectionOperator (Sect e l μ) (Jac lN) (phI μ) :=
  ⟨fun _ h => h.1, fun _ _ a b => J.add a b, jac_smul, fun _ h => J.cont h, C, fun _ _ a b => J.bd a b⟩
theorem lo_rk (hD : Dec) (J : JacquetIntegralBound lN μ C) {ν : Measure (ArchimedeanGL₃ K m)} [hν : ν.IsHaarMeasure] {a} (ha : (glL (RP K) (CP K) m).Test a)
    (N : ℕ) : IsGaugedSectionOperator (Sect e l μ) (fun f => Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f)) fun g => phI μ g / simpleRootProduct g ^ N := by
  have c : Continuous fun x : ArchimedeanGL₃ K m => a (rI x) := ha.cont
  have k : HasCompactSupport fun x : ArchimedeanGL₃ K m => a (rI x) := ha.2
  refine ⟨fun _ h => h.1, fun f g p q => ?_, fun z f => ?_, fun f h => J.cont (s_rk c k h), ?_⟩
  · rw [← J.add (s_rk c k p) (s_rk c k q)]
    congr 1; funext x
    rw [Pi.add_apply, RightConvolution₃, RightConvolution₃, RightConvolution₃, ← integral_add (rk_int c k p.1 x) (rk_int c k q.1 x)]
    simp only [Pi.add_apply, mul_add]
  · rw [← jac_smul]
    congr 1; funext x
    rw [Pi.smul_apply, RightConvolution₃, RightConvolution₃, smul_eq_mul, ← integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  · obtain ⟨D, hD⟩ := hD K m ν a false μ N hν ha
    refine ⟨D * C, fun f M p q g => ?_⟩
    rw [J.rk p c k, ← mul_div_assoc, le_div_iff₀ (pow_pos (simpleRootSize_pos g) N), mul_assoc D]
    exact hD _ _ (J.cont p) (jac_ne f) (J.bd p q) g
end
def FunctionalEquationDefect (lN : Measure (ArchUnipotent K (n + 1))) (lN' : Measure (ArchUnipotent K n)) (ν : Measure (ArchimedeanGL₃ K (n + 1))) (νs : Measure (ArchimedeanGL₃ K n))
    (a : ArchimedeanGL₃ K (n + 1) → ℂ) (s γ : ℂ) (f : ArchimedeanGL₃ K (n + 1) → ℂ) (f' : ArchimedeanGL₃ K n → ℂ) : ℂ :=
  DualZetaIntegral₃ νs (fun g => Jac lN (RightConvolution₃ ν a f) (eI K (n + 1) * g)) (Jac lN' f') (1 - s) -
    γ * PsI νs (fun g => Jac lN (RightConvolution₃ ν a f) (eI K (n + 1) * g)) (Jac lN' f') s
theorem functionalEquationDefect_isBoundedSectionFunctional (hD : Dec) (hC : Conv) {lN : Measure (ArchUnipotent K (n + 1))} {lN' : Measure (ArchUnipotent K n)} {ν : Measure (ArchimedeanGL₃ K (n + 1))}
    {νs : Measure (ArchimedeanGL₃ K n)} [lN.IsHaarMeasure] [lN'.IsHaarMeasure] [ν.IsHaarMeasure] (hs : IsSec νs) {e l μ e' l' μ' C C' a} {s : ℂ}
    (J : JacquetIntegralBound lN μ C) (J' : JacquetIntegralBound lN' μ' C') (ha : (glL (RP K) (CP K) (n + 1)).Test a) (h : Str 0 1 s μ μ') (γ : ℂ) :
    (∀ f', Sect e' l' μ' f' → IsBoundedSectionFunctional (Sect e l μ) fun f => FunctionalEquationDefect lN lN' ν νs (fun x => a (rI x)) s γ f f') ∧
      ∀ f, Sect e l μ f → IsBoundedSectionFunctional (Sect e' l' μ') fun f' => FunctionalEquationDefect lN lN' ν νs (fun x => a (rI x)) s γ f f' := by
  obtain ⟨c1, -, c3⟩ := hC K n νs hs
  have t : ∀ x : ℝ, ((0 : EReal) < x ∧ (x : EReal) < 1) ↔ (0 < x ∧ x < 1) := fun x => by
    rw [EReal.coe_pos, ← EReal.coe_one, EReal.coe_lt_coe_iff]
  obtain ⟨N, i⟩ := c1 μ μ' s.re fun i j => ⟨fun w => ⟨by simpa using ((h i j).1 w).1, EReal.coe_lt_top _⟩,
    fun w => ⟨by simpa using ((h i j).2 w).1, EReal.coe_lt_top _⟩⟩
  obtain ⟨N', i'⟩ := c1 (fun w i => -μ.1 w i.rev, fun w i => -μ.2 w i.rev) (fun w i => -μ'.1 w i.rev, fun w i => -μ'.2 w i.rev)
    (1 - s).re fun i j => ⟨fun w => ⟨by
      have := ((t _).1 ((h i.rev j.rev).1 w)).2
      rw [EReal.coe_pos]; simp at this ⊢; linarith, EReal.coe_lt_top _⟩, fun w => ⟨by
      have := ((t _).1 ((h i.rev j.rev).2 w)).2
      rw [EReal.coe_pos]; simp at this ⊢; linarith, EReal.coe_lt_top _⟩⟩
  have A := fun N => (lo_rk (e := e) (l := l) (ν := ν) hD J ha N).comp (τ := fun g => eI K (n + 1) * g)
    (Ω' := fun g => phI μ g / simpleRootProduct g ^ N) (continuous_const.mul continuous_id) fun g => by
      simp only [(gauge_simpleRootSize_alternatingDiagonal_mul μ g).1, (gauge_simpleRootSize_alternatingDiagonal_mul μ g).2]
  have B := lo_jac (e := e') (l := l') J'
  have P := zetaIntegral_isBoundedSectionFunctional (A N) B i
  have Q := zetaIntegral_isBoundedSectionFunctional ((A N').comp (τ := fun g => ArchimedeanAntidiagonal K (n + 1) * tI g) (continuous_const.mul continuous_archimedeanInvTranspose) fun g => by
      rw [(c3 _ μ g).1, (c3 _ μ g).2])
    (B.comp (τ := fun g => ArchimedeanAntidiagonal K n * tI (TotallyRealFunctoriality.sgI K n * g)) (continuous_const.mul (continuous_archimedeanInvTranspose.comp (continuous_const.mul continuous_id)))
      fun g => by rw [(c3 _ μ' _).1, phI_sgI_mul]) i'
  exact ⟨fun f' b => (Q.1 f' b).sub (P.1 f' b) γ, fun f b => (Q.2 f b).sub (P.2 f b) γ⟩
end ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL genericUnipotentCharacter)
open LocalHarmonicAnalysis.Lr (gM gB)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

open LocalHarmonicAnalysis.Lr (dk)
def ProductOverInfinitePlaces (F : RP K → LocalHarmonicAnalysis.Lr.G ℝ m → ℂ) (F' : CP K → LocalHarmonicAnalysis.Lr.G ℂ m → ℂ) (g : ArchimedeanGL₃ K m) : ℂ := (∏ w, F w (g.1 w)) * ∏ w, F' w (g.2 w)
theorem antidiagonal_mul_antidiagonal_mul (g : ArchimedeanGL₃ K m) : ArchimedeanAntidiagonal K m * (ArchimedeanAntidiagonal K m * g) = g := Prod.ext (funext fun w => by
  simp only [Prod.fst_mul, Pi.mul_apply, JacquetIntegralInjectivity.JI_fst_eq_Jn_real, antidiagonal_mul_antidiagonal_mul_cancel]) (funext fun w => by
  simp only [Prod.snd_mul, Pi.mul_apply, JacquetIntegralInjectivity.JI_snd_eq_Jn_complex, antidiagonal_mul_antidiagonal_mul_cancel])
theorem chi_prod (u : ArchimedeanGL₃ K m) : conj (cb false u) =
    (∏ w, GodementSections.ps true (SymplecticTransfer.supA (u.1 w).val)) * ∏ w, GodementSections.ps true (SymplecticTransfer.supA (u.2 w).val) := by
  simp only [cb, Bool.false_eq_true, if_false, Complex.conj_conj, genericUnipotentCharacter, Circle.coe_exp, GodementSections.ps, if_true, one_mul,
    ← Complex.exp_sum, ← Complex.exp_add, ← Finset.mul_sum, dk, Module.finrank_self, Complex.finrank_real_complex]
  congr 1
  push_cast
  simp only [one_mul, RCLike.re_to_real, RCLike.re_to_complex, ← Finset.mul_sum]
  ring
theorem jac_prod (lN : Measure (ArchUnipotent K m)) [lN.IsHaarMeasure] : ∃ c : ℂ, ∀ F F' g,
    Jac lN (fun g => ProductOverInfinitePlaces F F' (ArchimedeanAntidiagonal K m * g)) g = c * ProductOverInfinitePlaces (fun w => GodementSections.LowerBorelJacquetIntegral false (F w)) (fun w => GodementSections.LowerBorelJacquetIntegral false (F' w)) g := by
  obtain ⟨c, -, rfl⟩ := Jac.haar_eq lN
  refine ⟨(c : ℝ), fun F F' g => ?_⟩
  rw [Jac, integral_smul_nnreal_measure, Jac.integral_unipotentCoordinateMeasure, NNReal.smul_def, Complex.real_smul]
  congr 1
  have e : ∀ Y : Jac.ArchimedeanUnipotentCoordinates K m, ProductOverInfinitePlaces F F' (ArchimedeanAntidiagonal K m * (ArchimedeanAntidiagonal K m * (Jac.eY Y).1 * g)) * conj (cb false (Jac.eY Y).1) =
      (∏ w, F w (GodementSections.uN (Y.1 w) * g.1 w) * GodementSections.ps true (SymplecticTransfer.supA (GodementSections.uN (Y.1 w)).val)) *
        ∏ w, F' w (GodementSections.uN (Y.2 w) * g.2 w) * GodementSections.ps true (SymplecticTransfer.supA (GodementSections.uN (Y.2 w)).val) := fun Y => by
    rw [mul_assoc (ArchimedeanAntidiagonal K m), antidiagonal_mul_antidiagonal_mul, chi_prod, ProductOverInfinitePlaces, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp only [unipotentOfCoordinates_eq₂, Jac.eY_val_eq_uY, Jac.unipotentOfCoordinates₃, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
    ring
  simp only [e]
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun Y : RP K → Jac.AboveDiagonalIndex₃ m → ℝ => ∏ w, F w (GodementSections.uN (Y w) * g.1 w) * GodementSections.ps true (SymplecticTransfer.supA (GodementSections.uN (Y w)).val))
    (fun Y : CP K → Jac.AboveDiagonalIndex₃ m → ℂ => ∏ w, F' w (GodementSections.uN (Y w) * g.2 w) * GodementSections.ps true (SymplecticTransfer.supA (GodementSections.uN (Y w)).val)),
    integral_fintype_prod_volume_eq_prod
      (fun w (Y : Jac.AboveDiagonalIndex₃ m → ℝ) => F w (GodementSections.uN Y * g.1 w) * GodementSections.ps true (SymplecticTransfer.supA (GodementSections.uN Y).val)),
    integral_fintype_prod_volume_eq_prod
      (fun w (Y : Jac.AboveDiagonalIndex₃ m → ℂ) => F' w (GodementSections.uN Y * g.2 w) * GodementSections.ps true (SymplecticTransfer.supA (GodementSections.uN Y).val))]
  rfl
theorem ab_exp {𝕜 : Type} [RCLike 𝕜] (g : LocalHarmonicAnalysis.Lr.G 𝕜 m) (z : ℂ) :
    GodementSections.ab (GodementSections.dt g) z = Complex.exp ((dk 𝕜 * Real.log ‖g.val.det‖ : ℝ) * z) := by
  have p := norm_pos_iff.2 (GodementSections.ArchimedeanLocalAssembly.glDet_ne_zero₂ g)
  rw [GodementSections.ab, Complex.cpow_def_of_ne_zero (by exact_mod_cast p.ne'), ← Complex.ofReal_log p.le, GodementSections.dt]
  congr 1; push_cast; ring
theorem ad_prod (g : ArchimedeanGL₃ K m) (z : ℂ) : (adI g : ℂ) ^ z = (∏ w, GodementSections.ab (GodementSections.dt (g.1 w)) z) * ∏ w, GodementSections.ab (GodementSections.dt (g.2 w)) z := by
  have e : adI g = (∏ w, ‖(g.1 w).val.det‖) * ∏ w, ‖(g.2 w).val.det‖ ^ 2 := by simp [adI, ad, abI, adelicDet]
  have p := LocalIntegrandEulerProduct.archimedeanAbsDet_pos g
  have p1 : ∀ w, ‖(g.1 w).val.det‖ ≠ 0 := fun w => norm_ne_zero_iff.2 (GodementSections.ArchimedeanLocalAssembly.glDet_ne_zero₂ (g.1 w))
  have p2 : ∀ w, ‖(g.2 w).val.det‖ ^ 2 ≠ 0 := fun w => pow_ne_zero 2 (norm_ne_zero_iff.2 (GodementSections.ArchimedeanLocalAssembly.glDet_ne_zero₂ (g.2 w)))
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast p.ne'), ← Complex.ofReal_log p.le, e,
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => p1 w) (Finset.prod_ne_zero_iff.2 fun w _ => p2 w),
    Real.log_prod (fun w _ => p1 w), Real.log_prod (fun w _ => p2 w)]
  simp only [ab_exp, ← Complex.exp_sum, ← Complex.exp_add, ← Finset.sum_mul, dk, Module.finrank_self, Complex.finrank_real_complex,
    Real.log_pow]
  congr 1; push_cast; simp only [one_mul]; ring
def Fam {𝕜 : Type} [RCLike 𝕜] (L : LocalHarmonicAnalysis.Lr.G 𝕜 m → LocalHarmonicAnalysis.Lr.G 𝕜 n → ℂ) : Prop := Continuous (Function.uncurry L) ∧
  (∀ y u, SymplecticTransfer.UniT u → ∀ g, L y (u * g) = L y g) ∧ ∀ S, IsCompact S → ∃ H : LocalHarmonicAnalysis.Lr.G 𝕜 n → ℝ, Continuous H ∧
    (∀ u, SymplecticTransfer.UniT u → ∀ g, H (u * g) = H g) ∧ Integrable H (GodementSections.νS 𝕜 n) ∧ ∀ y ∈ S, ∀ h, ‖L y h‖ ≤ H h
theorem integral_prod_places_fubini (hM : Meas) {νs : Measure (ArchimedeanGL₃ K n)} (hs : IsSec νs) : ∃ c : ℂ, ∀ (ν : Measure (ArchimedeanGL₃ K m)) [ν.IsHaarMeasure]
    (a : ArchimedeanGL₃ K m → ℂ) (L : RP K → LocalHarmonicAnalysis.Lr.G ℝ m → LocalHarmonicAnalysis.Lr.G ℝ n → ℂ) (L' : CP K → LocalHarmonicAnalysis.Lr.G ℂ m → LocalHarmonicAnalysis.Lr.G ℂ n → ℂ) (x : ArchimedeanGL₃ K m),
    Continuous a → HasCompactSupport a → (∀ w, Fam (L w)) → (∀ w, Fam (L' w)) →
    ∫ h, ∫ y, a y * ProductOverInfinitePlaces (fun w => L w (y.1 w * x.1 w)) (fun w => L' w (y.2 w * x.2 w)) h ∂ν ∂νs =
      ∫ y, a y * (c * ((∏ w, ∫ h, L w (y.1 w * x.1 w) h ∂GodementSections.νS ℝ n) * ∏ w, ∫ h, L' w (y.2 w * x.2 w) h ∂GodementSections.νS ℂ n)) ∂ν := by
  obtain ⟨c, hc⟩ := hM K n νs hs
  refine ⟨c, fun ν _ a L L' x ca ka f f' => ?_⟩
  have := hs.1
  choose H H1 H2 H3 H4 using fun w => (f w).2.2 _ (ka.isCompact.image (f := fun y : ArchimedeanGL₃ K m => y.1 w * x.1 w) (by fun_prop))
  choose G G1 G2 G3 G4 using fun w => (f' w).2.2 _ (ka.isCompact.image (f := fun y : ArchimedeanGL₃ K m => y.2 w * x.2 w) (by fun_prop))
  have iH := ((hc (fun w g => H w g) (fun w g => G w g)
    (fun w => ⟨Complex.continuous_ofReal.comp (H1 w), fun u hu g => by simp only [H2 w u hu]⟩)
    (fun w => ⟨Complex.continuous_ofReal.comp (G1 w), fun u hu g => by simp only [G2 w u hu]⟩)).2
    (fun w => (H3 w).ofReal) fun w => (G3 w).ofReal).norm
  have cP : Continuous fun p : ArchimedeanGL₃ K m × ArchimedeanGL₃ K n =>
      a p.1 * ProductOverInfinitePlaces (fun w => L w (p.1.1 w * x.1 w)) (fun w => L' w (p.1.2 w * x.2 w)) p.2 :=
    (ca.comp continuous_fst).mul ((continuous_finsetProd _ fun w _ =>
      (f w).1.comp (f := fun p : ArchimedeanGL₃ K m × ArchimedeanGL₃ K n => (p.1.1 w * x.1 w, p.2.1 w)) (by fun_prop)).mul (continuous_finsetProd _ fun w _ =>
      (f' w).1.comp (f := fun p : ArchimedeanGL₃ K m × ArchimedeanGL₃ K n => (p.1.2 w * x.2 w, p.2.2 w)) (by fun_prop)))
  have i : Integrable (Function.uncurry fun (y : ArchimedeanGL₃ K m) (h : ArchimedeanGL₃ K n) =>
      a y * ProductOverInfinitePlaces (fun w => L w (y.1 w * x.1 w)) (fun w => L' w (y.2 w * x.2 w)) h) (ν.prod νs) := by
    refine ((ca.integrable_of_hasCompactSupport ka).norm.mul_prod iH).mono' cP.aestronglyMeasurable (.of_forall fun p => ?_)
    by_cases hy : p.1 ∈ tsupport a
    · simp only [Function.uncurry, ProductOverInfinitePlaces, norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_)
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_) (by positivity) (by positivity)) (norm_nonneg _)
      · rw [Complex.norm_real]; exact (H4 w _ ⟨_, hy, rfl⟩ _).trans (le_abs_self _)
      · rw [Complex.norm_real]; exact (G4 w _ ⟨_, hy, rfl⟩ _).trans (le_abs_self _)
    · simp [Function.uncurry, image_eq_zero_of_notMem_tsupport hy]
  rw [← integral_integral_swap i]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [integral_const_mul]
  congr 1
  exact (hc _ _ (fun w => ⟨(f w).1.comp (Continuous.prodMk_right _), (f w).2.1 _⟩)
    fun w => ⟨(f' w).1.comp (Continuous.prodMk_right _), (f' w).2.1 _⟩).1
structure LocalFunctionalEquationData {𝕜 : Type} [RCLike 𝕜] (s γ σ : ℂ) (W : LocalHarmonicAnalysis.Lr.G 𝕜 (n + 1) → ℂ) (w : LocalHarmonicAnalysis.Lr.G 𝕜 n → ℂ) : Prop where
  h1 : ∃ α, 0 ≤ α ∧ GodementSections.WhittakerWithSharpGauge true α W
  h2 : ∃ α, 0 ≤ α ∧ GodementSections.WhittakerWithSharpGauge false α w
  mj : ∀ S, IsCompact S → HasIntegrableMajorant s S W w
  fa : GodementSections.AdjacentRankFunctionalEquation s (σ ^ n * γ) W w
  sg : GodementSections.Sg σ w
  sq : σ * σ = 1
section
variable {𝕜 : Type} [RCLike 𝕜] {s γ σ : ℂ} {W : LocalHarmonicAnalysis.Lr.G 𝕜 (n + 1) → ℂ} {w : LocalHarmonicAnalysis.Lr.G 𝕜 n → ℂ}
theorem LocalFunctionalEquationData.f1 (hB : GodementSections.WhB) (h : LocalFunctionalEquationData s γ σ W w) : Fam fun y => AdjacentRankIntegrand s (SymplecticTransfer.rt y W) w := by
  obtain ⟨α, a0, a⟩ := h.h1
  obtain ⟨β, b0, b⟩ := h.h2
  refine ⟨((a.cont.comp ((em_cont.comp continuous_snd).mul continuous_fst)).mul (b.cont.comp continuous_snd)).mul
    ((ab_cont _).comp continuous_snd), fun y => IA_mul_left_of_uniT (((hB 𝕜 _).2.2.2 _ _ _ a0 a).2 y).ne b.ne _, fun S hS => ?_⟩
  obtain ⟨H, p1, p2, p3, p4⟩ := h.mj S hS
  exact ⟨H, p1, p2, p3, fun y hy g => (p4 y hy g).1⟩
theorem LocalFunctionalEquationData.f2 (hB : GodementSections.WhB) (h : LocalFunctionalEquationData s γ σ W w) : Fam fun y => AdjacentRankIntegrand (1 - s) (GodementSections.contragredientWhittaker (SymplecticTransfer.rt y W)) (GodementSections.contragredientWhittaker w) := by
  obtain ⟨α, a0, a⟩ := h.h1
  obtain ⟨β, b0, b⟩ := h.h2
  have b' := ((hB 𝕜 _).2.2.2 _ _ _ b0 b).1
  refine ⟨((a.cont.comp ((continuous_const.mul (tr_cont.comp (em_cont.comp continuous_snd))).mul continuous_fst)).mul
    (b'.cont.comp continuous_snd)).mul ((ab_cont _).comp continuous_snd),
    fun y => IA_mul_left_of_uniT ((hB 𝕜 _).2.2.2 _ _ _ a0 (((hB 𝕜 _).2.2.2 _ _ _ a0 a).2 y)).1.ne b'.ne _, fun S hS => ?_⟩
  obtain ⟨H, p1, p2, p3, p4⟩ := h.mj S hS
  exact ⟨H, p1, p2, p3, fun y hy g => (p4 y hy g).2⟩
theorem LocalFunctionalEquationData.apply_contragredient_neg_one_pow (h : LocalFunctionalEquationData s γ σ W w) (g : GL (Fin n) 𝕜) : w (SymplecticTransfer.Jn n 𝕜 * GodementSections.tr ((-1 : GL (Fin n) 𝕜) ^ n * g)) = σ ^ n * GodementSections.contragredientWhittaker w g := by
  rcases Nat.even_or_odd n with e | e
  · obtain ⟨k, hk⟩ := id e
    have : σ ^ n = 1 := by rw [hk, pow_add, ← mul_pow, h.sq, one_pow]
    rw [e.neg_one_pow, one_mul, this, one_mul, GodementSections.contragredientWhittaker]
  · obtain ⟨k, hk⟩ := id e
    have : σ ^ n = σ := by rw [hk, pow_succ, pow_mul, pow_two, h.sq, one_pow, one_mul]
    have t : GodementSections.tr (-g) = -GodementSections.tr g := Units.ext (by
      show ((-g)⁻¹).valᵀ = -(g⁻¹).valᵀ
      rw [inv_neg, Units.val_neg, transpose_neg])
    rw [e.neg_one_pow, neg_one_mul, this, t, mul_neg, h.sg, GodementSections.contragredientWhittaker]
theorem LocalFunctionalEquationData.fe (h : LocalFunctionalEquationData s γ σ W w) (y) : σ ^ n * ∫ g, AdjacentRankIntegrand (1 - s) (GodementSections.contragredientWhittaker (SymplecticTransfer.rt y W)) (GodementSections.contragredientWhittaker w) g ∂GodementSections.νS 𝕜 n =
    γ * ∫ g, AdjacentRankIntegrand s (SymplecticTransfer.rt y W) w g ∂GodementSections.νS 𝕜 n := by
  have := h.fa y
  have e : σ ^ n * σ ^ n = 1 := by rw [← mul_pow, h.sq, one_pow]
  show σ ^ n * GodementSections.AdjacentRankRankinSelbergIntegral _ _ _ = γ * GodementSections.AdjacentRankRankinSelbergIntegral _ _ _
  rw [this, ← mul_assoc, ← mul_assoc, e, one_mul]
end
theorem functionalEquation_productOverInfinitePlaces (hM : Meas) (hB : GodementSections.WhB) {νs : Measure (ArchimedeanGL₃ K n)} (hs : IsSec νs) (ν : Measure (ArchimedeanGL₃ K (n + 1))) [ν.IsHaarMeasure]
    {a : ArchimedeanGL₃ K (n + 1) → ℂ} (ca : Continuous a) (ka : HasCompactSupport a) {s : ℂ} {γ σ : RP K → ℂ} {γ' σ' : CP K → ℂ} {W w W' w'}
    (h : ∀ v, LocalFunctionalEquationData s (γ v) (σ v) (W v) (w v)) (h' : ∀ v, LocalFunctionalEquationData s (γ' v) (σ' v) (W' v) (w' v)) (x : ArchimedeanGL₃ K (n + 1)) (c c' : ℂ)
    {A : ArchimedeanGL₃ K (n + 1) → ℂ} {B : ArchimedeanGL₃ K n → ℂ} (eA : ∀ g, A g = ∫ y, a y * (c * ProductOverInfinitePlaces W W' (g * y * x)) ∂ν) (eB : ∀ g, B g = c' * ProductOverInfinitePlaces w w' g) :
    DualZetaIntegral₃ νs A B (1 - s) = ((∏ v, γ v) * ∏ v, γ' v) * PsI νs A B s := by
  obtain ⟨d, hd⟩ := integral_prod_places_fubini (m := n + 1) hM hs
  have e1 := hd ν a _ _ x ca ka (fun v => (h v).f1 hB) fun v => (h' v).f1 hB
  have e2 := hd ν a _ _ x ca ka (fun v => (h v).f2 hB) fun v => (h' v).f2 hB
  have p1 : PsI νs A B s = c * c' * ∫ h, ∫ y, a y * ProductOverInfinitePlaces (fun v => AdjacentRankIntegrand s (SymplecticTransfer.rt (y.1 v * x.1 v) (W v)) (w v))
      (fun v => AdjacentRankIntegrand s (SymplecticTransfer.rt (y.2 v * x.2 v) (W' v)) (w' v)) h ∂ν ∂νs := by
    rw [PsI, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [eA, eB, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [ProductOverInfinitePlaces, AdjacentRankIntegrand, SymplecticTransfer.rt, GodementSections.em, ad_prod, Finset.prod_mul_distrib, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, LocalIntegrandEulerProduct.archimedeanEmbedding_fst,
      LocalIntegrandEulerProduct.archimedeanEmbedding_snd, mul_assoc]
    ring
  have p2 : DualZetaIntegral₃ νs A B (1 - s) = c * c' * ((∏ v, σ v ^ n) * ∏ v, σ' v ^ n) * ∫ h, ∫ y, a y *
      ProductOverInfinitePlaces (fun v => AdjacentRankIntegrand (1 - s) (GodementSections.contragredientWhittaker (SymplecticTransfer.rt (y.1 v * x.1 v) (W v))) (GodementSections.contragredientWhittaker (w v)))
      (fun v => AdjacentRankIntegrand (1 - s) (GodementSections.contragredientWhittaker (SymplecticTransfer.rt (y.2 v * x.2 v) (W' v))) (GodementSections.contragredientWhittaker (w' v))) h ∂ν ∂νs := by
    rw [DualZetaIntegral₃, PsI, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    show A (ArchimedeanAntidiagonal K _ * tI (archimedeanEmbedding _ g)) * B (ArchimedeanAntidiagonal K _ * tI (TotallyRealFunctoriality.sgI K n * g)) * _ = _
    simp only [eA, eB, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have t : ∀ {𝕜 : Type} [RCLike 𝕜] (W : LocalHarmonicAnalysis.Lr.G 𝕜 (n + 1) → ℂ) (y g), GodementSections.contragredientWhittaker (SymplecticTransfer.rt y W) g = W (SymplecticTransfer.Jn _ 𝕜 * (GodementSections.tr g * y)) :=
      fun W y g => by rw [← mul_assoc]; rfl
    simp only [ProductOverInfinitePlaces, AdjacentRankIntegrand, t, GodementSections.em, ad_prod, Finset.prod_mul_distrib, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, LocalIntegrandEulerProduct.archimedeanEmbedding_fst,
      LocalIntegrandEulerProduct.archimedeanEmbedding_snd, mul_assoc, JacquetIntegralInjectivity.JI_fst_eq_Jn_real, JacquetIntegralInjectivity.JI_snd_eq_Jn_complex, archimedeanInvTranspose_fst, archimedeanInvTranspose_snd, archimedeanSign_fst, archimedeanSign_snd, (h _).apply_contragredient_neg_one_pow, (h' _).apply_contragredient_neg_one_pow]
    ring
  rw [p1, p2, e1, e2, ← mul_assoc ((∏ v, γ v) * ∏ v, γ' v), ← integral_const_mul (c * c' * _),
    ← integral_const_mul (((∏ v, γ v) * ∏ v, γ' v) * (c * c'))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have q1 := Finset.prod_congr (s₁ := Finset.univ) rfl fun v _ => (h v).fe (y.1 v * x.1 v)
  have q2 := Finset.prod_congr (s₁ := Finset.univ) rfl fun v _ => (h' v).fe (y.2 v * x.2 v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at q1 q2
  have q := congrArg₂ (· * ·) q1 q2
  dsimp only at q ⊢
  linear_combination (c * c' * a y * d) * q
end ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands
end
end
