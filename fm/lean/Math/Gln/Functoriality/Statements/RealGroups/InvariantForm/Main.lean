import Gln.Functoriality.Statements.RealGroups.InvariantForm.InfinitePlace
open NumberField Matrix MeasureTheory
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Form
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr.C LocalHarmonicAnalysis.Lr
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {m : Fin r → ℕ}
  {J : ∀ n, GLn n 𝕜 →* RamanujanSelberg.GK K n} {R : ∀ n, RamanujanSelberg.GK K n →* GLn n 𝕜} {π : ∀ i, Cusp K (Fin (m i))}
def rv (m : Fin r → ℕ) : Equiv.Perm (Fin (∑ i, m i)) :=
  finSigmaFinEquiv.permCongr (Equiv.sigmaCongrRight fun _ => Fin.revPerm)
theorem rv_finSigmaFinEquiv (i) (a : Fin (m i)) : rv m (finSigmaFinEquiv ⟨i, a⟩) = finSigmaFinEquiv ⟨i, a.rev⟩ := by simp [rv]
theorem rhoBorel_add_rhoBorel_rev (i) (a : Fin (m i)) : rhoB (∑ i, m i) (finSigmaFinEquiv ⟨i, a⟩) + rhoB (∑ i, m i) (finSigmaFinEquiv ⟨i, a.rev⟩) =
    2 * (rho m i : ℝ) := by
  have e1 : Grp.bst m i = ∑ j with j < i, m j := by
    rw [Grp.bst, Finset.sum_filter, Finset.sum_fin_eq_sum_range, ← Finset.sum_subset (Finset.range_subset_range.2 i.2.le)]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have := Finset.mem_range.1 hl
      simp [Fin.lt_def, this]
    · intro l _ hl
      have := mt Finset.mem_range.2 hl
      simp [Fin.lt_def, this]
  have e2 : ∑ j, m j = ∑ j with j < i, m j + m i + ∑ j with i < j, m j := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Fintype.sum_ite_eq i m, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with e | e | e
    · simp [e, e.ne, e.not_gt]
    · simp [e]
    · simp [e, e.ne', e.not_gt]
  have e3 : ((a.rev : ℕ) : ℂ) + a + 1 = m i := by
    have := a.2
    norm_cast; rw [Fin.val_rev]; omega
  have e2 := congrArg (Nat.cast : ℕ → ℂ) e2
  simp only [rhoB, Grp.sig_val, e1, rho, Nat.cast_add, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_ofNat] at e2 ⊢
  linear_combination e2 - e3
def sS (b : AdelicLeviFunction K m →ₗ⋆[ℂ] AdelicLeviFunction K m →ₗ[ℂ] ℂ) : Fa K (∑ i, m i) →ₗ⋆[ℂ] Fa K (∑ i, m i) →ₗ[ℂ] ℂ := (b.comp slc).compl₂ slc
theorem sS_apply (b : AdelicLeviFunction K m →ₗ⋆[ℂ] AdelicLeviFunction K m →ₗ[ℂ] ℂ) (f f') : sS b f f' = b (slc f) (slc f') := rfl
def IsLieInvariantLeviForm (J : ∀ n, GLn n 𝕜 →* RamanujanSelberg.GK K n) (π : ∀ i, Cusp K (Fin (m i))) (x : ℝ) (B : AdelicLeviFunction K m →ₗ⋆[ℂ] AdelicLeviFunction K m →ₗ[ℂ] ℂ) : Prop :=
  ∀ i (Y : Matrix (Fin (m i)) (Fin (m i)) 𝕜), ∀ a ∈ finiteVectorTensor π, ∀ b ∈ finiteVectorTensor π, ∀ a' b' : AdelicLeviFunction K m,
      (∀ l, HasDerivAt (fun t : ℝ => a (l * Pi.mulSingle i (J _ (matrixExpGL Y t)))) (a' l) 0) →
      (∀ l, HasDerivAt (fun t : ℝ => b (l * Pi.mulSingle i (J _ (matrixExpGL Y t)))) (b' l) 0) →
      B a' b + B a b' = (2 * x * Module.finrank ℝ 𝕜 * RCLike.re Y.trace : ℝ) * B a b
theorem rightTranslate_one₁₂ {H : Type} [Group H] (f : H → ℂ) : rt 1 f = f := funext fun x => by simp [rt]
theorem hasDerivAt_form_translate {H : Type} [Group H] (S : (H → ℂ) →ₗ⋆[ℂ] (H → ℂ) →ₗ[ℂ] ℂ) {C : Set H} {f f' : H → ℂ} (u : IsRightTranslationFinite C f)
    (u' : IsRightTranslationFinite C f') (γ : ℝ → H) (hγ : ∀ t, γ t ∈ C) {a' b' : H → ℂ} (da : ∀ x, HasDerivAt (fun t => f (x * γ t)) (a' x) 0)
    (db : ∀ x, HasDerivAt (fun t => f' (x * γ t)) (b' x) 0) :
    HasDerivAt (fun t => S (rt (γ t) f) (rt (γ t) f')) (S a' (rt (γ 0) f') + S (rt (γ 0) f) b') 0 :=
  have : FiniteDimensional ℂ _ := u
  have : FiniteDimensional ℂ _ := u'
  S_der S (Submodule.span ℂ ((fun k => rt k f) '' C)) (Submodule.span ℂ ((fun k => rt k f') '' C))
    (fun t => rt (γ t) f) (fun t => rt (γ t) f') (fun t => Submodule.subset_span ⟨_, hγ t, rfl⟩)
    (fun t => Submodule.subset_span ⟨_, hγ t, rfl⟩) da db
def lF (hE : Env J R) {n : ℕ} (S : Fa K n →ₗ⋆[ℂ] Fa K n →ₗ[ℂ] ℂ) {f f' : Fa K n} (hf : Fin' f) (hf' : Fin' f') :
    Mx 𝕜 n →ₗ[ℝ] ℂ where
  toFun Y := S (lieDerivativeAlong (J n) Y f) f' + S f (lieDerivativeAlong (J n) Y f')
  map_add' X Y := by simp only [← LD_eq_lieD hE hf, ← LD_eq_lieD hE hf', map_add, LinearMap.add_apply]; ring
  map_smul' c X := by
    simp only [← LD_eq_lieD hE hf, ← LD_eq_lieD hE hf', map_smul, ← Complex.coe_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply]
    simp [mul_add]
variable (hE : Env J R) (hG : Grp) (hF : SmoothKFiniteClosure₂) (hI : InducedModuleBasicProperties) (h : ∀ i, 0 < m i) {x : ℝ} {b : AdelicLeviFunction K m →ₗ⋆[ℂ] AdelicLeviFunction K m →ₗ[ℂ] ℂ}
  (bK : ∀ y : AdelicLevi K m, (∀ i, y i ∈ StandardMaximalCompactAdelic K _) → ∀ a ∈ finiteVectorTensor π, ∀ a' ∈ finiteVectorTensor π, b (rt y a) (rt y a') = b a a')
  (bL : IsLieInvariantLeviForm J π x b)
include hI h
theorem fin_of {f} (hf : f ∈ globalInducedModule π) : Fin' f := (((hI K r m h π).1 f).1 hf).1
theorem slice_mem_finiteVectorTensor {f} (hf : f ∈ globalInducedModule π) : slc f ∈ finiteVectorTensor π := by
  simpa [rightTranslate_one₁₂] using ((hI K r m h π).2.1 f hf 1 (one_mem _)).2.1
include hF in
theorem continuous_and_finite_of_mem_inducedModule (f) (hf : f ∈ globalInducedModule π) : Continuous f ∧ IsRightTranslationFinite (StandardMaximalCompactAdelic K (∑ i, m i) : Set (RamanujanSelberg.GK K (∑ i, m i))) f :=
  ⟨((hF K _).2.2.1 f (fin_of hI h hf)).1, ((hF K _).2.2.1 f (fin_of hI h hf)).2.1⟩
include hE hG
include bL in
theorem lieForm_single_levi_block {f f'} (hf : f ∈ globalInducedModule π) (hf' : f' ∈ globalInducedModule π) (i) (a c : Fin (m i)) (z : 𝕜) (κ : ℝ)
    (hκ : ∀ t, nu (matrixExpGL (single a c z) t) = Real.exp (t * κ)) :
    lF hE (sS b) (fin_of hI h hf) (fin_of hI h hf')
      (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, c⟩) z) =
    (2 * x * dk 𝕜 * (RCLike.re (single a c z).trace : ℝ) + 2 * κ * rho m i) * sS b f f' := by
  have := bL i _ _ (slice_mem_finiteVectorTensor hI h hf) _ (slice_mem_finiteVectorTensor hI h hf') _ _ (hasDerivAt_slice_levi hE hG hI h hf i a c z κ hκ)
    (hasDerivAt_slice_levi hE hG hI h hf' i a c z κ hκ)
  simp only [map_sub, LinearMap.sub_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, Complex.conj_ofReal, smul_eq_mul,
    RingHom.id_apply] at this
  simp only [lF, LinearMap.coe_mk, AddHom.coe_mk, sS_apply]
  push_cast at this ⊢
  linear_combination this
include hF bK bL
theorem integral_form_lieDeriv_sub_trace_eq_zero {f f'} (hf : f ∈ globalInducedModule π) (hf' : f' ∈ globalInducedModule π) (X) :
    ∫ c : MaximalCompactGL 𝕜 (∑ i, m i), (sS b (rt (J _ c.1) (lieDerivativeAlong (J _) X f)) (rt (J _ c.1) f') +
      sS b (rt (J _ c.1) f) (rt (J _ c.1) (lieDerivativeAlong (J _) X f')) -
      (2 * x * dk 𝕜 * (RCLike.re X.trace : ℝ) : ℂ) * sS b (rt (J _ c.1) f) (rt (J _ c.1) f')) ∂hm _ = 0 := by
  have fu {f} (hf : f ∈ globalInducedModule π) := ((hF K _).2.2.1 f (fin_of hI h hf)).2.1
  have rm {f} (hf : f ∈ globalInducedModule π) {c} (hc : c ∈ MaximalCompactGL 𝕜 (∑ i, m i)) : rt (J _ c) f ∈ globalInducedModule π :=
    ((hI K r m h π).2.1 f hf _ (hE.plc.kJ _ _ hc)).1
  obtain ⟨s, hs⟩ := rep _ (fu hf)
  obtain ⟨s', hs'⟩ := rep _ (fu hf')
  let F : G 𝕜 (∑ i, m i) → ℂ := ∑ t ∈ s, ∑ t' ∈ s',
    star (fun g => f (t.1 * J _ g)) * (fun g => f' (t'.1 * J _ g)) * fun _ => sS b t.2 t'.2
  have sF : SmoothG F := Finset.sum_induction _ SmoothG (fun _ _ => smoothG_add₂) (smoothG_const 0) fun t _ =>
    Finset.sum_induction _ SmoothG (fun _ _ => smoothG_add₂) (smoothG_const 0) fun t' _ =>
      smoothG_mul (smoothG_mul (smoothG_star (hE.sm _ f (fin_of hI h hf) _)) (hE.sm _ f' (fin_of hI h hf') _)) (smoothG_const _)
  have eF (c) (hc : c ∈ MaximalCompactGL 𝕜 (∑ i, m i)) : F c = sS b (rt (J _ c) f) (rt (J _ c) f') := by
    rw [S_sum _ s s' (hs _ (hE.plc.kJ _ _ hc)) (hs' _ (hE.plc.kJ _ _ hc))]
    simp only [F, Finset.sum_apply]; rfl
  have iv (t) (ht : t ∈ MaximalCompactGL 𝕜 (∑ i, m i)) (bt : t.val.BlockTriangular (Grp.blockIndex₂ m)) (k) (hk : k ∈ MaximalCompactGL 𝕜 (∑ i, m i)) :
      F (t * k) = F k := by
    obtain ⟨y, hy, e⟩ := exists_slc_rt_eq_rt_slc_of_blockTriangular hE hG hI h (π := π) ht bt
    rw [eF _ (mul_mem ht hk), eF _ hk, map_mul, rightTranslate_mul₆, rightTranslate_mul₆, sS_apply, sS_apply, e _ (rm hf hk), e _ (rm hf' hk),
      bK y hy _ (slice_mem_finiteVectorTensor hI h (rm hf hk)) _ (slice_mem_finiteVectorTensor hI h (rm hf' hk))]
  have := integral_adjoint_sub_trace_eq_zero sF (fun t ht bt => iv t ht (Grp.blockTriangular_of_isUpperTriangular bt)) (rv m) (iv _ (permElement_mem_compact _) fun u v e => ?_)
    (fun c => lF hE (sS b) (fin_of hI h (rm hf c.2)) (fin_of hI h (rm hf' c.2))) (2 * x * dk 𝕜)
    (fun a => 2 * dk 𝕜 * (rho m (Grp.blockIndex₂ m a) : ℝ)) (fun a => ?_) (fun c Y hY => ?_) (fun c i j z ij => ?_) (fun c a => ?_) X
  · simpa only [lF, LinearMap.coe_mk, AddHom.coe_mk, translate_lieDeriv_eq_adjoint hE, hE.plc.sec, fun c : MaximalCompactGL 𝕜 (∑ i, m i) => eF c.1 c.2] using this
  · obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective u
    rw [permElement_val_apply, if_neg]
    rintro rfl
    simp [rv_finSigmaFinEquiv, Grp.blockIndex_finSigmaFinEquiv] at e
  · obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective a
    rw [rv_finSigmaFinEquiv, rhoBorel_add_rhoBorel_rev, Grp.blockIndex_finSigmaFinEquiv, Grp.blockIndex_finSigmaFinEquiv]; ring
  · have k (t) := LocalHarmonicAnalysis.Lr.P.sk_K hY t
    have := hasDerivAt_form_translate (sS b) (fu (rm hf c.2)) (fu (rm hf' c.2)) (fun t => J _ (matrixExpGL Y t)) (fun t => hE.plc.kJ _ _ (k t))
      (has_lie hE (fin_of hI h (rm hf c.2)) Y) (has_lie hE (fin_of hI h (rm hf' c.2)) Y)
    simp only [expG_zero, map_one, rightTranslate_one₁₂] at this
    simp only [fun t => eF _ (mul_mem (k t) c.2), map_mul, rightTranslate_mul₆]
    exact this
  · rcases (not_lt.1 fun e => (Grp.lt_of_blockIndex_lt e).not_gt ij : Grp.blockIndex₂ m i ≤ Grp.blockIndex₂ m j).lt_or_eq with e | e
    · simp [lF, sS_apply, slice_lieDeriv_nilradical_eq_zero₂ hE hG hI h (rm hf c.2) e, slice_lieDeriv_nilradical_eq_zero₂ hE hG hI h (rm hf' c.2) e]
    · obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective i
      obtain ⟨⟨j, a'⟩, rfl⟩ := finSigmaFinEquiv.surjective j
      obtain rfl : i = j := by simpa only [Grp.blockIndex_finSigmaFinEquiv] using e
      have l : a < a' := by rw [Fin.lt_def, Grp.sig_val, Grp.sig_val] at ij; exact Nat.lt_of_add_lt_add_left ij
      rw [lieForm_single_levi_block hE hG hI h bL (rm hf c.2) (rm hf' c.2) i a a' z 0 (nu_N l z), trace_single_eq_of_ne _ _ _ l.ne]
      simp
  · obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective a
    rw [C.DiagonalMatrixUnit, lieForm_single_levi_block hE hG hI h bL (rm hf c.2) (rm hf' c.2) i a a 1 _ (nu_H a), eF _ c.2, Grp.blockIndex_finSigmaFinEquiv]
    simp
theorem glob [CompactSpace (StandardMaximalCompactAdelic K (∑ i, m i))] (st : ∀ X, ∀ f ∈ globalInducedModule π, lieDerivativeAlong (J _) X f ∈ globalInducedModule π) (X) {f f'}
    (hf : f ∈ globalInducedModule π) (hf' : f' ∈ globalInducedModule π) :
    avS (sS b) (StandardMaximalCompactAdelic K _) (lieDerivativeAlong (J _) X f) f' + avS (sS b) (StandardMaximalCompactAdelic K _) f (lieDerivativeAlong (J _) X f') =
      (2 * x * dk 𝕜 * (RCLike.re X.trace : ℝ) : ℂ) * avS (sS b) (StandardMaximalCompactAdelic K _) f f' := by
  have fu {f} (hf : f ∈ globalInducedModule π) := continuous_and_finite_of_mem_inducedModule hF hI h f hf
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 (∑ i, m i))
  refine lie_averagedForm_add_eq_mul_of_integral_eq_zero _ _ (fu hf) (fu hf') (fu (st X _ hf)) (fu (st X _ hf')) _ (hm (MaximalCompactGL 𝕜 (∑ i, m i))) (j := fun c => J _ c.1)
    ((hE.plc.cJ _).comp continuous_subtype_val) (fun c => hE.plc.kJ _ _ c.2) fun k hk => ?_
  have := integral_form_lieDeriv_sub_trace_eq_zero hE hG hF hI h bK bL ((hI K r m h π).2.1 f hf k hk).1 ((hI K r m h π).2.1 f' hf' k hk).1 (Ad (R _ k) X)
  simpa only [rightTranslate_mul₆, Ad_tr, ← translate_lieDeriv_eq_adjoint hE k] using this
end InducedModule.Form
open InducedModule.Form in
theorem InducedModule.invariantFormImplication_holds : InducedModule.InvariantFormImplication := fun hG hF hP hI hS hT K _ _ r m h π x hx => by
  obtain ⟨b, ⟨b1, b2⟩, bK, bR, bC⟩ := hT K r m h π x hx
  have : CompactSpace (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K (∑ i, m i)) := isCompact_iff_compactSpace.1 ((hG K r m).2.2.2.2.2.2.2.2.2.2.2.2 _)
  have fu := continuous_and_finite_of_mem_inducedModule (π := π) hF hI h
  obtain ⟨B, e⟩ := exB (sS b) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K _) (InducedModule.globalInducedModule π) fu
  have I := (hI K r m h π).2.1
  have st := hS K r m h π
  refine ⟨B, ⟨fun f hf f' hf' => ?_, fun f hf n => ?_⟩, fun k hk f hf f' hf' => ?_, fun w X => ⟨2 * x * LocalHarmonicAnalysis.Lr.dk ℝ * (RCLike.re X.trace : ℝ), fun f hf f' hf' => ?_⟩,
    fun w X => ⟨2 * x * LocalHarmonicAnalysis.Lr.dk ℂ * (RCLike.re X.trace : ℝ), fun f hf f' hf' => ?_⟩⟩
  · rw [e _ hf _ hf', e _ hf' _ hf]
    exact averagedForm_conj_symm _ _ fun k hk => b1 _ (I f hf k hk).2.1 _ (I f' hf' k hk).2.1
  · rw [e _ hf _ hf]
    refine averagedForm_self_re_pos _ _ (fu f hf).1 (fu f hf).2 (fun k hk => ?_) ?_
    · by_cases z : InducedModule.slc (SymplecticTransfer.rt k f) = 0
      · simp [sS_apply, z]
      · exact (b2 _ (I f hf k hk).2.1 z).le
    · by_contra c
      refine n ((hI K r m h π).2.2.2.1 f hf fun k hk => by_contra fun z => c ⟨k, hk, (b2 _ (I f hf k hk).2.1 z).ne'⟩)
  · rw [e _ (I f hf k hk).1 _ (I f' hf' k hk).1, e _ hf _ hf', avS_rt_rt _ _ _ _ hk]
  · have s := fun X f hf => (st f hf).1.1 w X
    rw [e _ (s X f hf) _ hf', e _ hf _ (s X f' hf'), e _ hf _ hf']
    exact glob ((env hP).1 w) hG hF hI h bK (bR w) s X hf hf'
  · have s := fun X f hf => ((st f hf).1.2 w).1 X
    rw [e _ (s X f hf) _ hf', e _ hf _ (s X f' hf'), e _ hf _ hf']
    exact glob ((env hP).2 w) hG hF hI h bK (bC w) s X hf hf'
end
