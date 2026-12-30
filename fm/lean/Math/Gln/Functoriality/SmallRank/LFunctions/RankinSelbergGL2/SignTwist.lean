import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.BigCellComplex
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.MaassMeanValue
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL RankinSelbergTheory.WhittakerModels LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
def xiM (e : ℕ) : GL (Fin 2) ℝ →* ℂ where
  toFun g := chR e 0 g.val.det
  map_one' := by simp [chR]
  map_mul' a b := by
    rw [Units.val_mul, Matrix.det_mul, ← realCharHom_apply, map_mul, realCharHom_apply, realCharHom_apply]
theorem signDetCharacter_apply (e : ℕ) (g) : xiM e g = chR e 0 g.val.det := rfl
theorem realSignCharacter_mul_self (e : ℕ) {x : ℝ} (h : x ≠ 0) : chR e 0 x * chR e 0 x = 1 := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [chR, sign_neg, sign_pos, h, ← mul_pow]
theorem xi_sq (e : ℕ) (g) : xiM e g * xiM e g = 1 := realSignCharacter_mul_self e g.det_ne_zero
theorem conj_realSignCharacter (e : ℕ) {x : ℝ} (h : x ≠ 0) : conj (chR e 0 x) = chR e 0 x := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [chR, sign_neg, sign_pos, h]
theorem xi_conj (e : ℕ) (g) : conj (xiM e g) = xiM e g := conj_realSignCharacter e g.det_ne_zero
theorem realCharacter_eq_sign_mul_abs (e : ℕ) (u : ℂ) (x : ℝ) : chR e u x = chR e 0 x * chR 0 u x := by simp [chR]
theorem xi_cont (e : ℕ) : Continuous (xiM e) := by
  have c : Continuous fun g : GL (Fin 2) ℝ => g.val.det := Continuous.matrix_det Units.continuous_val
  have := (contDiffOn_realCharHom e 0).continuousOn.comp_continuous c (fun g => g.det_ne_zero)
  exact this.congr fun g => realCharHom_apply _ _ _
theorem xi_nrm (e : ℕ) (g) : ‖xiM e g‖ = 1 := by
  have := congrArg norm (xi_sq e g)
  rw [norm_mul, norm_one] at this
  nlinarith [norm_nonneg (xiM e g)]
abbrev maassInducingCharacters (e : ℕ) (a b : ℂ) : Fin 2 → ℝ → ℂ := fun i => chR e (![a, b] i)
theorem xi_tri (e : ℕ) (a b : ℂ) {g : GL (Fin 2) ℝ} (h : g.val.BlockTriangular id) :
    xiM e g * cB (maassInducingCharacters e a b) g = cB (ch2 a b) g := by
  have n0 := Loc.tri_ne h 0
  have n1 := Loc.tri_ne h 1
  have hd : g.val.det = g.val 0 0 * g.val 1 1 := by
    rw [Matrix.det_fin_two, show g.val 1 0 = 0 from h (by decide)]; ring
  rw [cB, cB, Fin.prod_univ_two, Fin.prod_univ_two, signDetCharacter_apply, hd, ← realCharHom_apply, map_mul, realCharHom_apply, realCharHom_apply]
  simp only [ch2, maassInducingCharacters, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [realCharacter_eq_sign_mul_abs e a, realCharacter_eq_sign_mul_abs e b]
  linear_combination (chR 0 a (g.val 0 0) * chR 0 b (g.val 1 1) * (‖g.val 0 0‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB 2 0) *
    (‖g.val 1 1‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB 2 1) * (chR e 0 (g.val 1 1) * chR e 0 (g.val 1 1))) * realSignCharacter_mul_self e n0 +
    (chR 0 a (g.val 0 0) * chR 0 b (g.val 1 1) * (‖g.val 0 0‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB 2 0) *
    (‖g.val 1 1‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB 2 1)) * realSignCharacter_mul_self e n1
theorem eqv_tw {e : ℕ} {a b : ℂ} {f : GL (Fin 2) ℝ → ℂ} (hf : LocalHarmonicAnalysis.Lr.Eqv (maassInducingCharacters e a b) f) :
    LocalHarmonicAnalysis.Lr.Eqv (ch2 a b) fun g => xiM e g * f g := fun c g tr => by
  simp only
  rw [map_mul, hf c g tr, ← xi_tri e a b tr]; ring
theorem spherical_signTwist {e : ℕ} {u₁ u₂ : ℂ} (hu : |(u₁ - u₂).re| < 1) (A : URep (GL (Fin 2) ℝ)) {a : A.E} (ha : a ≠ 0)
    {P : Submodule ℂ (GL (Fin 2) ℝ → ℂ)} (hP : P ≤ PrincipalSeriesSubmodule₂ (maassInducingCharacters e u₁ u₂)) (gk : IsGK P) {T}
    (hT : IsGKModuleMap (MonoidHom.id _) P (LinearMap.range (cf A 1 a)) T) (h0 : ∃ f ∈ P, T f ≠ 0)
    (c : ContinuousUnitaryCharacter (GL (Fin 2) ℝ)) (hc : ∀ g, c.c g = xiM e g) : SphR (twU A c) (ωs u₁ u₂) := by
  obtain ⟨f, hfP, hf0⟩ := h0
  obtain ⟨w, hw⟩ := (hT f hfP).1
  have w0 : w.1 ≠ 0 := fun e => hf0 (by rw [← hw, show w = 0 from Subtype.ext e, map_zero])
  obtain ⟨f₀, hf₀P, hco⟩ := standardModule_coefficients LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv 2 A a (maassInducingCharacters e u₁ u₂) P T ha (fun i => LocalHarmonicAnalysis.Lr.C.qcR _ _) hP gk hT w
  have C : ∀ g, ⟪w.1, A.ρ g w.1⟫_ℂ = pr f₀ f g := hco f hfP w hw.symm
  have pf : f ∈ principalSeriesKFinite (maassInducingCharacters e u₁ u₂) := hP hfP
  have pf₀ : f₀ ∈ principalSeriesKFinite (maassInducingCharacters e u₁ u₂) := hP hf₀P
  have fne : f ≠ 0 := fun e => hf0 (by rw [e, map_zero])
  refine sphCore hu (twU A c) w0 (f := fun g => xiM e g * f g) (f₀ := fun g => xiM e g * f₀ g) ((xi_cont e).mul (smC pf.1))
    ((xi_cont e).mul (smC pf₀.1)) (eqv_tw (equivariant_of_mem_principalSeries_real pf)) (eqv_tw (equivariant_of_mem_principalSeries_real pf₀)) ?_ fun g => ?_
  · intro z
    refine fne (funext fun g => ?_)
    have := congrFun z g
    have h1 := xi_sq e g
    simp only [Pi.zero_apply] at this ⊢
    rw [← one_mul (f g), ← h1, mul_assoc, this, mul_zero]
  · show ⟪w.1, c.c g • A.ρ g w.1⟫_ℂ = _
    rw [inner_smul_right, C, hc, LocalHarmonicAnalysis.Lr.pr, LocalHarmonicAnalysis.Lr.pr, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [map_mul, xi_conj]
    linear_combination (- xiM e g * conj (f₀ k.1) * f (k.1 * g)) * xi_sq e k.1
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL RankinSelbergTheory.WhittakerModels LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
open RankinSelbergTheory.RankinSelbergArchimedeanGL2 (exists_arch_unitary_hom_ne_bot_and_maps)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def xiG (e : ℕ) : G K 2 →* ℂ where
  toFun g := ∏ v, xiM e (g.1.1 v)
  map_one' := by simp
  map_mul' a b := by simp [Finset.prod_mul_distrib]
theorem globalSignDetCharacter_apply (e : ℕ) (g : G K 2) : xiG e g = ∏ v, xiM e (g.1.1 v) := rfl
theorem globalSignDetCharacter_mul_self (e : ℕ) (g : G K 2) : xiG e g * xiG e g = 1 := by
  rw [globalSignDetCharacter_apply, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun v _ => xi_sq e _
def xiC (e : ℕ) : ContinuousUnitaryCharacter (G K 2) := ⟨xiG e, by
  refine continuous_finset_prod _ fun v _ => (xi_cont e).comp ?_
  exact (continuous_apply v).comp (continuous_fst.comp continuous_fst), fun g => by
  rw [globalSignDetCharacter_apply, norm_prod]; exact Finset.prod_eq_one fun v _ => xi_nrm e _⟩
def jJ (w : RP K) : GL (Fin n) ℝ →* ArchimedeanGL₃ K n :=
  (MonoidHom.inl (RP K → GL (Fin n) ℝ) (CP K → GL (Fin n) ℂ)).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w)
theorem realPlaceEmbedding_eq (w : RP K) (a : GL (Fin n) ℝ) : (jR w a : G K n) = (jJ w a, 1) := rfl
theorem continuous_jJ (w : RP K) : Continuous (jJ (K := K) (n := n) w) := continuous_fst.comp (continuous_realPlaceEmbedding₂ w)
theorem continuous_jR (w : RP K) : Continuous (jR (ι := Fin n) (K := K) w) := continuous_realPlaceEmbedding₂ w
theorem globalSignDetCharacter_realPlaceEmbedding (e : ℕ) (w : RP K) (a : GL (Fin 2) ℝ) : xiG e (jR w a : G K 2) = xiM e a := by
  rw [globalSignDetCharacter_apply, Finset.prod_eq_single w (fun v _ h => ?_) (by simp)]
  · simp [realPlaceEmbedding_eq, jJ]
  · simp [realPlaceEmbedding_eq, jJ, h]
theorem globalSignDetCharacter_complexPlaceEmbedding (e : ℕ) (w : CP K) (a : GL (Fin 2) ℂ) : xiG e (jC w a : G K 2) = 1 := by
  rw [globalSignDetCharacter_apply]; exact Finset.prod_eq_one fun v _ => by simp [RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceInclusion_eq_arch, RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂]
theorem comm_of {w : RP K} {c : G K n} (hc : c.1.1 w = 1) (a : GL (Fin n) ℝ) : c * jR w a = jR w a * c :=
  Prod.ext ((RankinSelbergTheory.WhittakerModels.plR w).cm a c.1 hc).symm (by simp [realPlaceEmbedding_eq])
theorem exists_eq_commuting_mul_realPlaceEmbedding (w : RP K) (g : G K n) : ∃ c g₀, g = c * jR w g₀ ∧ ∀ a, c * jR w a = jR w a * c :=
  ⟨g * (jR w (g.1.1 w))⁻¹, g.1.1 w, by rw [inv_mul_cancel_right], fun a => comm_of (by
    have hp := (RankinSelbergTheory.WhittakerModels.plR (K := K) (n := n) w).pj (g.1.1 w)
    simp only [Prod.fst_mul, Prod.fst_inv, Pi.mul_apply]
    rw [realPlaceEmbedding_eq]
    simp only [Pi.inv_apply]
    have : (jJ (K := K) (n := n) w (g.1.1 w)).1 w = g.1.1 w := hp
    rw [this, mul_inv_cancel]) a⟩
theorem exists_spherical_real_component_twist {π : Cusp K (Fin 2)} {e : ℕ} {u₁ u₂ : ℂ} (hu : |(u₁ - u₂).re| < 1) (hM : MaassInf π e u₁ u₂) (D : Dat π)
    (h : D.s.re = 0) (w : RP K) : ∃ A : URep (GL (Fin 2) ℝ), SphR A (ωs u₁ u₂) ∧ BoundedIntertwiners A (ur (twU (tE D h) (xiC e))) (jR w) ≠ ⊥ := by
  obtain ⟨P, le, gk, m⟩ := hM.1 w
  obtain ⟨A, a, a0, hA, T, hT, h0⟩ := exists_arch_unitary_hom_ne_bot_and_maps (RankinSelbergTheory.WhittakerModels.plR w) D h gk m
  refine ⟨twU A ((xiC e).comp (jR w) (continuous_realPlaceEmbedding₂ w)), spherical_signTwist hu A a0 (le.trans ?_) gk hT h0 _ fun g => globalSignDetCharacter_realPlaceEmbedding e w g,
    hom_tw (continuous_realPlaceEmbedding₂ w) (xiC e) hA⟩
  exact (Submodule.span_le.2 fun f hf => hf)
theorem mean_value_property_real_place {π : Cusp K (Fin 2)} {e : ℕ} (D : Dat π) (h : D.s.re = 0) (w : RP K) {A : URep (GL (Fin 2) ℝ)} {ω : GL (Fin 2) ℝ → ℂ}
    (S : SphR A ω) (hA : BoundedIntertwiners A (ur (twU (tE D h) (xiC e))) (jR w) ≠ ⊥) {φ : G K 2 → ℂ} (hφ : φ ∈ π.1)
    (hK : ∀ k ∈ MaximalCompactGL ℝ 2, ∀ g, φ (g * jR w k) = xiM e k * φ g) (g : G K 2) (h' : GL (Fin 2) ℝ) :
    ∫ k : MaximalCompactGL ℝ 2, xiM e (k.1 * h') * φ (g * jR w (k.1 * h')) ∂hm _ = ω h' * φ g := by
  have := maximalCompact_prob
  set E := tE D h
  set E' := twU E (xiC e)
  have mv := (mvE E' (jR w) (continuous_realPlaceEmbedding₂ w) (exists_eq_commuting_mul_realPlaceEmbedding w) S hA).1
  have eq : ∀ x (ψ : π.1), D.i ⟨rt x ψ.1, π.rinv x _ ψ.2⟩ = E.ρ x (D.i ψ) := fun x ψ => D.eqv x ψ
  have fix : ∀ k ∈ MaximalCompactGL ℝ 2, E'.ρ (jR w k) (D.i ⟨φ, hφ⟩) = D.i ⟨φ, hφ⟩ := fun k hk => by
    show xiG e (jR w k : G K 2) • E.ρ (jR w k) (D.i ⟨φ, hφ⟩) = _
    rw [← eq, globalSignDetCharacter_realPlaceEmbedding, ← map_smul]; congr 2
    refine Subtype.ext (funext fun x => ?_)
    show xiM e k * rt (jR w k) φ x = φ x
    rw [show rt (jR w k : G K 2) φ x = φ (x * jR w k) from rfl, hK k hk, ← mul_assoc, xi_sq, one_mul]
  have pc : Continuous fun k : MaximalCompactGL ℝ 2 => (jR w (k.1 * h') : G K 2) := (continuous_realPlaceEmbedding₂ w).comp (continuous_subtype_val.mul continuous_const)
  have αc : Continuous fun k : MaximalCompactGL ℝ 2 => xiM e (k.1 * h') := (xi_cont e).comp (continuous_subtype_val.mul continuous_const)
  obtain ⟨ψ, e1, e2⟩ := D.conv (MaximalCompactGL ℝ 2) (hm _) (fun k => jR w (k.1 * h')) pc (fun k => xiM e (k.1 * h')) αc ⟨φ, hφ⟩
  have e3 : D.i ψ = D.i (ω h' • ⟨φ, hφ⟩) := by
    rw [e2, map_smul, ← mv _ fix h', eKj_ap]
    refine integral_congr_ae (.of_forall fun k => ?_)
    beta_reduce
    rw [← rep_mul_apply_real E', ← map_mul]
    show (xiM e (k.1 * h') * Complex.exp (D.s * ↑(tG (jR w (k.1 * h'))))) • D.E.ρ (jR w (k.1 * h')) (D.i ⟨φ, hφ⟩) =
      xiG e (jR w (k.1 * h') : G K 2) • Complex.exp (D.s * ↑(tG (jR w (k.1 * h')))) • D.E.ρ (jR w (k.1 * h')) (D.i ⟨φ, hφ⟩)
    rw [globalSignDetCharacter_realPlaceEmbedding, smul_smul]
  have := congrFun (congrArg Subtype.val (D.inj e3)) g
  rw [e1] at this
  simpa using this
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter)
variable {K : Type} [Field K] [NumberField K]
def avR (e : ℕ) (w : RP K) : Op K 2 := fun F g => ∫ k : MaximalCompactGL ℝ 2, xiM e k.1 * F (g * jJ w k.1) ∂hm _
theorem lift_realPlaceAverage_eq_integral (e : ℕ) (w : RP K) (φ : G K 2 → ℂ) :
    lift (avR e w) φ = fun g => ∫ k : MaximalCompactGL ℝ 2, xiM e k.1 * φ (g * jR w k.1) ∂hm _ := by
  funext g; simp only [lift, avR]; congr 1; funext k; congr 2; ext <;> simp [realPlaceEmbedding_eq]
theorem smooth_adelic_const_mul {φ : G K 2 → ℂ} (h : Sm φ) (c : ℂ) : Sm fun g => c * φ g := fun g =>
  (contDiffOn_const.mul (h g)).congr fun M _ => rfl
theorem rightDerivativesBounded_const_mul_of_norm_eq_one {φ : G K 2 → ℂ} (h : Sm φ) {k B} (hB : RightDerivativesBounded₂ k B φ) {c : ℂ} (hc : ‖c‖ = 1) : RightDerivativesBounded₂ k B fun g => c * φ g := fun i hi g => by
  have e : lc (fun g => c * φ g) g = c • lc φ g := rfl
  have a : ContDiffAt ℝ i (lc φ g) 1 := ((h g).contDiffAt (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation)).of_le (by exact_mod_cast le_top)
  rw [e, iteratedFDeriv_const_smul_apply a, norm_smul, hc, one_mul]
  exact hB i hi g
theorem family_signDet_mul_rightTranslate (e : ℕ) (w : RP K) {φ : G K 2 → ℂ} (h : IsSmoothBoundedCuspidal φ) :
    Fam (hm (MaximalCompactGL ℝ 2)) fun k : MaximalCompactGL ℝ 2 => fun g => xiM e k.1 * φ (g * jR w k.1) := by
  have := maximalCompact_prob
  have jc : Continuous fun k : MaximalCompactGL ℝ 2 => (jR w k.1 : G K 2) := (continuous_realPlaceEmbedding₂ w).comp continuous_subtype_val
  obtain ⟨U, hU, hf⟩ := h.lev
  refine ⟨?_, fun k => ?_, fun k => ?_, ⟨U, hU, fun k => ?_⟩, fun k => ?_⟩
  · exact ((xi_cont e).comp (continuous_subtype_val.comp continuous_fst)).mul (h.cont.comp (continuous_snd.mul (jc.comp continuous_fst)))
  · exact isBoundedCuspidal_rightTranslate h.toCu _ _
  · exact smooth_adelic_const_mul (smoothFunction_rightTranslate h.sm _) _
  · exact fix_archimedean_rightTranslate hf _ (jJ w k.1)
  · obtain ⟨B, hB⟩ := h.bd k
    have c : Continuous fun y : MaximalCompactGL ℝ 2 => ‖rI (jJ (K := K) w y.1)⁻¹‖ * ‖rI (jJ (K := K) w y.1)‖ := by
      have r : Continuous (rI (K := K) (n := 2)) := isEmbedding_rI.continuous
      exact ((r.comp ((continuous_jJ w).comp continuous_subtype_val).inv).norm).mul ((r.comp ((continuous_jJ w).comp continuous_subtype_val)).norm)
    obtain ⟨C₀, hC₀⟩ := (isCompact_univ (X := MaximalCompactGL ℝ 2)).exists_bound_of_continuousOn c.continuousOn
    refine ⟨fun _ => B * (max 1 C₀) ^ k, integrable_const _, fun y => ?_⟩
    refine rightDerivativesBounded_const_mul_of_norm_eq_one (smoothFunction_rightTranslate h.sm _) (RightDerivativesBounded.mono (rightDerivativesBounded_rightTranslate h.sm hB (jJ w y.1)) le_rfl ?_) (xi_nrm e y.1)
    have := RightDerivativesBounded.nn hB
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl ?_) k) this
    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hC₀ y (mem_univ _))
theorem goodOp_realPlaceAverage (e : ℕ) (w : RP K) : GoodOp (avR (K := K) e w) where
  hom c F := by
    funext g; simp only [avR, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]; congr 1; funext k; ring
  sc φ h := by rw [lift_realPlaceAverage_eq_integral]; exact (family_signDet_mul_rightTranslate e w h).sc
  mem π hu φ hφ h := by rw [lift_realPlaceAverage_eq_integral]; exact (family_signDet_mul_rightTranslate e w h).mem π fun k => rightTranslate_mem_cusp π hφ _ _
  wk χ k φ hχ h := by
    rw [lift_realPlaceAverage_eq_integral, lift_realPlaceAverage_eq_integral]; funext g
    have e' := (family_signDet_mul_rightTranslate e w h).wk hχ k g
    simp only [partialWhittakerCoefficient_mul_rightTranslate] at e'
    exact e'
def avS (e : ℕ) (l : List (RP K)) : Op K 2 := l.foldr (fun w T F => avR e w (T F)) id
theorem iteratedRealAverage_cons (e : ℕ) (w : RP K) (l : List (RP K)) (F) : avS e (w :: l) F = avR e w (avS e l F) := rfl
theorem goodOp_iteratedRealAverage (e : ℕ) (l : List (RP K)) : GoodOp (avS (K := K) e l) := by
  induction l with
  | nil => exact ⟨fun c w => rfl, fun φ h => h, fun π hu φ hφ h => hφ, fun χ k φ hχ h => rfl⟩
  | cons w l ih => show GoodOp fun F => avR e w (avS e l F); exact RankinSelbergTheory.S1.GoodOp.comp (goodOp_realPlaceAverage e w) ih
theorem jJ_mul_comm_of_ne {n : ℕ} {v w : RP K} (h : v ≠ w) (a b : GL (Fin n) ℝ) : jJ v a * jJ w b = jJ w b * jJ v a := by
  have := (comm_of (K := K) (n := n) (w := v) (c := jR w b) (by simp [realPlaceEmbedding_eq, jJ, h]) a)
  simpa [realPlaceEmbedding_eq] using (congrArg Prod.fst this).symm
theorem realPlaceEmbedding_comm_complexPlaceEmbedding {n : ℕ} (v : RP K) (w : CP K) (a : GL (Fin n) ℝ) (b : GL (Fin n) ℂ) : jJ v a * RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂ w b = RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂ w b * jJ v a := by
  have := (comm_of (K := K) (n := n) (w := v) (c := jC w b) (by simp [RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceInclusion_eq_arch, RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂]) a)
  simpa [realPlaceEmbedding_eq, RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceInclusion_eq_arch] using (congrArg Prod.fst this).symm
theorem iteratedRealAverage_mul_left (e : ℕ) (l : List (RP K)) (F : ArchimedeanGL₃ K 2 → ℂ) (u g : ArchimedeanGL₃ K 2) (c : ℂ) (hF : ∀ y, F (u * y) = c * F y) :
    avS e l F (u * g) = c * avS e l F g := by
  induction l generalizing g with
  | nil => exact hF g
  | cons w l ih =>
    simp only [iteratedRealAverage_cons, avR, mul_assoc]
    simp_rw [ih]
    rw [← integral_const_mul]; congr 1; funext k; ring
theorem iteratedRealAverage_mul_right_of_commute (e : ℕ) (l : List (RP K)) (F : ArchimedeanGL₃ K 2 → ℂ) {c : ArchimedeanGL₃ K 2} (hc : ∀ w ∈ l, ∀ a, c * jJ w a = jJ w a * c) (x : ArchimedeanGL₃ K 2) :
    avS e l F (x * c) = avS e l (RankinSelbergTheory.S1.rtO c F) x := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih =>
    simp only [iteratedRealAverage_cons, avR]
    congr 1; funext k
    rw [mul_assoc, hc w (List.mem_cons_self ..), ← mul_assoc, ih (fun w' m => hc w' (List.mem_cons_of_mem _ m))]
theorem iteratedRealAverage_mul_orthogonal (e : ℕ) (l : List (RP K)) (F : ArchimedeanGL₃ K 2 → ℂ) {v : RP K} (hv : v ∈ l) {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) (x : ArchimedeanGL₃ K 2) :
    avS e l F (x * jJ v k) = xiM e k * avS e l F x := by
  have := LocalHarmonicAnalysis.Lr.hm_isHaarMeasure (MaximalCompactGL ℝ 2)
  induction l generalizing x with
  | nil => simp at hv
  | cons w l ih =>
    simp only [iteratedRealAverage_cons, avR]
    by_cases h : v = w
    · subst h
      have : ∀ k' : MaximalCompactGL ℝ 2, xiM e k'.1 * avS e l F (x * jJ v k * jJ v k'.1) =
          xiM e k * (xiM e (⟨k, hk⟩ * k' : MaximalCompactGL ℝ 2).1 * avS e l F (x * jJ v (⟨k, hk⟩ * k' : MaximalCompactGL ℝ 2).1)) := fun k' => by
        rw [Subgroup.coe_mul, map_mul, map_mul, mul_assoc x]
        linear_combination (- xiM e k'.1 * avS e l F (x * (jJ v k * jJ v k'.1))) * xi_sq e k
      simp_rw [this]
      rw [integral_const_mul]
      congr 1
      exact integral_mul_left_eq_self (fun k' : MaximalCompactGL ℝ 2 => xiM e k'.1 * avS e l F (x * jJ v k'.1)) (⟨k, hk⟩ : MaximalCompactGL ℝ 2)
    · have hl : v ∈ l := (List.mem_cons.1 hv).resolve_left h
      have : ∀ k' : MaximalCompactGL ℝ 2, xiM e k'.1 * avS e l F (x * jJ v k * jJ w k'.1) = xiM e k * (xiM e k'.1 * avS e l F (x * jJ w k'.1)) := fun k' => by
        rw [mul_assoc, jJ_mul_comm_of_ne h, ← mul_assoc, ih hl]; ring
      simp_rw [this]
      rw [integral_const_mul]
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter)
open RankinSelbergTheory.RankinSelbergArchimedeanGL2 (avL IteratedCompactAverage goodOp_iteratedAverage embed_lift_iteratedAverage iteratedCompactAverage_comm)
variable {K : Type} [Field K] [NumberField K]
def spS (S : Finset (RP K)) (g : G K 2) : G K 2 := ((fun v => if v ∈ S then g.1.1 v else 1, g.1.2), 1)
def reS (S : Finset (RP K)) (g : G K 2) : G K 2 := ((fun v => if v ∈ S then 1 else g.1.1 v, 1), g.2)
theorem eq_placesPart_mul_remainder (S : Finset (RP K)) (g : G K 2) : g = spS S g * reS S g := by
  refine Prod.ext (Prod.ext (funext fun v => ?_) (by simp [spS, reS])) (by simp [spS, reS])
  by_cases hv : v ∈ S <;> simp [spS, reS, hv]
section E
variable {π : Cusp K (Fin 2)} (D : Dat π) (h : D.s.re = 0) (e : ℕ)
def eR (w : RP K) : (tE D h).E →L[ℂ] (tE D h).E := eKj (twU (tE D h) (xiC e)) (jR w) (continuous_realPlaceEmbedding₂ w)
theorem eR_apply₂ (w : RP K) (z) : eR D h e w z = ∫ k : MaximalCompactGL ℝ 2, xiM e k.1 • (tE D h).ρ (jR w k.1) z ∂hm _ := by
  rw [eR, eKj_ap]
  refine integral_congr_ae (.of_forall fun k => ?_)
  exact congrArg (· • (tE D h).ρ (jR w k.1) z) (globalSignDetCharacter_realPlaceEmbedding e w k.1)
theorem eR_rho_comm (w : RP K) {c : G K 2} (hc : ∀ a, c * jR w a = jR w a * c) (z) :
    eR D h e w ((tE D h).ρ c z) = (tE D h).ρ c (eR D h e w z) := by
  have := eKj_comm (twU (tE D h) (xiC e)) (jR w) (continuous_realPlaceEmbedding₂ w) hc z
  have a : (twU (tE D h) (xiC e)).ρ c z = xiG e c • (tE D h).ρ c z := rfl
  have b : ∀ y, (twU (tE D h) (xiC e)).ρ c y = xiG e c • (tE D h).ρ c y := fun _ => rfl
  rw [a, b, map_smul] at this
  have c0 : xiG e c ≠ 0 := fun e0 => by have := globalSignDetCharacter_mul_self e c; rw [e0] at this; simp at this
  exact smul_right_injective _ c0 this
def RealPlaceAverages (l : List (RP K)) : (tE D h).E →L[ℂ] (tE D h).E :=
  l.foldr (fun w Q => eR D h e w ∘L Q) (ContinuousLinearMap.id ℂ _)
theorem QS_cons_eq_comp (w : RP K) (l : List (RP K)) : RealPlaceAverages D h e (w :: l) = eR D h e w ∘L RealPlaceAverages D h e l := rfl
theorem QS_rho_comm (l : List (RP K)) {c : G K 2} (hc : ∀ w ∈ l, c.1.1 w = 1) (z) :
    RealPlaceAverages D h e l ((tE D h).ρ c z) = (tE D h).ρ c (RealPlaceAverages D h e l z) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [QS_cons_eq_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ih fun w' m => hc w' (List.mem_cons_of_mem _ m), eR_rho_comm _ _ _ _ (comm_of (hc w (List.mem_cons_self ..)))]
theorem embedding_lift_realPlaceAverage (w : RP K) {ψ : G K 2 → ℂ} (hψ : ψ ∈ π.1) (hmem : lift (avR e w) ψ ∈ π.1) :
    D.i ⟨lift (avR e w) ψ, hmem⟩ = eR D h e w (D.i ⟨ψ, hψ⟩) := by
  have := maximalCompact_prob
  have pc : Continuous fun k : MaximalCompactGL ℝ 2 => (jR w k.1 : G K 2) := (continuous_realPlaceEmbedding₂ w).comp continuous_subtype_val
  have αc : Continuous fun k : MaximalCompactGL ℝ 2 => xiM e k.1 := (xi_cont e).comp continuous_subtype_val
  obtain ⟨χ, e1, e2⟩ := D.conv (MaximalCompactGL ℝ 2) (hm _) (fun k => jR w k.1) pc (fun k => xiM e k.1) αc ⟨ψ, hψ⟩
  have : (⟨lift (avR e w) ψ, hmem⟩ : π.1) = χ := Subtype.ext (by show lift (avR e w) ψ = _; rw [e1, lift_realPlaceAverage_eq_integral])
  rw [this, e2, eR_apply₂]
  refine integral_congr_ae (.of_forall fun k => ?_)
  show (xiM e k.1 * Complex.exp (D.s * ↑(tG (jR w k.1)))) • D.E.ρ (jR w k.1) _ = xiM e k.1 • Complex.exp (D.s * ↑(tG (jR w k.1))) • D.E.ρ (jR w k.1) _
  rw [smul_smul]
theorem embedding_lift_eq_realPlaceAverages (hu : π.Unitary) (l : List (RP K)) {ψ : G K 2 → ℂ} (hψ : ψ ∈ π.1) (hs : IsSmoothBoundedCuspidal ψ) :
    D.i ⟨lift (avS e l) ψ, (goodOp_iteratedRealAverage e l).mem π hu ψ hψ hs⟩ = RealPlaceAverages D h e l (D.i ⟨ψ, hψ⟩) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    have m := (goodOp_iteratedRealAverage e l).mem π hu ψ hψ hs
    have e' : lift (avS e (w :: l)) ψ = lift (avR e w) (lift (avS e l) ψ) := rfl
    have : (⟨lift (avS e (w :: l)) ψ, (goodOp_iteratedRealAverage e (w :: l)).mem π hu ψ hψ hs⟩ : π.1) =
        ⟨lift (avR e w) (lift (avS e l) ψ), e' ▸ (goodOp_iteratedRealAverage e (w :: l)).mem π hu ψ hψ hs⟩ := Subtype.ext e'
    rw [this, embedding_lift_realPlaceAverage D h e w m, ih, QS_cons_eq_comp]; rfl
theorem exists_QS_apply_ne_zero (hne : ∀ w : RP K, ∃ y, eR D h e w y ≠ 0) (Q₀ : (tE D h).E →L[ℂ] (tE D h).E) (z₀) (hz₀ : Q₀ z₀ ≠ 0)
    (hQ : ∀ c : G K 2, c.1.2 = 1 → ∀ z, Q₀ ((tE D h).ρ c z) = (tE D h).ρ c (Q₀ z)) (l : List (RP K)) (hl : l.Nodup) :
    ∃ z, RealPlaceAverages D h e l (Q₀ z) ≠ 0 := by
  induction l with
  | nil => exact ⟨z₀, hz₀⟩
  | cons w l ih =>
    obtain ⟨z, hz⟩ := ih (List.nodup_cons.1 hl).2
    have wl : w ∉ l := (List.nodup_cons.1 hl).1
    by_contra! hc
    obtain ⟨y, hy⟩ := hne w
    set ew := eR D h e w
    set W : Submodule ℂ (tE D h).E :=
      { carrier := {x | ∀ g, ew ((tE D h).ρ g x) = 0}
        add_mem' := fun {a b} ha hb g => by rw [map_add, map_add, ha g, hb g, add_zero]
        zero_mem' := fun g => by rw [map_zero, map_zero]
        smul_mem' := fun c {a} ha g => by rw [map_smul, map_smul, ha g, smul_zero] }
    have cl : IsClosed (W : Set (tE D h).E) := by
      have : (W : Set (tE D h).E) = ⋂ g, {x | ew ((tE D h).ρ g x) = 0} := by ext; simp [W]
      rw [this]; exact isClosed_iInter fun g => isClosed_eq (ew.continuous.comp ((tE D h).ρ g).continuous) continuous_const
    have mem : RealPlaceAverages D h e l (Q₀ z) ∈ W := fun g => by
      set S := l.toFinset
      rw [eq_placesPart_mul_remainder S g, rep_mul_apply_real (tE D h), ← QS_rho_comm D h e l (c := reS S g) (fun w' m => by have : w' ∈ S := List.mem_toFinset.2 m; simp [reS, this]),
        ← hQ (reS S g) rfl]
      have c2 : ∀ a, spS S g * jR w a = jR w a * spS S g := comm_of (by have : w ∉ S := fun m => wl (List.mem_toFinset.1 m); simp [spS, this])
      rw [show ew = eR D h e w from rfl, eR_rho_comm D h e w c2]
      have := hc (((tE D h).ρ (reS S g)) z)
      rw [QS_cons_eq_comp, ContinuousLinearMap.comp_apply] at this
      rw [this, map_zero]
    rcases (tE D h).irr W cl (fun g x hx g' => by show ew ((tE D h).ρ g' ((tE D h).ρ g x)) = 0; rw [← rep_mul_apply_real (tE D h)]; exact hx _) with e' | e'
    · have : RealPlaceAverages D h e l (Q₀ z) ∈ W := mem; rw [e'] at this; exact hz this
    · have := (e' ▸ Submodule.mem_top : y ∈ W) 1
      rw [map_one] at this; exact hy this
end E
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular)
open RankinSelbergTheory.RankinSelbergArchimedeanGL2 (avL IteratedCompactAverage goodOp_iteratedAverage embed_lift_iteratedAverage iteratedCompactAverage_comm exists_QL_ne_zero maximalCompactAverage complexPlaceEmbedding₂ complexPlaceInclusion_eq_arch lift_pureWhittaker pW_inl_of_apply_one partialWhittakerCoefficient_const_mul rightTranslateOperator_left_equivariant iteratedAverage_left_equivariant iteratedAverage_mul_maximalCompact sphW mvF goodOp_maximalCompactAverage
  fac_op)
variable {K : Type} [Field K] [NumberField K]
structure IsSignTwistedWhittaker (π : Cusp K (Fin 2)) (e : ℕ) (ωr : GL (Fin 2) ℝ → ℂ) (ωc : GL (Fin 2) ℂ → ℂ) (w : ArchimedeanGL₃ K 2 → ℂ) : Prop where
  ne : w ≠ 0
  fac : Fac false π w
  cont : Continuous w
  eqv : ∀ u, IsArchimedeanUnitriangular u → ∀ g, w (u * g) = cb false u * w g
  fixC : ∀ v : CP K, ∀ k ∈ MaximalCompactGL ℂ 2, ∀ x, w (x * complexPlaceEmbedding₂ v k) = w x
  fixR : ∀ v : RP K, ∀ k ∈ MaximalCompactGL ℝ 2, ∀ x, w (x * jJ v k) = xiM e k * w x
  mvC : ∀ (v : CP K) h x, ∫ k : MaximalCompactGL ℂ 2, w (x * complexPlaceEmbedding₂ v (k.1 * h)) ∂hm _ = ωc h * w x
  mvR : ∀ (v : RP K) h x, ∫ k : MaximalCompactGL ℝ 2, xiM e (k.1 * h) * w (x * jJ v (k.1 * h)) ∂hm _ = ωr h * w x
  wk : ∃ φ, IsSmoothBoundedCuspidal φ ∧ ∀ x, w x = PartialWhittakerCoefficient (χb K false) 1 φ (x, 1)
theorem exists_isSignTwistedWhittaker (F : FacEx) {π : Cusp K (Fin 2)} {e : ℕ} {u₁ u₂ : ℂ} (hu : π.Unitary) (hM : MaassInf π e u₁ u₂)
    (hμ : |(u₁ - u₂).re| < 1) (hW : ∃ W₀, Adm false π W₀ ∧ ∀ v, W₀ v 1 = 1) :
    ∃ w, IsSignTwistedWhittaker π e (RankinSelbergTheory.SignTwist₂.ωs u₁ u₂) (RankinSelbergTheory.RankinSelbergArchimedeanGL2.ωs u₁ u₂) w := by
  obtain ⟨-, -, w₀, w₀c, w₀1, w₀N, hw₀⟩ := F K 2 π false two_pos hu
  have F₀ := hw₀ π hu (same_self π)
  obtain ⟨W₀, hW₀, W1⟩ := hW
  obtain ⟨φ₀, m₀, s₀, e₀⟩ := F₀ W₀ hW₀
  obtain ⟨D, h, -, -⟩ := exists_archimedeanWhittakerModel two_pos hu false (Measure.haar)
  set E := tE D h
  have hneC : ∀ v : CP K, ∃ y, RankinSelbergTheory.RankinSelbergArchimedeanGL2.eKj E (jC v) (continuous_complexPlaceEmbedding v) y ≠ 0 := fun v => by
    obtain ⟨A, S, hA⟩ := sphW hμ hM D h v
    obtain ⟨y, y0, hy⟩ := (RankinSelbergTheory.RankinSelbergArchimedeanGL2.mvE E (jC v) (continuous_complexPlaceEmbedding v) (RankinSelbergTheory.RankinSelbergArchimedeanGL2.exists_decomposition_commuting_complexPlace v) S hA).2
    exact ⟨y, by rwa [RankinSelbergTheory.RankinSelbergArchimedeanGL2.eKj_of_fix E _ _ hy]⟩
  have hneR : ∀ v : RP K, ∃ y, eR D h e v y ≠ 0 := fun v => by
    obtain ⟨A, S, hA⟩ := exists_spherical_real_component_twist hμ hM D h v
    obtain ⟨y, y0, hy⟩ := (mvE (twU E (xiC e)) (jR v) (continuous_realPlaceEmbedding₂ v) (exists_eq_commuting_mul_realPlaceEmbedding v) S hA).2
    exact ⟨y, by rw [eR, eKj_of_fix _ _ _ hy]; exact y0⟩
  set lc := (Finset.univ : Finset (CP K)).toList
  have ndc : lc.Nodup := Finset.nodup_toList _
  have mlc : ∀ v, v ∈ lc := fun v => Finset.mem_toList.2 (Finset.mem_univ v)
  set lr := (Finset.univ : Finset (RP K)).toList
  have ndr : lr.Nodup := Finset.nodup_toList _
  have mlr : ∀ v, v ∈ lr := fun v => Finset.mem_toList.2 (Finset.mem_univ v)
  set A : Op K 2 := fun F => avS e lr (avL lc F)
  have gA : GoodOp A := RankinSelbergTheory.S1.GoodOp.comp (goodOp_iteratedRealAverage e lr) (goodOp_iteratedAverage lc)
  set T : ArchimedeanGL₃ K 2 → Op K 2 := fun x F => A (rtO x F)
  have gT : ∀ x, GoodOp (T x) := fun x => RankinSelbergTheory.S1.GoodOp.comp gA (goodOp_rightTranslate x)
  set Q : E.E →L[ℂ] E.E := RealPlaceAverages D h e lr ∘L IteratedCompactAverage D h lc
  have iA : ∀ {ψ : G K 2 → ℂ} (hψ : ψ ∈ π.1) (hs : IsSmoothBoundedCuspidal ψ), D.i ⟨lift A ψ, gA.mem π hu ψ hψ hs⟩ = Q (D.i ⟨ψ, hψ⟩) := fun {ψ} hψ hs => by
    have m := (goodOp_iteratedAverage lc).mem π hu ψ hψ hs
    have s := (goodOp_iteratedAverage lc).sc ψ hs
    have := embedding_lift_eq_realPlaceAverages D h e hu lr m s
    rw [embed_lift_iteratedAverage D h hu lc hψ hs] at this
    exact this
  have eqi : ∀ x (ψ : π.1), D.i ⟨rt x ψ.1, π.rinv x _ ψ.2⟩ = E.ρ x (D.i ψ) := fun x ψ => D.eqv x ψ
  obtain ⟨x₀, hx₀⟩ : ∃ x, T x w₀ ≠ 0 := by
    by_contra! hc
    obtain ⟨zc, hzc⟩ := RankinSelbergTheory.RankinSelbergArchimedeanGL2.exists_QL_ne_zero D h hneC lc ndc
    obtain ⟨z, hz⟩ := exists_QS_apply_ne_zero D h e hneR (IteratedCompactAverage D h lc) zc hzc (fun c hc z => iteratedCompactAverage_comm D h lc (fun w _ => congrFun hc w) z) lr ndr
    have key : ∀ g : G K 2, Q (E.ρ g (D.i ⟨φ₀, m₀⟩)) = 0 := fun g => by
      set ψ := SymplecticTransfer.rt ((1, g.2) : G K 2) φ₀
      have mψ : ψ ∈ π.1 := π.rinv _ _ m₀
      have sψ : IsSmoothBoundedCuspidal ψ := (RankinSelbergTheory.L2.inv K 2 φ₀ s₀).2.2.1 _
      have mψ' := (goodOp_rightTranslate (K := K) g.1).mem π hu ψ mψ sψ
      have sψ' := (goodOp_rightTranslate (K := K) g.1).sc ψ sψ
      have z0 : lift (T g.1) ψ = 0 := by
        refine eq_zero_of_WK_eq_zero two_pos (additiveCharacter_property false) ((gT g.1).mem π hu ψ mψ sψ) fun g' => ?_
        rw [(gT g.1).wk _ _ _ (additiveCharacter_property false) sψ]
        have : PartialWhittakerCoefficient (χb K false) 1 ψ = fun g'' => pW w₀ W₀ (g'' * (1, g.2)) := by
          funext g''; rw [show ψ = SymplecticTransfer.rt ((1, g.2) : G K 2) φ₀ from rfl, partialWhittakerCoefficient_rightTranslate₂, e₀]
        rw [this]
        have e3 : (fun g'' : G K 2 => pW w₀ W₀ (g'' * (1, g.2))) = SymplecticTransfer.rt ((1, g.2) : G K 2) (pW w₀ W₀) := rfl
        have e4 : lift (T g.1) (pW w₀ W₀) = 0 := by rw [lift_pureWhittaker (gT g.1), hc g.1]; funext y; simp [pW]
        have e5 : lift (T g.1) (SymplecticTransfer.rt ((1, g.2) : G K 2) (pW w₀ W₀)) = SymplecticTransfer.rt ((1, g.2) : G K 2) (lift (T g.1) (pW w₀ W₀)) := by
          funext y; simp only [lift, SymplecticTransfer.rt, Prod.fst_mul, Prod.snd_mul, mul_one]; congr 1; funext y'; congr 1; ext <;> simp
        rw [e3, e5, e4]; rfl
      have i1 := iA mψ' sψ'
      have i2 : D.i ⟨lift (rtO g.1) ψ, mψ'⟩ = E.ρ (g.1, 1) (D.i ⟨ψ, mψ⟩) := by
        rw [← eqi]; congr 2; exact lift_rightTranslate g.1 ψ
      have i3 : D.i ⟨ψ, mψ⟩ = E.ρ (1, g.2) (D.i ⟨φ₀, m₀⟩) := eqi _ ⟨φ₀, m₀⟩
      have i4 : (⟨lift A (lift (rtO g.1) ψ), gA.mem π hu _ mψ' sψ'⟩ : π.1) = 0 :=
        Subtype.ext (show lift (T g.1) ψ = 0 from z0)
      rw [i4, map_zero, i2, i3, ← rep_mul_apply_real] at i1
      rw [show g = (g.1, 1) * (1, g.2) by ext <;> simp]
      exact i1.symm
    set W : Submodule ℂ E.E := { carrier := {x | ∀ g, Q (E.ρ g x) = 0}
                                 add_mem' := fun {a b} ha hb g => by rw [map_add, map_add, ha g, hb g, add_zero]
                                 zero_mem' := fun g => by rw [map_zero, map_zero]
                                 smul_mem' := fun c {a} ha g => by rw [map_smul, map_smul, ha g, smul_zero] }
    have cl : IsClosed (W : Set E.E) := by
      have : (W : Set E.E) = ⋂ g, {x | Q (E.ρ g x) = 0} := by ext; simp [W]
      rw [this]; exact isClosed_iInter fun g => isClosed_eq (Q.continuous.comp (E.ρ g).continuous) continuous_const
    have φ0 : D.i ⟨φ₀, m₀⟩ ≠ 0 := fun e => by
      have : (⟨φ₀, m₀⟩ : π.1) = 0 := D.inj (by rw [e, map_zero])
      have c1 := congrFun e₀ 1
      rw [show φ₀ = 0 from congrArg Subtype.val this] at c1
      have : PartialWhittakerCoefficient (χb K false) 1 (0 : G K 2 → ℂ) 1 = 0 := by simp [PartialWhittakerCoefficient]
      rw [this, show (1 : G K 2) = ((1 : ArchimedeanGL₃ K 2), (1 : GF K 2)) from rfl, pW_inl_of_apply_one w₀ W1, w₀1] at c1
      exact one_ne_zero c1.symm
    rcases E.irr W cl (fun g x hx g' => by show Q (E.ρ g' (E.ρ g x)) = 0; rw [← rep_mul_apply_real]; exact hx _) with e' | e'
    · have : D.i ⟨φ₀, m₀⟩ ∈ W := key; rw [e'] at this; exact φ0 this
    · have := (e' ▸ Submodule.mem_top : z ∈ W) 1
      rw [map_one] at this; exact hz this
  set w := T x₀ w₀
  set φ₁ := lift (T x₀) φ₀
  have m₁ : φ₁ ∈ π.1 := (gT x₀).mem π hu φ₀ m₀ s₀
  have s₁ : IsSmoothBoundedCuspidal φ₁ := (gT x₀).sc φ₀ s₀
  have e₁ : PartialWhittakerCoefficient (χb K false) 1 φ₁ = pW w W₀ := by rw [(gT x₀).wk _ _ _ (additiveCharacter_property false) s₀, e₀, lift_pureWhittaker (gT x₀)]
  have ww : ∀ x, w x = PartialWhittakerCoefficient (χb K false) 1 φ₁ (x, 1) := fun x => by rw [e₁, pW_inl_of_apply_one w W1]
  have fixC0 : ∀ (F : ArchimedeanGL₃ K 2 → ℂ) (v : CP K), ∀ k ∈ MaximalCompactGL ℂ 2, ∀ x, A F (x * complexPlaceEmbedding₂ v k) = A F x := fun F v k hk x => by
    simp only [A]
    rw [iteratedRealAverage_mul_right_of_commute e lr _ (fun w _ a => (realPlaceEmbedding_comm_complexPlaceEmbedding w v a k).symm)]
    congr 1; funext y; exact iteratedAverage_mul_maximalCompact lc F (mlc v) hk y
  have fixR0 : ∀ (F : ArchimedeanGL₃ K 2 → ℂ) (v : RP K), ∀ k ∈ MaximalCompactGL ℝ 2, ∀ x, A F (x * jJ v k) = xiM e k * A F x := fun F v k hk x =>
    iteratedRealAverage_mul_orthogonal e lr _ (mlr v) hk x
  have fix₁ : ∀ v : CP K, ∀ k ∈ MaximalCompactGL ℂ 2, ∀ g, φ₁ (g * jC v k) = φ₁ g := fun v k hk g => by
    simp only [φ₁, lift, T, Prod.fst_mul, Prod.snd_mul, complexPlaceInclusion_eq_arch, mul_one]
    exact fixC0 _ v k hk g.1
  have fixR₁ : ∀ v : RP K, ∀ k ∈ MaximalCompactGL ℝ 2, ∀ g, φ₁ (g * jR v k) = xiM e k * φ₁ g := fun v k hk g => by
    simp only [φ₁, lift, T, Prod.fst_mul, Prod.snd_mul, realPlaceEmbedding_eq, mul_one]
    exact fixR0 _ v k hk g.1
  refine ⟨w, ⟨hx₀, fac_op (T := T x₀) hu F₀ (gT x₀), ?_, fun u hu' g => ?_, fun v k hk x => fixC0 _ v k hk x,
    fun v k hk x => fixR0 _ v k hk x, fun v h' x => ?_, fun v h' x => ?_, φ₁, s₁, ww⟩⟩
  · have c := (continuous_partialWhittakerCoefficient (additiveCharacter_property false) s₁.cont 1).comp (continuous_id.prodMk (continuous_const (y := (1 : GF K 2))))
    exact c.congr fun x => (ww x).symm
  · exact iteratedRealAverage_mul_left e lr _ u g _ fun y => iteratedAverage_left_equivariant lc _ u y _ (rightTranslateOperator_left_equivariant x₀ w₀ u _ (w₀N u hu'))
  ·
    set T' : Op K 2 := fun F => maximalCompactAverage v (rtO (complexPlaceEmbedding₂ v h') F)
    have gT' : GoodOp T' := RankinSelbergTheory.S1.GoodOp.comp (goodOp_maximalCompactAverage v) (goodOp_rightTranslate _)
    have l1 : lift T' φ₁ = fun g => RankinSelbergTheory.RankinSelbergArchimedeanGL2.ωs u₁ u₂ h' * φ₁ g := by
      funext g
      obtain ⟨A', S, hA⟩ := sphW hμ hM D h v
      rw [← mvF D h v S hA m₁ (fix₁ v) g h']
      simp only [T', lift, maximalCompactAverage, rtO]
      refine integral_congr_ae (.of_forall fun k => ?_)
      simp only
      congr 1; ext <;> simp [complexPlaceInclusion_eq_arch, mul_assoc]
    have l2 := congrFun (gT'.wk (χb K false) 1 φ₁ (additiveCharacter_property false) s₁) ((x, 1) : G K 2)
    rw [l1, partialWhittakerCoefficient_const_mul, e₁] at l2
    rw [pW_inl_of_apply_one w W1] at l2
    rw [l2]
    simp only [lift, T', maximalCompactAverage, rtO, pW_inl_of_apply_one w W1]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [map_mul, mul_assoc]
  ·
    set T' : Op K 2 := fun F => avR e v (rtO (jJ v h') F)
    have gT' : GoodOp T' := RankinSelbergTheory.S1.GoodOp.comp (goodOp_realPlaceAverage e v) (goodOp_rightTranslate _)
    have l1 : lift T' φ₁ = fun g => (xiM e h' * RankinSelbergTheory.SignTwist₂.ωs u₁ u₂ h') * φ₁ g := by
      funext g
      obtain ⟨A', S, hA⟩ := exists_spherical_real_component_twist hμ hM D h v
      rw [mul_assoc, ← mean_value_property_real_place D h v S hA m₁ (fixR₁ v) g h', ← integral_const_mul]
      simp only [T', lift, avR, rtO]
      refine integral_congr_ae (.of_forall fun k => ?_)
      simp only
      have : (g.1 * jJ v k.1 * jJ v h', g.2) = g * jR v (k.1 * h') := by
        ext <;> simp [realPlaceEmbedding_eq, mul_assoc]
      rw [this, map_mul (xiM e)]
      linear_combination (- xiM e k.1 * φ₁ (g * jR v (k.1 * h'))) * xi_sq e h'
    have l2 := congrFun (gT'.wk (χb K false) 1 φ₁ (additiveCharacter_property false) s₁) ((x, 1) : G K 2)
    rw [l1, partialWhittakerCoefficient_const_mul, e₁] at l2
    rw [pW_inl_of_apply_one w W1] at l2
    simp only [lift, T', avR, rtO, pW_inl_of_apply_one w W1] at l2
    have l3 : ∫ k : MaximalCompactGL ℝ 2, xiM e (k.1 * h') * w (x * jJ v (k.1 * h')) ∂hm _ =
        xiM e h' * ∫ k : MaximalCompactGL ℝ 2, xiM e k.1 * w (x * jJ v k.1 * jJ v h') ∂hm _ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun k => ?_)
      simp only [map_mul, mul_assoc]; ring
    rw [l3, ← l2]
    linear_combination (RankinSelbergTheory.SignTwist₂.ωs u₁ u₂ h' * w x) * xi_sq e h'
end RankinSelbergTheory.SignTwist₂
end
end
section
open MeasureTheory Set Filter Topology Matrix
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
def dd (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : GL (Fin 2) ℝ := ⟨!![a, 0; 0, b], !![a⁻¹, 0; 0, b⁻¹], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]⟩
def RR (g : GL (Fin 2) ℝ) : ℝ := g.val 1 0 ^ 2 + g.val 1 1 ^ 2
def NN (g : GL (Fin 2) ℝ) : ℝ := g.val 0 0 * g.val 1 0 + g.val 0 1 * g.val 1 1
theorem iwasawaRadius_pos_real (g : GL (Fin 2) ℝ) : 0 < RR g := by
  have d := g.det_ne_zero
  rw [Matrix.det_fin_two] at d
  by_contra! h
  simp only [RR] at h
  have h1 : g.val 1 0 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (g.val 1 1)]) (sq_nonneg _)
  have h2 : g.val 1 1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (g.val 1 0)]) (sq_nonneg _)
  simp at h1 h2
  exact d (by rw [h1, h2]; ring)
theorem sq_ne (g : GL (Fin 2) ℝ) : Real.sqrt (RR g) ≠ 0 := (Real.sqrt_pos.2 (iwasawaRadius_pos_real g)).ne'
theorem ad_ne (g : GL (Fin 2) ℝ) : |g.val.det| / Real.sqrt (RR g) ≠ 0 := div_ne_zero (abs_ne_zero.2 g.det_ne_zero) (sq_ne g)
def bI (g : GL (Fin 2) ℝ) : GL (Fin 2) ℝ := upperUnipotentReal (NN g / RR g) * dd _ _ (ad_ne g) (sq_ne g)
theorem bI_val (g : GL (Fin 2) ℝ) : (bI g).val =
    !![|g.val.det| / Real.sqrt (RR g), NN g / RR g * Real.sqrt (RR g); 0, Real.sqrt (RR g)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bI, upperUnipotentReal, dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem gram (g : GL (Fin 2) ℝ) : (bI g).val * (bI g).valᵀ = g.val * g.valᵀ := by
  have r0 := sq_ne g
  have hr2 : Real.sqrt (RR g) ^ 2 = RR g := Real.sq_sqrt (iwasawaRadius_pos_real g).le
  have R0 : RR g ≠ 0 := (iwasawaRadius_pos_real g).ne'
  have hD : g.val.det = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := Matrix.det_fin_two _
  rw [bI_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [div_mul_div_comm, ← pow_two, ← pow_two, ← pow_two, sq_abs, mul_pow, hr2, hD]
    field_simp
    simp only [NN, RR]; ring
  · rw [mul_assoc, ← pow_two, hr2]; field_simp; simp only [NN]; try ring
  · rw [show √(RR g) * (NN g / RR g * √(RR g)) = NN g / RR g * √(RR g) ^ 2 by ring, hr2]; field_simp; simp only [NN]; try ring
  · rw [← pow_two, hr2]; simp only [RR]; ring
theorem borelPart_inv_mul_mem_orthogonal (g : GL (Fin 2) ℝ) : (bI g)⁻¹ * g ∈ MaximalCompactGL ℝ 2 := by
  rw [MaximalCompactGL, Loc.mem_unitaryMaximalCompact]
  set M := ((bI g)⁻¹ * g).val
  have h1 : M * Mᵀ = 1 := by
    have e : g.val = (bI g).val * M := by simp [M, ← mul_assoc]
    have hb : (bI g).val * ((bI g)⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hb' : ((bI g)⁻¹).val * (bI g).val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have g2 := gram g
    rw [e, transpose_mul, ← mul_assoc, mul_assoc (bI g).val M] at g2
    have := congrArg (fun X => ((bI g)⁻¹).val * X * ((bI g)⁻¹).valᵀ) g2
    rw [← mul_assoc, ← mul_assoc, hb', one_mul, mul_assoc, ← transpose_mul, hb', transpose_one, mul_one] at this
    rw [← mul_assoc, hb', one_mul] at this
    exact this.symm
  have h2 : Mᵀ * M = 1 := mul_eq_one_comm.1 h1
  rw [conjTranspose_eq_transpose_of_trivial]; exact h2
def cc (k : GL (Fin 2) ℝ) : ℝ := k.val 1 1 ^ 2 - k.val 1 0 ^ 2
def ss (k : GL (Fin 2) ℝ) : ℝ := k.val 0 0 * k.val 1 0 - k.val 0 1 * k.val 1 1
theorem k_rel {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) :
    k.val 0 0 ^ 2 + k.val 1 0 ^ 2 = 1 ∧ k.val 0 1 ^ 2 + k.val 1 1 ^ 2 = 1 ∧ k.val 0 0 * k.val 0 1 + k.val 1 0 * k.val 1 1 = 0 ∧
    k.val 0 0 ^ 2 + k.val 0 1 ^ 2 = 1 ∧ k.val 1 0 ^ 2 + k.val 1 1 ^ 2 = 1 ∧ k.val 0 0 * k.val 1 0 + k.val 0 1 * k.val 1 1 = 0 := by
  have h1 : k.val.conjTranspose * k.val = 1 := Loc.mem_unitaryMaximalCompact.1 hk
  have h2 : k.val * k.val.conjTranspose = 1 := mul_eq_one_comm.1 h1
  have a := fun i j => congrFun (congrFun h1 i) j
  have b := fun i j => congrFun (congrFun h2 i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, star_trivial, one_apply] at a b
  have a0 := a 0 0; have a1 := a 1 1; have a2 := a 0 1; have b0 := b 0 0; have b1 := b 1 1; have b2 := b 0 1
  simp at a0 a1 a2 b0 b1 b2
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
theorem cos_sq_add_sin_sq_of_mem_orthogonal {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) : cc k ^ 2 + ss k ^ 2 = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := k_rel hk
  simp only [cc, ss]
  have e : (k.val 1 1 ^ 2 - k.val 1 0 ^ 2) ^ 2 + (k.val 0 0 * k.val 1 0 - k.val 0 1 * k.val 1 1) ^ 2 =
      (k.val 1 0 ^ 2 + k.val 1 1 ^ 2) ^ 2 + (k.val 0 0 * k.val 1 0 + k.val 0 1 * k.val 1 1) ^ 2 -
        4 * k.val 1 0 * k.val 1 1 * (k.val 0 0 * k.val 0 1 + k.val 1 0 * k.val 1 1) := by ring
  rw [e, h5, h6, h3]; ring
theorem cc_abs {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) : |cc k| ≤ 1 := by
  have := cos_sq_add_sin_sq_of_mem_orthogonal hk
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (ss k)])
def aT (τ : ℝ) : GL (Fin 2) ℝ := dd (Real.exp (τ / 2)) (Real.exp (-(τ / 2))) (Real.exp_pos _).ne' (Real.exp_pos _).ne'
theorem aT_add (a b : ℝ) : aT (a + b) = aT a * aT b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [aT, dd, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add] <;> ring_nf
theorem torus_mul_upperUnipotent (τ s : ℝ) : aT τ * upperUnipotentReal s = upperUnipotentReal (Real.exp τ * s) * aT τ := by
  have e : Real.exp τ * Real.exp (-(τ / 2)) = Real.exp (τ / 2) := by rw [← Real.exp_add]; ring_nf
  ext i j; fin_cases i <;> fin_cases j <;> simp [aT, dd, upperUnipotentReal, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-s) * e
def CoshSubSinh (c t : ℝ) : ℝ := Real.cosh (2 * t) - c * Real.sinh (2 * t)
theorem Rf_pos_of_abs_le_one {c : ℝ} (hc : |c| ≤ 1) (t : ℝ) : 0 < CoshSubSinh c t := by
  have h1 : |Real.sinh (2 * t)| < Real.cosh (2 * t) := by
    rw [abs_lt]; constructor <;> nlinarith [Real.cosh_sub_sinh (2 * t), Real.cosh_add_sinh (2 * t), Real.exp_pos (2 * t), Real.exp_pos (-(2 * t))]
  have h2 : |c * Real.sinh (2 * t)| ≤ |Real.sinh (2 * t)| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc
  have := le_abs_self (c * Real.sinh (2 * t))
  simp only [CoshSubSinh]; linarith
theorem RR_mul_aT_eq_Rf {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) (t : ℝ) : RR (k * aT (2 * t)) = CoshSubSinh (cc k) t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := k_rel hk
  have hc : Real.cosh (2 * t) = (Real.exp t ^ 2 + Real.exp (-t) ^ 2) / 2 := by
    rw [Real.cosh_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 3 <;> push_cast <;> ring_nf
  have hs : Real.sinh (2 * t) = (Real.exp t ^ 2 - Real.exp (-t) ^ 2) / 2 := by
    rw [Real.sinh_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 3 <;> push_cast <;> ring_nf
  simp only [RR, CoshSubSinh, cc, hc, hs, aT, dd, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  linear_combination ((Real.exp t ^ 2 + Real.exp (-t) ^ 2) / 2) * h5
theorem unipotentCoordinate_orthogonal_mul_torus {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) (t : ℝ) : NN (k * aT (2 * t)) = ss k * Real.sinh (2 * t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := k_rel hk
  have hc : Real.cosh (2 * t) = (Real.exp t ^ 2 + Real.exp (-t) ^ 2) / 2 := by
    rw [Real.cosh_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 3 <;> push_cast <;> ring_nf
  have hs : Real.sinh (2 * t) = (Real.exp t ^ 2 - Real.exp (-t) ^ 2) / 2 := by
    rw [Real.sinh_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 3 <;> push_cast <;> ring_nf
  simp only [NN, ss, hs, aT, dd, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  linear_combination ((Real.exp t ^ 2 + Real.exp (-t) ^ 2) / 2) * h6
def XX (k : GL (Fin 2) ℝ) (t : ℝ) : ℝ := ss k * Real.sinh (2 * t) / CoshSubSinh (cc k) t
def LL (k : GL (Fin 2) ℝ) (t : ℝ) : ℝ := -Real.log (CoshSubSinh (cc k) t)
theorem det_aT (τ : ℝ) : (aT τ).val.det = 1 := by
  rw [Matrix.det_fin_two]; simp [aT, dd, ← Real.exp_add]
theorem det_k {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) : |k.val.det| = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := k_rel hk
  rw [Matrix.det_fin_two]
  refine (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 ?_
  rw [sq_abs]
  linear_combination (k.val 0 0 ^ 2 + k.val 0 1 ^ 2) * h5 + h4 - (k.val 0 0 * k.val 1 0 + k.val 0 1 * k.val 1 1 + 0) * h6
theorem bI_k {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) (t : ℝ) : bI (k * aT (2 * t)) = upperUnipotentReal (XX k t) * aT (LL k t) := by
  have hR := Rf_pos_of_abs_le_one (cc_abs hk) t
  have e1 : Real.exp (LL k t / 2) = (Real.sqrt (CoshSubSinh (cc k) t))⁻¹ := by
    rw [LL, Real.sqrt_eq_rpow, ← Real.rpow_neg hR.le, Real.rpow_def_of_pos hR]; congr 1; ring
  have e2 : Real.exp (-(LL k t / 2)) = Real.sqrt (CoshSubSinh (cc k) t) := by
    rw [Real.exp_neg, e1, inv_inv]
  have hd : |(k * aT (2 * t)).val.det| = 1 := by
    rw [Units.val_mul, Matrix.det_mul, det_aT, mul_one, det_k hk]
  refine Units.ext ?_
  rw [bI_val, hd, RR_mul_aT_eq_Rf hk, unipotentCoordinate_orthogonal_mul_torus hk]
  ext i j; fin_cases i <;> fin_cases j <;> simp [aT, dd, upperUnipotentReal, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, XX]
theorem xi_bI (e : ℕ) {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) (t : ℝ) : xiM e (bI (k * aT (2 * t))) = 1 := by
  rw [bI_k hk, signDetCharacter_apply, Units.val_mul, Matrix.det_mul, det_aT, Matrix.det_fin_two]
  simp [upperUnipotentReal, chR]
theorem integrable_restrict_orthogonal_real {F : GL (Fin 2) ℝ → ℝ} (h : Continuous F) : Integrable (fun k : MaximalCompactGL ℝ 2 => F k.1) (hm _) := by
  have := maximalCompact_prob
  exact (h.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem integral_orthogonal_mul_left {F : GL (Fin 2) ℝ → ℝ} {s : GL (Fin 2) ℝ} (hs : s ∈ MaximalCompactGL ℝ 2) :
    ∫ k : MaximalCompactGL ℝ 2, F (s * k.1) ∂hm _ = ∫ k : MaximalCompactGL ℝ 2, F k.1 ∂hm _ := by
  have := maximalCompact_haar
  exact integral_mul_left_eq_self (fun k : MaximalCompactGL ℝ 2 => F k.1) (⟨s, hs⟩ : MaximalCompactGL ℝ 2)
theorem cc_cont : Continuous cc := by unfold cc; fun_prop
theorem continuous_orthogonal_sin : Continuous ss := by unfold ss; fun_prop
def s1 : GL (Fin 2) ℝ := dd 1 (-1) one_ne_zero (neg_ne_zero.2 one_ne_zero)
theorem s1_mem : s1 ∈ MaximalCompactGL ℝ 2 := by
  rw [MaximalCompactGL, Loc.mem_unitaryMaximalCompact, conjTranspose_eq_transpose_of_trivial]
  ext i j; fin_cases i <;> fin_cases j <;> simp [s1, dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem q_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
def s2 : GL (Fin 2) ℝ := ⟨!![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹; -(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹],
  !![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹; (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹], by
  have := q_sq
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith, by
  have := q_sq
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith⟩
theorem s2_mem : s2 ∈ MaximalCompactGL ℝ 2 := by
  have := q_sq
  rw [MaximalCompactGL, Loc.mem_unitaryMaximalCompact, conjTranspose_eq_transpose_of_trivial]
  ext i j; fin_cases i <;> fin_cases j <;> simp [s2, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
theorem cc_s1 (k : GL (Fin 2) ℝ) : cc (s1 * k) = cc k := by simp [cc, s1, dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem ss_s1_mul (k : GL (Fin 2) ℝ) : ss (s1 * k) = -ss k := by simp [ss, s1, dd, Matrix.mul_apply, Fin.sum_univ_two]; ring
theorem cc_s2 {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) : cc (s2 * k) = ss k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := k_rel hk
  have hq := q_sq
  simp only [cc, ss, s2, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  set q := (Real.sqrt 2)⁻¹
  linear_combination ((k.val 1 1 - k.val 0 1) ^ 2 - (k.val 1 0 - k.val 0 0) ^ 2) * hq + (1 / 2) * h2 - (1 / 2) * h1
theorem orthogonal_second_moments : ∫ k : MaximalCompactGL ℝ 2, cc k.1 ^ 2 ∂hm _ = 1 / 2 ∧ ∫ k : MaximalCompactGL ℝ 2, ss k.1 ^ 2 ∂hm _ = 1 / 2 ∧
    ∫ k : MaximalCompactGL ℝ 2, cc k.1 * ss k.1 ∂hm _ = 0 := by
  have := maximalCompact_prob
  have e1 : ∫ k : MaximalCompactGL ℝ 2, cc k.1 ^ 2 ∂hm _ = ∫ k : MaximalCompactGL ℝ 2, ss k.1 ^ 2 ∂hm _ := by
    rw [← integral_orthogonal_mul_left (F := fun k => cc k ^ 2) s2_mem]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only; rw [cc_s2 k.2]
  have i1 := integrable_restrict_orthogonal_real (F := fun k => cc k ^ 2) (cc_cont.pow 2)
  have i2 := integrable_restrict_orthogonal_real (F := fun k => ss k ^ 2) (continuous_orthogonal_sin.pow 2)
  have sum : ∫ k : MaximalCompactGL ℝ 2, (cc k.1 ^ 2 + ss k.1 ^ 2) ∂hm _ = 1 := by
    have : ∀ k : MaximalCompactGL ℝ 2, cc k.1 ^ 2 + ss k.1 ^ 2 = 1 := fun k => cos_sq_add_sin_sq_of_mem_orthogonal k.2
    simp_rw [this]; simp
  rw [integral_add i1 i2, ← e1] at sum
  refine ⟨by linarith, by linarith, ?_⟩
  have e2 := integral_orthogonal_mul_left (F := fun k => cc k * ss k) s1_mem
  simp only [cc_s1, ss_s1_mul, mul_neg] at e2
  rw [integral_neg] at e2
  linarith
end RankinSelbergTheory.SignTwist₂
end
end
section
open MeasureTheory Set Filter Topology Matrix
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
def SinhCoshCombination (c t : ℝ) : ℝ := 2 * Real.sinh (2 * t) - 2 * c * Real.cosh (2 * t)
theorem d2t (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
theorem hasDerivAt_Rf (c t : ℝ) : HasDerivAt (CoshSubSinh c) (SinhCoshCombination c t) t := by
  have := (d2t t).cosh.sub ((d2t t).sinh.const_mul c)
  exact this.congr_deriv (by simp only [SinhCoshCombination]; ring)
theorem hasDerivAt_Rd (c t : ℝ) : HasDerivAt (SinhCoshCombination c) (4 * CoshSubSinh c t) t := by
  have := ((d2t t).sinh.const_mul 2).sub ((d2t t).cosh.const_mul (2 * c))
  exact this.congr_deriv (by simp only [CoshSubSinh]; ring)
def PP (k : GL (Fin 2) ℝ) (t : ℝ) : ℝ := -SinhCoshCombination (cc k) t / CoshSubSinh (cc k) t
def AA (k : GL (Fin 2) ℝ) (t : ℝ) : ℝ := 2 * ss k / CoshSubSinh (cc k) t ^ 2
section
variable {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2)
include hk
theorem hasDerivAt_LL (t : ℝ) : HasDerivAt (LL k) (PP k t) t := by
  have := ((hasDerivAt_Rf (cc k) t).log (Rf_pos_of_abs_le_one (cc_abs hk) t).ne').neg
  exact this.congr_deriv (by simp only [PP]; ring)
theorem hasDerivAt_XX (t : ℝ) : HasDerivAt (XX k) (AA k t) t := by
  have hR := (Rf_pos_of_abs_le_one (cc_abs hk) t).ne'
  have := ((d2t t).sinh.const_mul (ss k)).div (hasDerivAt_Rf (cc k) t) hR
  refine this.congr_deriv ?_
  have e := Real.cosh_sq (2 * t)
  simp only [AA, SinhCoshCombination]
  rw [div_left_inj' (pow_ne_zero 2 hR)]
  simp only [CoshSubSinh]
  linear_combination (2 * ss k) * e
theorem hasDerivAt_AA (t : ℝ) : HasDerivAt (AA k) (2 * AA k t * PP k t) t := by
  have hR := (Rf_pos_of_abs_le_one (cc_abs hk) t).ne'
  have := (((hasDerivAt_Rf (cc k) t).pow 2).const_mul (1 : ℝ)).inv (pow_ne_zero 2 hR |> fun h => by simpa using h)
  have := (this.const_mul (2 * ss k))
  refine (this.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · simp [AA, div_eq_mul_inv]
  · simp only [AA, PP, Pi.pow_apply, one_mul]; field_simp; ring
theorem hasDerivAt_PP (t : ℝ) : HasDerivAt (PP k) (PP k t ^ 2 - 4) t := by
  have hR := (Rf_pos_of_abs_le_one (cc_abs hk) t).ne'
  have := (hasDerivAt_Rd (cc k) t).neg.div (hasDerivAt_Rf (cc k) t) hR
  refine this.congr_deriv ?_
  simp only [PP, Pi.neg_apply]; field_simp; ring
end
theorem exists_bound_orthogonal_Icc {F : MaximalCompactGL ℝ 2 → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) (t₀ : ℝ) :
    ∃ C, ∀ k, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ‖F k t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1))).exists_bound_of_continuousOn
    hF.continuousOn
  exact ⟨C, fun k t ht => hC (k, t) ⟨mem_univ _, ht⟩⟩
theorem hasDerivAt_integral_orthogonal {F F' : ℝ → MaximalCompactGL ℝ 2 → ℂ} (hF : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => F p.2 p.1)
    (hF' : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => F' p.2 p.1) (hd : ∀ k t, HasDerivAt (fun t => F t k) (F' t k) t) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ k, F t k ∂hm (MaximalCompactGL ℝ 2)) (∫ k, F' t₀ k ∂hm (MaximalCompactGL ℝ 2)) t₀ := by
  have := maximalCompact_prob
  obtain ⟨C, hC⟩ := exists_bound_orthogonal_Icc (F := fun k t => F' t k) hF' t₀
  have cF : ∀ t, Continuous (F t) := fun t => hF.comp (continuous_id.prodMk continuous_const)
  have cF' : ∀ t, Continuous (F' t) := fun t => hF'.comp (continuous_id.prodMk continuous_const)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t₀ - 1) (t₀ + 1)) (bound := fun _ => C)
    (Ioo_mem_nhds (by linarith) (by linarith)) (.of_forall fun t => (cF t).aestronglyMeasurable)
    ((cF t₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (cF' t₀).aestronglyMeasurable
    (.of_forall fun k t ht => hC k t (Ioo_subset_Icc_self ht)) (integrable_const C)
    (.of_forall fun k t ht => hd k t)).2
section
theorem cC : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => cc p.1.1 := cc_cont.comp (continuous_subtype_val.comp continuous_fst)
theorem cS : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => ss p.1.1 := continuous_orthogonal_sin.comp (continuous_subtype_val.comp continuous_fst)
theorem cR : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => CoshSubSinh (cc p.1.1) p.2 := by
  unfold CoshSubSinh
  exact (Real.continuous_cosh.comp (by fun_prop)).sub (cC.mul (Real.continuous_sinh.comp (by fun_prop)))
theorem cRd : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => SinhCoshCombination (cc p.1.1) p.2 := by
  unfold SinhCoshCombination
  exact ((Real.continuous_sinh.comp (by fun_prop)).const_mul _).sub ((cC.const_mul _).mul (Real.continuous_cosh.comp (by fun_prop)))
theorem Rne (p : MaximalCompactGL ℝ 2 × ℝ) : CoshSubSinh (cc p.1.1) p.2 ≠ 0 := (Rf_pos_of_abs_le_one (cc_abs p.1.2) p.2).ne'
theorem cX : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => XX p.1.1 p.2 := by
  unfold XX
  exact (cS.mul (Real.continuous_sinh.comp (by fun_prop))).div cR Rne
theorem cL : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => LL p.1.1 p.2 := by
  unfold LL; exact (cR.log Rne).neg
theorem continuous_orthogonal_param : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => PP p.1.1 p.2 := by
  unfold PP; exact cRd.neg.div cR Rne
theorem cA : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => AA p.1.1 p.2 := by
  unfold AA; exact (cS.const_mul _).div (cR.pow 2) fun p => pow_ne_zero 2 (Rne p)
end
theorem logHeight_zero₂ (k : GL (Fin 2) ℝ) : LL k 0 = 0 := by simp [LL, CoshSubSinh]
theorem unipotentCoordinate_zero (k : GL (Fin 2) ℝ) : XX k 0 = 0 := by simp [XX]
theorem logHeightDeriv_zero (k : GL (Fin 2) ℝ) : PP k 0 = 2 * cc k := by simp [PP, CoshSubSinh, SinhCoshCombination]
theorem unipotentCoordinateDeriv_zero (k : GL (Fin 2) ℝ) : AA k 0 = 2 * ss k := by simp [AA, CoshSubSinh]
def UnipotentPhase (β : ℝ) (k : GL (Fin 2) ℝ) (t : ℝ) : ℂ := Complex.exp (((β * XX k t : ℝ) : ℂ) * Complex.I)
theorem hasDerivAt_Eb (β : ℝ) {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) (t : ℝ) :
    HasDerivAt (UnipotentPhase β k) (UnipotentPhase β k t * (((β * AA k t : ℝ) : ℂ) * Complex.I)) t :=
  ((((hasDerivAt_XX hk t).const_mul β).ofReal_comp).mul_const Complex.I).cexp
theorem cE (β : ℝ) : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => UnipotentPhase β p.1.1 p.2 := by
  unfold UnipotentPhase
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (cX.const_mul β)).mul continuous_const)
theorem second_deriv_average_unipotentPhase (β τ₀ : ℝ) {f f1 f2 : ℝ → ℂ} (cf : Continuous f) (c1 : Continuous f1) (c2 : Continuous f2)
    (h1 : ∀ τ, HasDerivAt f (f1 τ) τ) (h2 : ∀ τ, HasDerivAt f1 (f2 τ) τ) :
    ∃ Φ1 : ℝ → ℂ, (∀ t, HasDerivAt (fun t => ∫ k : MaximalCompactGL ℝ 2, UnipotentPhase β k.1 t * f (τ₀ + LL k.1 t) ∂hm _) (Φ1 t) t) ∧
      HasDerivAt Φ1 (2 * f2 τ₀ - 2 * f1 τ₀ - 2 * (β : ℂ) ^ 2 * f τ₀) 0 := by
  have := maximalCompact_prob
  set I := Complex.I
  have hI : I * I = -1 := Complex.I_mul_I
  have cT : ∀ {g : ℝ → ℂ}, Continuous g → Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => g (τ₀ + LL p.1.1 p.2) := fun hg =>
    hg.comp (continuous_const.add cL)
  have cof : ∀ {g : MaximalCompactGL ℝ 2 × ℝ → ℝ}, Continuous g → Continuous fun p => (g p : ℂ) := fun hg => Complex.continuous_ofReal.comp hg
  set H : ℝ → MaximalCompactGL ℝ 2 → ℂ := fun t k => ((β * AA k.1 t : ℝ) : ℂ) * I * f (τ₀ + LL k.1 t) + (PP k.1 t : ℂ) * f1 (τ₀ + LL k.1 t) with hH
  set H' : ℝ → MaximalCompactGL ℝ 2 → ℂ := fun t k => ((β * (2 * AA k.1 t * PP k.1 t) : ℝ) : ℂ) * I * f (τ₀ + LL k.1 t) +
      ((β * AA k.1 t : ℝ) : ℂ) * I * (f1 (τ₀ + LL k.1 t) * (PP k.1 t : ℂ)) +
      ((PP k.1 t ^ 2 - 4 : ℝ) : ℂ) * f1 (τ₀ + LL k.1 t) + (PP k.1 t : ℂ) * (f2 (τ₀ + LL k.1 t) * (PP k.1 t : ℂ)) with hH'
  have dT : ∀ {g g' : ℝ → ℂ}, (∀ τ, HasDerivAt g (g' τ) τ) → ∀ (k : MaximalCompactGL ℝ 2) t,
      HasDerivAt (fun t => g (τ₀ + LL k.1 t)) (g' (τ₀ + LL k.1 t) * (PP k.1 t : ℂ)) t := fun {g g'} hg k t => by
    have a : HasDerivAt (fun t => τ₀ + LL k.1 t) (PP k.1 t) t := (hasDerivAt_LL k.2 t).const_add τ₀
    exact (hg _).scomp t a |>.congr_deriv (by rw [Complex.real_smul]; ring)
  have dH : ∀ k t, HasDerivAt (fun t => H t k) (H' t k) t := fun k t => by
    have a1 : HasDerivAt (fun t => ((β * AA k.1 t : ℝ) : ℂ) * I) (((β * (2 * AA k.1 t * PP k.1 t) : ℝ) : ℂ) * I) t :=
      (((hasDerivAt_AA k.2 t).const_mul β).ofReal_comp).mul_const I
    have a2 : HasDerivAt (fun t => (PP k.1 t : ℂ)) ((PP k.1 t ^ 2 - 4 : ℝ) : ℂ) t := (hasDerivAt_PP k.2 t).ofReal_comp
    exact ((a1.mul (dT h1 k t)).add (a2.mul (dT (fun τ => h2 τ) k t))).congr_deriv (by simp only [hH']; ring)
  set G : ℝ → MaximalCompactGL ℝ 2 → ℂ := fun t k => UnipotentPhase β k.1 t * f (τ₀ + LL k.1 t) with hG
  set G1 : ℝ → MaximalCompactGL ℝ 2 → ℂ := fun t k => UnipotentPhase β k.1 t * H t k with hG1
  set G2 : ℝ → MaximalCompactGL ℝ 2 → ℂ := fun t k => UnipotentPhase β k.1 t * (((β * AA k.1 t : ℝ) : ℂ) * I) * H t k + UnipotentPhase β k.1 t * H' t k with hG2
  have dG : ∀ k t, HasDerivAt (fun t => G t k) (G1 t k) t := fun k t => by
    refine ((hasDerivAt_Eb β k.2 t).mul (dT h1 k t)).congr_deriv ?_
    simp only [hG1, hH]; ring
  have dG1 : ∀ k t, HasDerivAt (fun t => G1 t k) (G2 t k) t := fun k t => (hasDerivAt_Eb β k.2 t).mul (dH k t)
  have cHH : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => H p.2 p.1 :=
    (((cof (cA.const_mul β)).mul continuous_const).mul (cT cf)).add ((cof continuous_orthogonal_param).mul (cT c1))
  have cHH' : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => H' p.2 p.1 :=
    ((((cof (((cA.const_mul 2).mul continuous_orthogonal_param).const_mul β)).mul continuous_const).mul (cT cf)).add
      (((cof (cA.const_mul β)).mul continuous_const).mul ((cT c1).mul (cof continuous_orthogonal_param)))).add
      ((cof ((continuous_orthogonal_param.pow 2).sub continuous_const)).mul (cT c1)) |>.add ((cof continuous_orthogonal_param).mul ((cT c2).mul (cof continuous_orthogonal_param)))
  have cG : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => G p.2 p.1 := (cE β).mul (cT cf)
  have cG1 : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => G1 p.2 p.1 := (cE β).mul cHH
  have cG2 : Continuous fun p : MaximalCompactGL ℝ 2 × ℝ => G2 p.2 p.1 :=
    (((cE β).mul ((cof (cA.const_mul β)).mul continuous_const)).mul cHH).add ((cE β).mul cHH')
  refine ⟨fun t => ∫ k, G1 t k ∂hm _, fun t => hasDerivAt_integral_orthogonal cG cG1 dG t, ?_⟩
  refine (hasDerivAt_integral_orthogonal cG1 cG2 dG1 0).congr_deriv ?_
  have v : ∀ k : MaximalCompactGL ℝ 2, G2 0 k = ((ss k.1 ^ 2 : ℝ) : ℂ) * (-4 * (β : ℂ) ^ 2 * f τ₀) +
      ((cc k.1 * ss k.1 : ℝ) : ℂ) * (8 * β * I * (f τ₀ + f1 τ₀)) + ((cc k.1 ^ 2 : ℝ) : ℂ) * (4 * f1 τ₀ + 4 * f2 τ₀) - 4 * f1 τ₀ := fun k => by
    simp only [hG2, hH, hH', UnipotentPhase, logHeight_zero₂, unipotentCoordinate_zero, logHeightDeriv_zero, unipotentCoordinateDeriv_zero]
    simp only [mul_zero, add_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    push_cast
    linear_combination (4 * (β : ℂ) ^ 2 * (ss k.1 : ℂ) ^ 2 * f τ₀ * (-1) * (-1) * 0 + (4 * (β : ℂ) ^ 2 * (ss k.1 : ℂ) ^ 2 * f τ₀
      + 0)) * hI
  simp_rw [v]
  obtain ⟨m1, m2, m3⟩ := orthogonal_second_moments
  have i1 : Integrable (fun k : MaximalCompactGL ℝ 2 => ((ss k.1 ^ 2 : ℝ) : ℂ)) (hm _) := (integrable_restrict_orthogonal_real (F := fun k => ss k ^ 2) (continuous_orthogonal_sin.pow 2)).ofReal
  have i2 : Integrable (fun k : MaximalCompactGL ℝ 2 => ((cc k.1 * ss k.1 : ℝ) : ℂ)) (hm _) := (integrable_restrict_orthogonal_real (F := fun k => cc k * ss k) (cc_cont.mul continuous_orthogonal_sin)).ofReal
  have i3 : Integrable (fun k : MaximalCompactGL ℝ 2 => ((cc k.1 ^ 2 : ℝ) : ℂ)) (hm _) := (integrable_restrict_orthogonal_real (F := fun k => cc k ^ 2) (cc_cont.pow 2)).ofReal
  have j1 := i1.mul_const (-4 * (β : ℂ) ^ 2 * f τ₀)
  have j2 := i2.mul_const (8 * β * I * (f τ₀ + f1 τ₀))
  have j3 := i3.mul_const (4 * f1 τ₀ + 4 * f2 τ₀)
  have j12 : Integrable (fun k : MaximalCompactGL ℝ 2 => ((ss k.1 ^ 2 : ℝ) : ℂ) * (-4 * (β : ℂ) ^ 2 * f τ₀) +
      ((cc k.1 * ss k.1 : ℝ) : ℂ) * (8 * β * I * (f τ₀ + f1 τ₀))) (hm _) := j1.add j2
  have hintegrableSumCompact : Integrable (fun k : MaximalCompactGL ℝ 2 => ((ss k.1 ^ 2 : ℝ) : ℂ) * (-4 * (β : ℂ) ^ 2 * f τ₀) +
      ((cc k.1 * ss k.1 : ℝ) : ℂ) * (8 * β * I * (f τ₀ + f1 τ₀)) + ((cc k.1 ^ 2 : ℝ) : ℂ) * (4 * f1 τ₀ + 4 * f2 τ₀)) (hm _) := j12.add j3
  have o : ∀ F : MaximalCompactGL ℝ 2 → ℝ, ∫ a, ((F a : ℝ) : ℂ) ∂hm (MaximalCompactGL ℝ 2) = ((∫ a, F a ∂hm (MaximalCompactGL ℝ 2) : ℝ) : ℂ) := fun F => integral_ofReal
  rw [integral_sub hintegrableSumCompact (integrable_const _), integral_add j12 j3, integral_add j1 j2, integral_mul_const, integral_mul_const,
    integral_mul_const, o, o, o, m1, m2, m3]
  simp
  ring
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K]
theorem curve_smooth (v : RP K) : ContDiff ℝ ∞ fun τ : ℝ => (rI (jJ (K := K) (n := 2) v (aT τ)) : ArchimedeanMatrixAlgebra₂ K 2) := by
  set E1 : ArchimedeanMatrixAlgebra₂ K 2 := (Pi.single v (Matrix.single 0 0 1), 0)
  set E2 : ArchimedeanMatrixAlgebra₂ K 2 := (Pi.single v (Matrix.single 1 1 1), 0)
  set E3 : ArchimedeanMatrixAlgebra₂ K 2 := (Function.update (fun _ => 1) v 0, 1)
  have e : (fun τ : ℝ => (rI (jJ (K := K) (n := 2) v (aT τ)) : ArchimedeanMatrixAlgebra₂ K 2)) =
      fun τ => Real.exp (τ / 2) • E1 + Real.exp (-(τ / 2)) • E2 + E3 := by
    funext τ
    refine Prod.ext (funext fun v' => ?_) (funext fun v' => ?_)
    · by_cases h : v' = v
      · subst h
        ext i j; fin_cases i <;> fin_cases j <;> simp [rI, jJ, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, E1, E2, E3, aT, dd, Matrix.single]
      · simp [rI, jJ, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, E1, E2, E3, h]
    · simp [rI, jJ, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, E1, E2, E3]
  rw [e]
  refine ContDiff.add (ContDiff.add ?_ ?_) contDiff_const
  · exact (Real.contDiff_exp.comp (contDiff_id.div_const 2)).smul contDiff_const
  · exact (Real.contDiff_exp.comp (contDiff_id.div_const 2).neg).smul contDiff_const
def fT (w : ArchimedeanGL₃ K 2 → ℂ) (x₀ : ArchimedeanGL₃ K 2) (v : RP K) (τ : ℝ) : ℂ := w (x₀ * jJ v (aT τ))
theorem contDiff_fT_and_bounded {w : ArchimedeanGL₃ K 2 → ℂ} {φ : G K 2 → ℂ} (s : IsSmoothBoundedCuspidal φ) (hw : ∀ x, w x = PartialWhittakerCoefficient (χb K false) 1 φ (x, 1)) (x₀ : ArchimedeanGL₃ K 2) (v : RP K) :
    ContDiff ℝ ∞ (fT w x₀ v) ∧ ∃ B, ∀ τ, ‖fT w x₀ v τ‖ ≤ B := by
  obtain ⟨hs, hb⟩ := sm_WK_and_sem_WK (additiveCharacter_property false) s.cont s.sm s.bd 1
  obtain ⟨B, hB⟩ := s.bd 0
  refine ⟨?_, B, fun τ => by simp only [fT]; rw [hw]; exact RightDerivativesBounded.norm (hb 0 B hB) _⟩
  have e : fT w x₀ v = lc (PartialWhittakerCoefficient (χb K false) 1 φ) (x₀, 1) ∘ fun τ => (rI (jJ (K := K) (n := 2) v (aT τ)) : ArchimedeanMatrixAlgebra₂ K 2) := by
    funext τ
    simp only [fT, Function.comp, localChart_matrixRealisation]
    rw [hw]; congr 1; ext <;> simp
  rw [e, ← contDiffOn_univ]
  exact (hs (x₀, 1)).comp (curve_smooth v).contDiffOn fun τ _ => ⟨_, rfl⟩
theorem upperUnipotent_unitriangular (s : ℝ) : UniT (upperUnipotentReal s) := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp_all [upperUnipotentReal]
theorem realPlace_upperUnipotent_mem_unipotent (v : RP K) (s : ℝ) : IsArchimedeanUnitriangular (jJ (K := K) (n := 2) v (upperUnipotentReal s)) := by
  refine ⟨fun v' => ?_, fun v' => ?_⟩
  · by_cases h : v' = v
    · subst h; simpa [jJ] using upperUnipotent_unitriangular s
    · simp only [jJ, MonoidHom.coe_comp, Function.comp, MonoidHom.inl_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne h]
      intro i j _; simp
  · intro i j _; simp [jJ]
theorem supA_upperUnipotent (s : ℝ) : supA (upperUnipotentReal s).val = s := by
  have h01 : (0 : Fin 2) ⋖ 1 := by
    refine ⟨by decide, fun c h1 h2 => ?_⟩
    fin_cases c <;> simp_all
  have n00 : ¬ (0 : Fin 2) ⋖ 0 := fun h => lt_irrefl _ h.1
  have n11 : ¬ (1 : Fin 2) ⋖ 1 := fun h => lt_irrefl _ h.1
  have n10 : ¬ (1 : Fin 2) ⋖ 0 := fun h => absurd h.1 (by decide)
  simp [supA, Fin.sum_univ_two, h01, n00, n11, n10, upperUnipotentReal]
theorem superdiagonalSum_one₂ : supA (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  have n01 : ∀ i j : Fin 2, i ⋖ j → (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := fun i j h => Matrix.one_apply_ne h.1.ne
  simp only [supA]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact n01 i j h
  · rfl
theorem superdiagonal_sum_one_complex : supA (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  have n01 : ∀ i j : Fin 2, i ⋖ j → (1 : Matrix (Fin 2) (Fin 2) ℂ) i j = 0 := fun i j h => Matrix.one_apply_ne h.1.ne
  simp only [supA]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact n01 i j h
  · rfl
theorem cb_false_jJ (v : RP K) (s : ℝ) : cb false (jJ (K := K) (n := 2) v (upperUnipotentReal s)) = Complex.exp (((-(2 * Real.pi * s) : ℝ) : ℂ) * Complex.I) := by
  have e : ∑ w, supA ((jJ (K := K) (n := 2) v (upperUnipotentReal s)).1 w).val = s := by
    rw [Finset.sum_eq_single v (fun w _ h => by simp [jJ, h, superdiagonalSum_one₂]) (by simp)]
    simp [jJ, supA_upperUnipotent]
  have e2 : ∑ w : CP K, 2 * (supA ((jJ (K := K) (n := 2) v (upperUnipotentReal s)).2 w).val).re = 0 :=
    Finset.sum_eq_zero fun w _ => by simp [jJ, superdiagonal_sum_one_complex]
  simp only [cb, Bool.false_eq_true, if_false, genericUnipotentCharacter]
  rw [e, e2, add_zero, Circle.coe_exp, ← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_ofReal, map_ofNat]
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
open AutomorphicRepresentationsGL.BadulescuRenardClassification (cB)
variable {K : Type} [Field K] [NumberField K]
theorem mul_jJ_comm_of_eq_one (v : RP K) {x₀ : ArchimedeanGL₃ K 2} (hx : x₀.1 v = 1) (a : GL (Fin 2) ℝ) : x₀ * jJ v a = jJ v a * x₀ :=
  ((RankinSelbergTheory.WhittakerModels.plR (K := K) (n := 2) v).cm a x₀ hx).symm
theorem bI_tri (g : GL (Fin 2) ℝ) : (bI g).val.BlockTriangular id := by
  intro i j h; rw [bI_val]; fin_cases i <;> fin_cases j <;> simp_all
theorem cpow_exp (x : ℝ) (z : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ z = Complex.exp (x * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos x).ne'), ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
section
variable {π : Cusp K (Fin 2)} {e : ℕ} {ωr : GL (Fin 2) ℝ → ℂ} {ωc : GL (Fin 2) ℂ → ℂ} {w : ArchimedeanGL₃ K 2 → ℂ}
theorem mv_line (W : IsSignTwistedWhittaker π e ωr ωc w) (v : RP K) {x₀ : ArchimedeanGL₃ K 2} (hx : x₀.1 v = 1) (τ₀ t : ℝ) :
    ∫ k : MaximalCompactGL ℝ 2, UnipotentPhase (-(2 * Real.pi * Real.exp τ₀)) k.1 t * fT w x₀ v (τ₀ + LL k.1 t) ∂hm _ = ωr (aT (2 * t)) * fT w x₀ v τ₀ := by
  rw [fT, ← W.mvR v (aT (2 * t)) (x₀ * jJ v (aT τ₀))]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only
  set g := k.1 * aT (2 * t)
  have hκ := borelPart_inv_mul_mem_orthogonal g
  set κ := (bI g)⁻¹ * g
  have gb : g = bI g * κ := by simp [κ]
  have xg : xiM e g = xiM e κ := by
    conv_lhs => rw [gb, map_mul, xi_bI e k.2 t, one_mul]
  have e1 : x₀ * jJ v (aT τ₀) * jJ v g = jJ v (upperUnipotentReal (Real.exp τ₀ * XX k.1 t)) * (x₀ * jJ v (aT (τ₀ + LL k.1 t))) * jJ v κ := by
    have gi : aT τ₀ * (upperUnipotentReal (XX k.1 t) * aT (LL k.1 t) * κ) = upperUnipotentReal (Real.exp τ₀ * XX k.1 t) * aT (τ₀ + LL k.1 t) * κ := by
      have h1 : aT τ₀ * (upperUnipotentReal (XX k.1 t) * aT (LL k.1 t) * κ) = (aT τ₀ * upperUnipotentReal (XX k.1 t)) * (aT (LL k.1 t) * κ) := by
        simp only [mul_assoc]
      rw [h1, torus_mul_upperUnipotent, aT_add]; simp only [mul_assoc]
    conv_lhs => rw [gb, bI_k k.2 t]
    rw [mul_assoc x₀, ← map_mul, gi, map_mul, map_mul, ← mul_assoc, ← mul_assoc, mul_jJ_comm_of_eq_one v hx]; simp only [mul_assoc]
  rw [e1, W.fixR v κ hκ, W.eqv _ (realPlace_upperUnipotent_mem_unipotent v _), cb_false_jJ, xg, ← mul_assoc, xi_sq, one_mul, fT]
  congr 1
  rw [UnipotentPhase]; congr 1
  push_cast; ring
theorem sphericalFunction_torus_eq_integral (u₁ u₂ : ℂ) (t : ℝ) : ωs u₁ u₂ (aT (2 * t)) =
    ∫ k : MaximalCompactGL ℝ 2, UnipotentPhase 0 k.1 t * Complex.exp (((u₁ - u₂) / 2 + 1 / 2) * ((0 + LL k.1 t : ℝ) : ℂ)) ∂hm _ := by
  obtain ⟨vc, hv, v1⟩ := sphericalVector_continuous_equivariant_eq_one u₁ u₂
  rw [ωs, OrthogonalAverage]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only
  set g := k.1 * aT (2 * t)
  have hκ := borelPart_inv_mul_mem_orthogonal g
  set κ := (bI g)⁻¹ * g
  have gb : g = bI g * κ := by simp [κ]
  rw [gb, hv _ _ (bI_tri _), v1 _ hκ, mul_one, borelCharacter_unramified_real _ _ (bI_tri _), bI_k k.2 t]
  have a0 : (upperUnipotentReal (XX k.1 t) * aT (LL k.1 t)).val 0 0 = Real.exp (LL k.1 t / 2) := by
    simp [aT, dd, upperUnipotentReal, Matrix.mul_apply, Fin.sum_univ_two]
  have a1 : (upperUnipotentReal (XX k.1 t) * aT (LL k.1 t)).val 1 1 = Real.exp (-(LL k.1 t / 2)) := by
    simp [aT, dd, upperUnipotentReal, Matrix.mul_apply, Fin.sum_univ_two]
  rw [a0, a1, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), cpow_exp, cpow_exp,
    ← Complex.exp_add, UnipotentPhase]
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  congr 1
  push_cast; ring
theorem exists_signTwistedWhittaker_realTorus_eq_const_mul {u₁ u₂ : ℂ} (W : IsSignTwistedWhittaker π e (ωs u₁ u₂) ωc w) (v : RP K) {x₀ : ArchimedeanGL₃ K 2} (hx : x₀.1 v = 1) :
    ∃ c, ∀ y, 0 < y → w (x₀ * jJ v (aT (Real.log y))) = c * gR ((u₁ - u₂) / 2) y := by
  obtain ⟨φ, s, hw⟩ := W.wk
  obtain ⟨sm, B, hB⟩ := contDiff_fT_and_bounded s hw x₀ v
  set f := fT w x₀ v
  set f1 := deriv f
  set f2 := deriv f1
  have sm1 : ContDiff ℝ ∞ f1 := (contDiff_infty_iff_deriv.1 sm).2
  have sm2 : ContDiff ℝ ∞ f2 := (contDiff_infty_iff_deriv.1 sm1).2
  have h1 : ∀ τ, HasDerivAt f (f1 τ) τ := fun τ => ((contDiff_infty_iff_deriv.1 sm).1 τ).hasDerivAt
  have h2 : ∀ τ, HasDerivAt f1 (f2 τ) τ := fun τ => ((contDiff_infty_iff_deriv.1 sm1).1 τ).hasDerivAt
  set a : ℂ := (u₁ - u₂) / 2 + 1 / 2
  set fa : ℝ → ℂ := fun τ => Complex.exp (a * (τ : ℂ))
  have ha1 : ∀ τ, HasDerivAt fa (a * fa τ) τ := fun τ => by
    have i : HasDerivAt (fun y : ℝ => a * (y : ℂ)) a τ := by
      simpa using ((hasDerivAt_id τ).ofReal_comp).const_mul a
    exact i.cexp.congr_deriv (by ring)
  have ha2 : ∀ τ, HasDerivAt (fun τ => a * fa τ) (a * (a * fa τ)) τ := fun τ => (ha1 τ).const_mul a
  have cfa : Continuous fa := by fun_prop
  have ode : ∀ τ, 2 * f2 τ - 2 * f1 τ - 2 * ((2 * Real.pi * Real.exp τ : ℝ) : ℂ) ^ 2 * f τ =
      (2 * ((u₁ - u₂) / 2) ^ 2 - 1 / 2) * f τ := fun τ => by
    obtain ⟨Φ1, d1, d2⟩ := second_deriv_average_unipotentPhase (-(2 * Real.pi * Real.exp τ)) τ sm.continuous sm1.continuous sm2.continuous h1 h2
    obtain ⟨Ψ1, e1, e2⟩ := second_deriv_average_unipotentPhase 0 0 cfa (cfa.const_mul a) ((cfa.const_mul a).const_mul a) ha1 ha2
    have eq : (fun t => ∫ k : MaximalCompactGL ℝ 2, UnipotentPhase (-(2 * Real.pi * Real.exp τ)) k.1 t * f (τ + LL k.1 t) ∂hm _) =
        fun t => (∫ k : MaximalCompactGL ℝ 2, UnipotentPhase 0 k.1 t * fa (0 + LL k.1 t) ∂hm _) * f τ := funext fun t => by
      rw [mv_line W v hx τ t, sphericalFunction_torus_eq_integral]
    have id : Φ1 = fun t => Ψ1 t * f τ := funext fun t => by
      have := d1 t
      rw [eq] at this
      exact this.unique ((e1 t).mul_const (f τ))
    have := d2
    rw [id] at this
    have u := this.unique (e2.mul_const (f τ))
    simp only [fa, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at u
    push_cast at u ⊢
    have ea : 2 * (a * a) - 2 * a - 2 * 0 ^ 2 = 2 * ((u₁ - u₂) / 2) ^ 2 - 1 / 2 := by simp only [a]; ring
    rw [ea] at u
    linear_combination u
  obtain ⟨c, hc⟩ := slot_fin h1 h2 ode hB
  exact ⟨c, fun y hy => hc y hy⟩
theorem signTwistedWhittaker_mul_real_scalar {u₁ u₂ : ℂ} (W : IsSignTwistedWhittaker π e (ωs u₁ u₂) ωc w) (v : RP K) {s : ℝ} (hs : 0 < s) (x : ArchimedeanGL₃ K 2) :
    w (x * jJ v (dd s s hs.ne' hs.ne')) = (s : ℂ) ^ (u₁ + u₂) * w x := by
  have := maximalCompact_prob
  set z := dd s s hs.ne' hs.ne'
  obtain ⟨vc, hv, v1⟩ := sphericalVector_continuous_equivariant_eq_one u₁ u₂
  have zc : ∀ k : GL (Fin 2) ℝ, k * z = z * k := fun k => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [z, dd, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have ztri : z.val.BlockTriangular id := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [z, dd]
  have xz : xiM e z = 1 := by
    rw [signDetCharacter_apply, Matrix.det_fin_two]; simp [z, dd, chR, sign_pos, hs, mul_self_pos.2 hs.ne']
  have cz : cB (ch2 u₁ u₂) z = (s : ℂ) ^ (u₁ + u₂) := by
    rw [borelCharacter_unramified_real _ _ ztri]
    have a0 : z.val 0 0 = s := by simp [z, dd]
    have a1 : z.val 1 1 = s := by simp [z, dd]
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [a0, a1, Real.norm_eq_abs, abs_of_pos hs, ← Complex.cpow_add _ _ this]
    congr 1; ring
  have om : ωs u₁ u₂ z = (s : ℂ) ^ (u₁ + u₂) := by
    rw [ωs, OrthogonalAverage]
    have : ∀ k : MaximalCompactGL ℝ 2, vs u₁ u₂ (k.1 * z) = (s : ℂ) ^ (u₁ + u₂) := fun k => by
      rw [zc, hv _ _ ztri, v1 _ k.2, mul_one, cz]
    simp_rw [this]; simp
  have m := W.mvR v z x
  have i : ∀ k : MaximalCompactGL ℝ 2, xiM e (k.1 * z) * w (x * jJ v (k.1 * z)) = w (x * jJ v z) := fun k => by
    rw [zc, map_mul (jJ v), ← mul_assoc, W.fixR v k.1 k.2, map_mul (xiM e), xz, one_mul, ← mul_assoc, xi_sq, one_mul]
  simp_rw [i] at m
  rw [om] at m
  simpa using m
end
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
theorem prod_slot {I : Type} [Fintype I] [DecidableEq I] {Φ : (I → ℝ) → ℂ} {B : I → ℝ → ℂ} (hB : ∀ i, ∃ y, B i y ≠ 0)
    (h : ∀ i r, ∃ c, ∀ y, Φ (Function.update r i y) = c * B i y) : ∃ c, ∀ r, Φ r = c * ∏ i, B i (r i) := by
  choose y₀ hy₀ using hB
  refine ⟨Φ y₀ / ∏ i, B i (y₀ i), fun r => ?_⟩
  have key : ∀ S : Finset I, Φ (fun i => if i ∈ S then r i else y₀ i) * ∏ i ∈ S, B i (y₀ i) = Φ y₀ * ∏ i ∈ S, B i (r i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      obtain ⟨c, hc⟩ := h a fun i => if i ∈ S then r i else y₀ i
      have e1 : (fun i => if i ∈ insert a S then r i else y₀ i) = Function.update (fun i => if i ∈ S then r i else y₀ i) a (r a) := by
        funext i
        by_cases e : i = a
        · subst e; simp
        · simp [Function.update_of_ne e, e]
      have e2 : (fun i => if i ∈ S then r i else y₀ i) = Function.update (fun i => if i ∈ S then r i else y₀ i) a (y₀ a) := by
        funext i
        by_cases e : i = a
        · subst e; simp [ha]
        · simp [Function.update_of_ne e]
      have e3 := hc (y₀ a)
      rw [← e2] at e3
      rw [e1, hc (r a)]
      linear_combination (B a (r a)) * ih - (B a (r a) * ∏ i ∈ S, B i (y₀ i)) * e3
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  have hp : ∏ i, B i (y₀ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hy₀ i
  field_simp
  exact this
variable {K : Type} [Field K] [NumberField K]
theorem mulR {w : ArchimedeanGL₃ K 2 → ℂ} {P : GL (Fin 2) ℝ → Prop} {c : GL (Fin 2) ℝ → ℂ}
    (h : ∀ (v : RP K) a x, P a → w (x * jJ v a) = c a * w x) (S : Finset (RP K)) (z : RP K → GL (Fin 2) ℝ) (hz : ∀ v, P (z v)) (x : ArchimedeanGL₃ K 2) :
    w (x * (fun v => if v ∈ S then z v else 1, 1)) = (∏ v ∈ S, c (z v)) * w x := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have : ((fun v => if v ∈ (∅ : Finset (RP K)) then z v else 1, 1) : ArchimedeanGL₃ K 2) = 1 := Prod.ext (funext fun v => by simp) rfl
    rw [this, mul_one]; simp
  | insert a S ha ih =>
    have e : ((fun v => if v ∈ insert a S then z v else 1, 1) : ArchimedeanGL₃ K 2) = (fun v => if v ∈ S then z v else 1, 1) * jJ a (z a) := by
      refine Prod.ext (funext fun v => ?_) (by simp [jJ])
      by_cases e : v = a
      · subst e; simp [jJ, ha]
      · simp [jJ, e]
    rw [e, ← mul_assoc, h a _ _ (hz a), ih, Finset.prod_insert ha]; ring
theorem mulC {w : ArchimedeanGL₃ K 2 → ℂ} {P : GL (Fin 2) ℂ → Prop} {c : GL (Fin 2) ℂ → ℂ}
    (h : ∀ (v : CP K) a x, P a → w (x * RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂ v a) = c a * w x) (S : Finset (CP K)) (z : CP K → GL (Fin 2) ℂ) (hz : ∀ v, P (z v)) (x : ArchimedeanGL₃ K 2) :
    w (x * (1, fun v => if v ∈ S then z v else 1)) = (∏ v ∈ S, c (z v)) * w x := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have : ((1, fun v => if v ∈ (∅ : Finset (CP K)) then z v else 1) : ArchimedeanGL₃ K 2) = 1 := Prod.ext rfl (funext fun v => by simp)
    rw [this, mul_one]; simp
  | insert a S ha ih =>
    have e : ((1, fun v => if v ∈ insert a S then z v else 1) : ArchimedeanGL₃ K 2) = (1, fun v => if v ∈ S then z v else 1) * RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂ a (z a) := by
      refine Prod.ext (by simp [RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂]) (funext fun v => ?_)
      by_cases e : v = a
      · subst e; simp [RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂, ha]
      · simp [RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂, e]
    rw [e, ← mul_assoc, h a _ _ (hz a), ih, Finset.prod_insert ha]; ring
theorem sc_c {φ : G K 2 → ℂ} (s : IsSmoothBoundedCuspidal φ) (c : ℂ) : IsSmoothBoundedCuspidal fun g => c * φ g := by
  obtain ⟨U, hU, hf⟩ := s.lev
  refine ⟨by simpa [SymplecticTransfer.rt] using isBoundedCuspidal_rightTranslate s.toCu c 1, smooth_adelic_const_mul s.sm c, ⟨U, hU, fun u hu g => ?_⟩, fun k => ?_⟩
  · simp only; rw [hf u hu g]
  · obtain ⟨B, hB⟩ := s.bd k
    refine ⟨‖c‖ * B, fun i hi g => ?_⟩
    have e : lc (fun g => c * φ g) g = c • lc φ g := rfl
    have a : ContDiffAt ℝ i (lc φ g) 1 := ((s.sm g).contDiffAt (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation)).of_le (by exact_mod_cast le_top)
    rw [e, iteratedFDeriv_const_smul_apply a, norm_smul]
    exact mul_le_mul_of_nonneg_left (hB i hi g) (norm_nonneg _)
theorem fac_c {π : Cusp K (Fin 2)} {w : ArchimedeanGL₃ K 2 → ℂ} (h : Fac false π w) (c : ℂ) : Fac false π fun x => c * w x := fun W a => by
  obtain ⟨φ, m, s, e⟩ := h W a
  refine ⟨fun g => c * φ g, π.1.smul_mem c m, sc_c s c, funext fun g => ?_⟩
  rw [RankinSelbergTheory.RankinSelbergArchimedeanGL2.partialWhittakerCoefficient_const_mul, e]
  simp only [pW]; ring
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
theorem cne (x : ℝ) : ((Real.exp x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos x).ne'
def aC (τ : ℝ) : GL (Fin 2) ℂ := RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd (Real.exp (τ / 2) : ℝ) (Real.exp (-(τ / 2)) : ℝ) (cne _) (cne _)
theorem aT_zero : aT 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [aT, dd]
theorem aC_zero : aC 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [aC, RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd]
theorem iwasawa_real_gl2 (g : GL (Fin 2) ℝ) : ∃ (s p q : ℝ) (hp : 0 < p) (hq : 0 < q), ∃ κ ∈ MaximalCompactGL ℝ 2, g = upperUnipotentReal s * dd p q hp.ne' hq.ne' * κ := by
  have hq : 0 < Real.sqrt (RR g) := Real.sqrt_pos.2 (iwasawaRadius_pos_real g)
  have hp : 0 < |g.val.det| / Real.sqrt (RR g) := div_pos (abs_pos.2 g.det_ne_zero) hq
  exact ⟨_, _, _, hp, hq, _, borelPart_inv_mul_mem_orthogonal g, by
    have : g = bI g * ((bI g)⁻¹ * g) := by simp
    exact this⟩
theorem exists_iwasawa_complexPlace (g : GL (Fin 2) ℂ) : ∃ (s : ℂ) (p q : ℝ) (hp : 0 < p) (hq : 0 < q), ∃ κ ∈ MaximalCompactGL ℂ 2,
    g = RankinSelbergTheory.RankinSelbergArchimedeanGL2.upperUnipotentComplex s * RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd p q (Complex.ofReal_ne_zero.2 hp.ne') (Complex.ofReal_ne_zero.2 hq.ne') * κ := by
  have hq : 0 < Real.sqrt (RankinSelbergTheory.RankinSelbergArchimedeanGL2.RR g) := Real.sqrt_pos.2 (RankinSelbergTheory.RankinSelbergArchimedeanGL2.iwasawaRadius_pos_complex g)
  have d0 : g.val.det ≠ 0 := g.det_ne_zero
  have n0 : 0 < ‖g.val.det‖ := norm_pos_iff.2 d0
  have nc : (‖g.val.det‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 n0.ne'
  have hp : 0 < ‖g.val.det‖ / Real.sqrt (RankinSelbergTheory.RankinSelbergArchimedeanGL2.RR g) := div_pos n0 hq
  set ph := g.val.det / ‖g.val.det‖
  have ph0 : ph ≠ 0 := div_ne_zero d0 nc
  have pn : conj ph * ph = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, Complex.norm_real, norm_norm, div_self n0.ne']; simp
  set D := RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd ph 1 ph0 one_ne_zero
  have hD : D ∈ MaximalCompactGL ℂ 2 := by
    rw [LocalHarmonicAnalysis.Lr.MaximalCompactGL, Loc.mem_unitaryMaximalCompact]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, pn]
  refine ⟨RankinSelbergTheory.RankinSelbergArchimedeanGL2.NN g / RankinSelbergTheory.RankinSelbergArchimedeanGL2.RR g, _, _, hp, hq, D * ((RankinSelbergTheory.RankinSelbergArchimedeanGL2.bI g)⁻¹ * g), mul_mem hD (RankinSelbergTheory.RankinSelbergArchimedeanGL2.borelPart_inv_mul_mem_unitary g), ?_⟩
  have e : RankinSelbergTheory.RankinSelbergArchimedeanGL2.bI g = RankinSelbergTheory.RankinSelbergArchimedeanGL2.upperUnipotentComplex (RankinSelbergTheory.RankinSelbergArchimedeanGL2.NN g / RankinSelbergTheory.RankinSelbergArchimedeanGL2.RR g) * RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd ((‖g.val.det‖ / Real.sqrt (RankinSelbergTheory.RankinSelbergArchimedeanGL2.RR g) : ℝ) : ℂ) (Real.sqrt (RankinSelbergTheory.RankinSelbergArchimedeanGL2.RR g) : ℝ)
      (Complex.ofReal_ne_zero.2 hp.ne') (Complex.ofReal_ne_zero.2 hq.ne') * D := by
    rw [RankinSelbergTheory.RankinSelbergArchimedeanGL2.bI, mul_assoc]
    congr 1
    have s0 := RankinSelbergTheory.RankinSelbergArchimedeanGL2.sq_ne g
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd, Matrix.mul_apply, Fin.sum_univ_two, ph]
    field_simp
  rw [← mul_assoc, ← e]; simp
variable {K : Type} [Field K] [NumberField K]
theorem iwasawa_archimedean_gl2 (g : ArchimedeanGL₃ K 2) : ∃ (u t k : ArchimedeanGL₃ K 2) (x : RP K → Fin 2 → ℝ) (y : CP K → Fin 2 → ℝ), IsArchimedeanUnitriangular u ∧ (∀ v i, 0 < x v i) ∧ (∀ v i, 0 < y v i) ∧
    (∀ v, (t.1 v).val = diagonal (x v)) ∧ (∀ v, (t.2 v).val = diagonal fun i => (y v i : ℂ)) ∧
    (∀ v, k.1 v ∈ UnitaryMaximalCompact ℝ (Fin 2)) ∧ (∀ v, k.2 v ∈ UnitaryMaximalCompact ℂ (Fin 2)) ∧ g = u * t * k := by
  choose s p q hp hq κ hκ e using fun v => iwasawa_real_gl2 (g.1 v)
  choose s' p' q' hp' hq' κ' hκ' e' using fun v => exists_iwasawa_complexPlace (g.2 v)
  refine ⟨(fun v => upperUnipotentReal (s v), fun v => RankinSelbergTheory.RankinSelbergArchimedeanGL2.upperUnipotentComplex (s' v)), (fun v => dd (p v) (q v) (hp v).ne' (hq v).ne',
    fun v => RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd (p' v) (q' v) (Complex.ofReal_ne_zero.2 (hp' v).ne') (Complex.ofReal_ne_zero.2 (hq' v).ne')), (κ, κ'),
    fun v => ![p v, q v], fun v => ![p' v, q' v], ⟨fun v => upperUnipotent_unitriangular _, fun v i j h => ?_⟩, fun v i => ?_, fun v i => ?_, fun v => ?_, fun v => ?_, hκ, hκ', ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [RankinSelbergTheory.RankinSelbergArchimedeanGL2.upperUnipotentComplex]
  · fin_cases i; exacts [hp v, hq v]
  · fin_cases i; exacts [hp' v, hq' v]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [dd, Matrix.diagonal]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd, Matrix.diagonal]
  · exact Prod.ext (funext e) (funext e')
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K]
def TT (r : RP K ⊕ CP K → ℝ) : ArchimedeanGL₃ K 2 := (fun v => aT (r (.inl v)), fun v => aC (r (.inr v)))
def BBf (u₁ u₂ : ℂ) : RP K ⊕ CP K → ℝ → ℂ :=
  Sum.elim (fun _ τ => gR ((u₁ - u₂) / 2) (Real.exp τ)) (fun _ τ => (Real.exp τ : ℂ) * ScaledBesselK (u₁ - u₂) (Real.exp τ))
def HasComplexPlaceTorusShape (w : ArchimedeanGL₃ K 2 → ℂ) (u₁ u₂ : ℂ) : Prop := ∀ (v : CP K) (x₀ : ArchimedeanGL₃ K 2), x₀.2 v = 1 → ∃ c, ∀ τ : ℝ,
  w (x₀ * RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂ v (aC τ)) = c * ((Real.exp τ : ℂ) * ScaledBesselK (u₁ - u₂) (Real.exp τ))
theorem TT_r (r : RP K ⊕ CP K → ℝ) (v : RP K) (τ : ℝ) :
    TT (Function.update r (.inl v) τ) = TT (Function.update r (.inl v) 0) * jJ v (aT τ) := by
  refine Prod.ext (funext fun v' => ?_) (funext fun v' => ?_)
  · by_cases h : v' = v
    · subst h; simp [TT, jJ, aT_zero]
    · have : (Sum.inl v' : RP K ⊕ CP K) ≠ .inl v := fun e => h (Sum.inl_injective e)
      simp [TT, jJ, h, Function.update_of_ne this]
  · have : (Sum.inr v' : RP K ⊕ CP K) ≠ .inl v := by simp
    simp [TT, jJ, Function.update_of_ne this]
theorem TT_c (r : RP K ⊕ CP K → ℝ) (v : CP K) (τ : ℝ) :
    TT (Function.update r (.inr v) τ) = TT (Function.update r (.inr v) 0) * RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂ v (aC τ) := by
  refine Prod.ext (funext fun v' => ?_) (funext fun v' => ?_)
  · have : (Sum.inl v' : RP K ⊕ CP K) ≠ .inr v := by simp
    simp [TT, RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂, Function.update_of_ne this]
  · by_cases h : v' = v
    · subst h; simp [TT, RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂, aC_zero]
    · have : (Sum.inr v' : RP K ⊕ CP K) ≠ .inr v := fun e => h (Sum.inr_injective e)
      simp [TT, RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂, h, Function.update_of_ne this]
theorem exists_besselFactor_ne_zero (u₁ u₂ : ℂ) (i : RP K ⊕ CP K) : ∃ τ, BBf u₁ u₂ i τ ≠ 0 := by
  rcases i with v | v
  · obtain ⟨y, hy, h⟩ := exists_realWhittakerRadial_ne_zero ((u₁ - u₂) / 2)
    exact ⟨Real.log y, by simpa [BBf, Real.exp_log hy] using h⟩
  · obtain ⟨y, hy, h⟩ := RankinSelbergTheory.RankinSelbergArchimedeanGL2.exists_KB_ne_zero (u₁ - u₂)
    refine ⟨Real.log y, ?_⟩
    simp only [BBf, Sum.elim_inr, Real.exp_log hy]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') h
section
variable {π : Cusp K (Fin 2)} {e : ℕ} {u₁ u₂ : ℂ} {ωc : GL (Fin 2) ℂ → ℂ} {w : ArchimedeanGL₃ K 2 → ℂ}
theorem exists_whittaker_torus_eq_const_mul_prod (W : IsSignTwistedWhittaker π e (ωs u₁ u₂) ωc w) (hS : HasComplexPlaceTorusShape w u₁ u₂) :
    ∃ c, ∀ r, w (TT r) = c * ∏ i, BBf u₁ u₂ i (r i) := by
  refine prod_slot (Φ := fun r => w (TT r)) (exists_besselFactor_ne_zero u₁ u₂) fun i r => ?_
  rcases i with v | v
  · obtain ⟨c, hc⟩ := exists_signTwistedWhittaker_realTorus_eq_const_mul W v (x₀ := TT (Function.update r (.inl v) 0)) (by simp [TT, aT_zero])
    refine ⟨c, fun y => ?_⟩
    have := hc (Real.exp y) (Real.exp_pos y)
    rw [Real.log_exp] at this
    simp only [BBf, Sum.elim_inl]
    rw [TT_r]; exact this
  · obtain ⟨c, hc⟩ := hS v (TT (Function.update r (.inr v) 0)) (by simp [TT, aC_zero])
    refine ⟨c, fun y => ?_⟩
    simp only [BBf, Sum.elim_inr]
    rw [TT_c]; exact hc y
end
theorem half_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (Real.log (a / b) / 2) * Real.sqrt (a * b) = a ∧ Real.exp (-(Real.log (a / b) / 2)) * Real.sqrt (a * b) = b := by
  have h0 : 0 < a / b := div_pos ha hb
  have e1 : Real.exp (Real.log (a / b) / 2) = Real.sqrt (a / b) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h0]; congr 1; ring
  have e2 : Real.exp (-(Real.log (a / b) / 2)) = Real.sqrt (b / a) := by
    rw [Real.exp_neg, e1, ← Real.sqrt_inv, inv_div]
  rw [e1, e2, ← Real.sqrt_mul h0.le, ← Real.sqrt_mul (div_pos hb ha).le]
  constructor
  · rw [show a / b * (a * b) = a ^ 2 by field_simp, Real.sqrt_sq ha.le]
  · rw [show b / a * (a * b) = b ^ 2 by field_simp, Real.sqrt_sq hb.le]
theorem xi_det (e : ℕ) {k : GL (Fin 2) ℝ} (hk : k ∈ MaximalCompactGL ℝ 2) : xiM e k = ((k.val.det : ℝ) : ℂ) ^ e := by
  rw [signDetCharacter_apply]
  rcases (abs_eq zero_le_one).1 (det_k hk) with h | h <;> simp [chR, h]
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1 RankinSelbergTheory.WhittakerModels
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K]
theorem full {π : Cusp K (Fin 2)} {e : ℕ} {u₁ u₂ : ℂ} {ωc : GL (Fin 2) ℂ → ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} (W : IsSignTwistedWhittaker π e (ωs u₁ u₂) ωc w)
    (hS : HasComplexPlaceTorusShape w u₁ u₂) (hC : ∀ (v : CP K) (x : ArchimedeanGL₃ K 2) {s : ℝ} (hs : 0 < s),
      w (x * RankinSelbergTheory.RankinSelbergArchimedeanGL2.complexPlaceEmbedding₂ v (RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd s s (Complex.ofReal_ne_zero.2 hs.ne') (Complex.ofReal_ne_zero.2 hs.ne'))) = (s : ℂ) ^ (2 * (u₁ + u₂)) * w x) :
    ∃ c, ∀ (u t k : ArchimedeanGL₃ K 2) (x : RP K → Fin 2 → ℝ) (y : CP K → Fin 2 → ℝ), IsArchimedeanUnitriangular u → (∀ v i, 0 < x v i) → (∀ v i, 0 < y v i) →
      (∀ v, (t.1 v).val = diagonal (x v)) → (∀ v, (t.2 v).val = diagonal fun i => (y v i : ℂ)) →
      (∀ v, k.1 v ∈ UnitaryMaximalCompact ℝ (Fin 2)) → (∀ v, k.2 v ∈ UnitaryMaximalCompact ℂ (Fin 2)) → w (u * t * k) = c * (cb false u *
        (∏ v, (((k.1 v).val.det : ℝ) : ℂ) ^ e * ((x v 0 / x v 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((x v 0 * x v 1 : ℝ) : ℂ) ^ ((u₁ + u₂) / 2) *
          ScaledBesselK ((u₁ - u₂) / 2) (x v 0 / x v 1 / 2)) *
        ∏ v, ((y v 0 / y v 1 : ℝ) : ℂ) * ((y v 0 * y v 1 : ℝ) : ℂ) ^ (u₁ + u₂) * ScaledBesselK (u₁ - u₂) (y v 0 / y v 1)) := by
  obtain ⟨c, hc⟩ := exists_whittaker_torus_eq_const_mul_prod W hS
  refine ⟨c, fun u t k x y hu hx hy ht ht' hk hk' => ?_⟩
  have px : ∀ v, 0 < x v 0 * x v 1 := fun v => mul_pos (hx v 0) (hx v 1)
  have py : ∀ v, 0 < y v 0 * y v 1 := fun v => mul_pos (hy v 0) (hy v 1)
  have dx : ∀ v, 0 < x v 0 / x v 1 := fun v => div_pos (hx v 0) (hx v 1)
  have dy : ∀ v, 0 < y v 0 / y v 1 := fun v => div_pos (hy v 0) (hy v 1)
  set σ : RP K → ℝ := fun v => Real.sqrt (x v 0 * x v 1)
  set σ' : CP K → ℝ := fun v => Real.sqrt (y v 0 * y v 1)
  have sp : ∀ v, 0 < σ v := fun v => Real.sqrt_pos.2 (px v)
  have sp' : ∀ v, 0 < σ' v := fun v => Real.sqrt_pos.2 (py v)
  set r : RP K ⊕ CP K → ℝ := Sum.elim (fun v => Real.log (x v 0 / x v 1)) (fun v => Real.log (y v 0 / y v 1))
  set Zr : RP K → GL (Fin 2) ℝ := fun v => dd (σ v) (σ v) (sp v).ne' (sp v).ne'
  set Zc : CP K → GL (Fin 2) ℂ := fun v => RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd (σ' v) (σ' v) (Complex.ofReal_ne_zero.2 (sp' v).ne') (Complex.ofReal_ne_zero.2 (sp' v).ne')
  set S := (Finset.univ : Finset (RP K))
  set S' := (Finset.univ : Finset (CP K))
  have ht0 : t = TT r * (fun v => if v ∈ S then Zr v else 1, 1) * (1, fun v => if v ∈ S' then Zc v else 1) := by
    refine Prod.ext (funext fun v => Units.ext ?_) (funext fun v => Units.ext ?_)
    · obtain ⟨a, b⟩ := half_exp (hx v 0) (hx v 1)
      rw [ht v]
      ext i j; fin_cases i <;> fin_cases j <;> simp [TT, Zr, S, r, aT, dd, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, σ, a, b]
    · obtain ⟨a, b⟩ := half_exp (hy v 0) (hy v 1)
      have a' := congrArg (fun z : ℝ => (z : ℂ)) a
      have b' := congrArg (fun z : ℝ => (z : ℂ)) b
      simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat] at a' b'
      rw [ht' v]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [TT, Zc, S', r, aC, RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, σ', a', b']
  have hk0 : k = (fun v => if v ∈ S then k.1 v else 1, 1) * (1, fun v => if v ∈ S' then k.2 v else 1) := by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;> simp [S, S']
  have R1 := mulR (w := w) (P := (· ∈ MaximalCompactGL ℝ 2)) (c := xiM e) (fun v a x h => W.fixR v a h x) S k.1 hk
  have C1 := mulC (w := w) (P := (· ∈ MaximalCompactGL ℂ 2)) (c := fun _ => 1) (fun v a x h => by rw [W.fixC v a h]; simp) S' k.2 hk'
  have R2 := mulR (w := w) (P := fun a => ∃ (s : ℝ) (hs : 0 < s), a = dd s s hs.ne' hs.ne') (c := fun a => ((a.val 0 0 : ℝ) : ℂ) ^ (u₁ + u₂))
    (fun v a x ⟨s, hs, e⟩ => by subst e; rw [signTwistedWhittaker_mul_real_scalar W v hs x]; simp [dd]) S Zr (fun v => ⟨_, sp v, rfl⟩)
  have C2 := mulC (w := w) (P := fun a => ∃ (s : ℝ) (hs : 0 < s), a = RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd s s (Complex.ofReal_ne_zero.2 hs.ne') (Complex.ofReal_ne_zero.2 hs.ne'))
    (c := fun a => (((a.val 0 0).re : ℝ) : ℂ) ^ (2 * (u₁ + u₂))) (fun v a x ⟨s, hs, e⟩ => by subst e; rw [hC v x hs]; simp [RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd]) S' Zc (fun v => ⟨_, sp' v, rfl⟩)
  have R : ∀ v, xiM e (k.1 v) * (((Zr v).val 0 0 : ℝ) : ℂ) ^ (u₁ + u₂) * gR ((u₁ - u₂) / 2) (Real.exp (Real.log (x v 0 / x v 1))) =
      (((k.1 v).val.det : ℝ) : ℂ) ^ e * ((x v 0 / x v 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((x v 0 * x v 1 : ℝ) : ℂ) ^ ((u₁ + u₂) / 2) *
          ScaledBesselK ((u₁ - u₂) / 2) (x v 0 / x v 1 / 2) := fun v => by
    have e1 : ((Zr v).val 0 0 : ℝ) = σ v := by simp [Zr, dd]
    have e2 := RankinSelbergTheory.RankinSelbergArchimedeanGL2.sqrt_cpow (px v) ((u₁ + u₂) / 2)
    have e3 := RankinSelbergTheory.RankinSelbergArchimedeanGL2.sqrt_cpow (dx v) (1 / 2)
    rw [show 2 * ((u₁ + u₂) / 2) = u₁ + u₂ by ring] at e2
    rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, Complex.cpow_one] at e3
    rw [e1, Real.exp_log (dx v), gR, xi_det e (hk v), e2, ← e3]
    ring
  have Cc : ∀ v, (((Zc v).val 0 0).re : ℂ) ^ (2 * (u₁ + u₂)) * ((Real.exp (Real.log (y v 0 / y v 1)) : ℝ) * ScaledBesselK (u₁ - u₂) (Real.exp (Real.log (y v 0 / y v 1)))) =
      ((y v 0 / y v 1 : ℝ) : ℂ) * ((y v 0 * y v 1 : ℝ) : ℂ) ^ (u₁ + u₂) * ScaledBesselK (u₁ - u₂) (y v 0 / y v 1) := fun v => by
    have e1 : (((Zc v).val 0 0).re : ℝ) = σ' v := by simp [Zc, RankinSelbergTheory.RankinSelbergArchimedeanGL2.dd]
    rw [e1, RankinSelbergTheory.RankinSelbergArchimedeanGL2.sqrt_cpow (py v), Real.exp_log (dy v)]
    ring
  have e0 : w (t * k) = (∏ v ∈ S', (1 : ℂ)) * ((∏ v ∈ S, xiM e (k.1 v)) * w t) := by
    conv_lhs => rw [hk0, ← mul_assoc, C1, R1]
  rw [mul_assoc, W.eqv u hu, e0, ht0, C2, R2, hc, Fintype.prod_sum_type]
  simp only [BBf, Sum.elim_inl, Sum.elim_inr, r]
  rw [← Finset.prod_congr rfl fun v _ => R v, ← Finset.prod_congr rfl fun v _ => Cc v]
  simp only [S, S', Finset.prod_mul_distrib, Finset.prod_const_one, one_mul]
  ring
end RankinSelbergTheory.SignTwist₂
end
end
