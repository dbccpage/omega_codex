module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private theorem smul_apply (c : ℂ) (F : BaseRing g) (x : baseOpen g) : (c • F).1 x = c * F.1 x := rfl

private theorem modularJacobian_apply (F : BaseIndex g → BaseRing g) (x : baseOpen g) :
    (modularJacobian F).1 x = ((2 * Real.pi * I) ^ Fintype.card (SiegelIndex g))⁻¹ *
      (x.1 none ^ (2 * g + 3) * (smoothRing.jacobian F).1 x) := rfl

private theorem ThetaSymmetry.pullback_apply {M : ℕ} (Γ : ThetaSymmetry g M) (F : BaseRing g) (x : baseOpen g) :
    (Γ.pullback F).1 x = F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ := rfl

private theorem value_apply (x : baseOpen g) (F : BaseRing g) : smoothRing.value x F = F.1 x := rfl

private theorem value_aeval {σ : Type} (v : σ → BaseRing g) (P : MvPolynomial σ ℚ) (x : baseOpen g) :
    smoothRing.value x (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => (v i).1 x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  have h := MvPolynomial.eval₂_comp_left (smoothRing.value x).toRingHom (algebraMap ℚ (BaseRing g)) v P
  rw [RingHom.ext_rat ((smoothRing.value x).toRingHom.comp (algebraMap ℚ (BaseRing g))) (algebraMap ℚ ℂ)] at h
  exact h

private theorem aeval_mul_of_isHomogeneous {σ A : Type} [CommRing A] [Algebra ℚ A]
    {P : MvPolynomial σ ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    MvPolynomial.aeval (fun i => a * v i) P = a ^ d * MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hP.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  ring

private theorem norm_levelRoot (M : ℕ) : ‖levelRoot M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [levelRoot, h, norm_exp_ofReal_mul_I]

private theorem modularJacobian_smul (c : BaseIndex g → ℂ) (F : BaseIndex g → BaseRing g) :
    modularJacobian (fun s => c s • F s) = (∏ s, c s) • modularJacobian F := by
  have h : smoothRing.jacobian (fun s => c s • F s) =
      algebraMap ℂ (BaseRing g) (∏ s, c s) * smoothRing.jacobian F := by
    unfold smoothRing.jacobian
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold modularJacobian
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem ThetaSymmetry.modularJacobian_pullback {M : ℕ} (Γ : ThetaSymmetry g M) (F : BaseIndex g → BaseRing g) :
    modularJacobian (fun s => Γ.pullback (F s)) =
      levelRoot M ^ Γ.volumeExponent • Γ.pullback (modularJacobian F) := by
  apply Subtype.ext
  funext x
  have hj : (smoothRing.jacobian fun s => Γ.pullback (F s)).1 x =
      (smoothRing.jacobian F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ *
        LinearMap.det (fderiv ℂ Γ.map x.1 : (BaseIndex g → ℂ) →ₗ[ℂ] BaseIndex g → ℂ) :=
    smoothRing.jacobian_pullback Γ.map Γ.contDiffOn Γ.mapsTo F x
  change (modularJacobian fun s => Γ.pullback (F s)).1 x =
    levelRoot M ^ Γ.volumeExponent * (modularJacobian F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [modularJacobian_apply, modularJacobian_apply, hj, Γ.det_fderiv x]
  change _ = _ * (_ * (Γ.map x.1 none ^ (2 * g + 3) * _))
  rw [Γ.map_none x]
  ring

theorem ThetaSymmetry.thetaNull_eq {M : ℕ} (Γ : ThetaSymmetry g M) (a : Characteristic g M) :
    thetaNull M a = levelRoot M ^ Γ.exponent a • Γ.pullback (thetaNull M (Γ.perm a)) := by
  apply Subtype.ext
  funext x
  have hx : Siegel (baseMatrix x.1) := x.2
  change (thetaNull M a).1 x = levelRoot M ^ Γ.exponent a * (thetaNull M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [thetaNull_apply, thetaNull_apply]
  change _ = _ * (Γ.map x.1 none * thetaConstant M (baseMatrix (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.baseMatrix_map x, Γ.thetaConstant_eq _ hx a]
  ring

theorem ThetaSymmetry.gradientForm_eq {M : ℕ} (Γ : ThetaSymmetry g M) (E : Fin g → Characteristic g M) :
    gradientForm M E =
      levelRoot M ^ (Γ.gradientExponent + ∑ i, Γ.exponent (E i)) • Γ.pullback (gradientForm M (Γ.perm ∘ E)) := by
  apply Subtype.ext
  funext x
  have hx : Siegel (baseMatrix x.1) := x.2
  change (gradientForm M E).1 x = levelRoot M ^ (Γ.gradientExponent + ∑ i, Γ.exponent (E i)) *
    (gradientForm M (Γ.perm ∘ E)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [gradientForm_apply, gradientForm_apply]
  change _ = _ * (Γ.map x.1 none ^ (g + 2) * gradientDeterminant M (baseMatrix (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.baseMatrix_map x, Γ.gradientDeterminant_eq _ hx E]
  ring

theorem ThetaSymmetry.frameJacobian_eq {M : ℕ} (Γ : ThetaSymmetry g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (f : Frame g M) :
    frameJacobian M τ f = levelRoot M ^ (Γ.volumeExponent + ∑ s, Γ.exponent (f s)) *
      Γ.factor τ ^ frameDegree g * frameJacobian M (Γ.act τ) (Γ.perm ∘ f) := by
  obtain ⟨x, hxτ, hx1⟩ := exists_baseOpen hτ 1
  have key : frameForm M f = levelRoot M ^ (Γ.volumeExponent + ∑ s, Γ.exponent (f s)) •
      Γ.pullback (frameForm M (Γ.perm ∘ f)) := by
    have hθ : (fun s => thetaNull M (f s)) =
        fun s => levelRoot M ^ Γ.exponent (f s) • Γ.pullback (thetaNull M (Γ.perm (f s))) :=
      funext fun s => Γ.thetaNull_eq (f s)
    rw [frameForm, hθ, modularJacobian_smul, Γ.modularJacobian_pullback, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have h := congrArg (fun F : BaseRing g => F.1 x) key
  change (frameForm M f).1 x = levelRoot M ^ (Γ.volumeExponent + ∑ s, Γ.exponent (f s)) *
    (frameForm M (Γ.perm ∘ f)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
  rw [frameForm_apply, frameForm_apply] at h
  change _ = _ * (Γ.map x.1 none ^ frameDegree g * frameJacobian M (baseMatrix (Γ.map x.1)) _) at h
  rw [Γ.map_none x, Γ.baseMatrix_map x, hxτ, hx1, one_pow, one_mul, one_mul] at h
  rw [h]
  ring

theorem thetaReduction_of_exactReduction (h : ExactReduction) : ThetaReduction := by
  intro g
  obtain ⟨c, hc, hred⟩ := h g
  refine ⟨c, hc, fun M hM h4 τ hτ => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hred M hM h4 τ hτ
  refine ⟨Γ.act τ, ‖Γ.factor τ‖, Γ.perm, Γ.classPerm, hΓ, norm_pos_iff.2 (Γ.factor_ne_zero τ hτ),
    Γ.inQuarterClass, fun a => ?_, fun f => ?_⟩
  · rw [Γ.thetaConstant_eq τ hτ a, norm_mul, norm_mul, norm_pow, norm_levelRoot, one_pow, one_mul]
  · rw [Γ.frameJacobian_eq hτ f, norm_mul, norm_mul, norm_pow, norm_pow, norm_levelRoot, one_pow, one_mul]

theorem thetaNull_mem_modularRing (M : ℕ) (c : Characteristic g M) : thetaNull M c ∈ modularRing g M := by
  rw [modularRing, Algebra.mem_sInf]
  exact fun S hS => hS.2.1 c

theorem gradientForm_mem_modularRing (M : ℕ) (E : Fin g → Characteristic g M) :
    gradientForm M E ∈ modularRing g M := by
  rw [modularRing, Algebra.mem_sInf]
  exact fun S hS => hS.2.2.1 E

theorem levelRoot_mem_modularRing (M : ℕ) : algebraMap ℂ (BaseRing g) (levelRoot M) ∈ modularRing g M := by
  rw [modularRing, Algebra.mem_sInf]
  exact fun S hS => hS.1

theorem modularJacobian_mem_modularRing {M : ℕ} {F : BaseRing g} (hF : F ∈ modularRing g M) (f : Frame g M)
    (i : BaseIndex g) : modularJacobian (Function.update (fun s => thetaNull M (f s)) i F) ∈ modularRing g M := by
  rw [modularRing, Algebra.mem_sInf] at hF ⊢
  exact fun S hS => hS.2.2.2 F (hF S hS) f i

theorem frameForm_mem_modularRing (M : ℕ) (f : Frame g M) : frameForm M f ∈ modularRing g M := by
  have h := modularJacobian_mem_modularRing (thetaNull_mem_modularRing M (f none)) f none
  rwa [Function.update_eq_self] at h

private theorem aeval_thetaNull_mem (M : ℕ) (P : MvPolynomial (Characteristic g M) ℚ) :
    MvPolynomial.aeval (thetaNull (g := g) M) P ∈ modularRing g M := by
  have h : MvPolynomial.aeval (thetaNull (g := g) M) P ∈ Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨c, rfl⟩
  exact thetaNull_mem_modularRing M c

private theorem aeval_thetaNull_apply (M : ℕ) {P : MvPolynomial (Characteristic g M) ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (x : baseOpen g) :
    (MvPolynomial.aeval (thetaNull M) P).1 x =
      x.1 none ^ d * MvPolynomial.aeval (thetaConstant M (baseMatrix x.1)) P := by
  rw [← value_apply, value_aeval]
  simp only [thetaNull_apply]
  exact aeval_mul_of_isHomogeneous hP (x.1 none) (thetaConstant M (baseMatrix x.1))

private theorem frameForm_fun_apply (M : ℕ) (x : baseOpen g) :
    (fun f => (frameForm M f).1 x) = (x.1 none ^ frameDegree g) • frameJacobian M (baseMatrix x.1) := by
  funext f
  rw [frameForm_apply, Pi.smul_apply, smul_eq_mul]

theorem frameBoundedIntegral_of_modularFacts (h : ModularFacts) : FrameBoundedIntegral := by
  intro g
  obtain ⟨M₀, hM₀⟩ := h g
  refine ⟨M₀, fun M hM hM₀M h4 => ?_⟩
  have hB := (hM₀ M hM hM₀M h4).2.2.2.1
  intro T P hP hbound
  obtain ⟨C, hC⟩ := hbound
  have hk : 0 < frameDegree g := by
    unfold frameDegree
    positivity
  have hform : ∀ f : Frame g M,
      frameForm M f ∈ modularRing g M ∧ IsFormOfDegree (frameDegree g) (frameForm M f) :=
    fun f => ⟨frameForm_mem_modularRing M f, fun τ => frameJacobian M τ f, frameForm_apply M f⟩
  have hPform : IsFormOfDegree (frameDegree g * T) (MvPolynomial.aeval (thetaNull M) P) :=
    ⟨fun τ => MvPolynomial.aeval (thetaConstant M τ) P, aeval_thetaNull_apply M hP⟩
  have hPbound : ∀ x : baseOpen g, ‖(MvPolynomial.aeval (thetaNull M) P).1 x‖ ≤
      C * ‖fun f => (frameForm M f).1 x‖ ^ T := by
    intro x
    have hx : Siegel (baseMatrix x.1) := x.2
    have h0 : 0 ≤ ‖x.1 none‖ ^ (frameDegree g * T) := by positivity
    calc ‖(MvPolynomial.aeval (thetaNull M) P).1 x‖
        = ‖x.1 none‖ ^ (frameDegree g * T) * ‖MvPolynomial.aeval (thetaConstant M (baseMatrix x.1)) P‖ := by
          rw [aeval_thetaNull_apply M hP x, norm_mul, norm_pow]
      _ ≤ ‖x.1 none‖ ^ (frameDegree g * T) * (C * ‖frameJacobian M (baseMatrix x.1)‖ ^ T) :=
          mul_le_mul_of_nonneg_left (hC _ hx) h0
      _ = C * ‖fun f => (frameForm M f).1 x‖ ^ T := by
          rw [frameForm_fun_apply, norm_smul, norm_pow, mul_pow, ← pow_mul]
          ring
  obtain ⟨m, Q, hQ, heq⟩ := hB (Frame g M) (frameDegree g) T (frameForm M) (MvPolynomial.aeval (thetaNull M) P)
    hform hk (aeval_thetaNull_mem M P) hPform ⟨C, hPbound⟩
  refine ⟨m, Q, hQ, fun τ hτ => ?_⟩
  obtain ⟨x, hxτ, hx1⟩ := exists_baseOpen hτ 1
  have hθ : ∀ c, (thetaNull M c).1 x = thetaConstant M τ c := fun c => by
    rw [thetaNull_apply, hx1, hxτ, one_mul]
  have hJ : ∀ f, (frameForm M f).1 x = frameJacobian M τ f := fun f => by
    rw [frameForm_apply, hx1, hxτ, one_pow, one_mul]
  have h0 := congrArg (smoothRing.value x) heq
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, value_aeval, hθ, hJ] at h0
  exact h0

end AbcNumberFields.ThetaHeights
