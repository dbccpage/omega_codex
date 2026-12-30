import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LargerConstantsAction.FieldOfConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.FieldExtension

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.NodalFibres ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.CuspidalExtension

theorem exists_embedding_padicAlgCl_finite_subextension (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] :
    ∃ (ι : Ω →+* PadicAlgCl p) (L : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] L ∧ ∀ a, ι (algebraMap K Ω a) ∈ L := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  let ι : Ω →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  obtain ⟨b, hb⟩ := fg_top ℚ K
  let f : K →+* PadicAlgCl p := ι.toRingHom.comp (algebraMap K Ω)
  have : Finite (f '' b) := (b.finite_toSet.image f).to_subtype
  exact ⟨ι, adjoin ℚ_[p] (f '' b), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun a =>
    (adjoin_image_adjoin (algebraMap ℚ ℚ_[p]) f (fun c => by simp) (b : Set K)).le (subset_adjoin _ _ ⟨a, hb.ge trivial, rfl⟩)⟩

theorem action_over_larger_constants {K Ω Ω' L κ F P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] [Field L] [CharZero L] [Field κ] [Algebra L κ] [Algebra.IsAlgebraic L κ]
    [Field F] [Algebra L F] [Algebra κ F] [IsScalarTower L κ F] [IsAlgClosed F] [Group P] [TopologicalSpace P] [Group E] {p : ℕ} {𝓘} (j : P →* E) (π : E →* (Ω ≃ₐ[K] Ω))
    (inj : Function.Injective j) (ex : ∀ e, π e = 1 → ∃ q, j q = e) {M : IntermediateField K Ω'} [Algebra.IsAlgebraic M Ω'] (θ : Ω →ₐ[K] Ω') (h : Ge M →* P) (i : (Ω' ≃ₐ[M] Ω') →* E)
    (hj : ∀ s, j (h s) = i s.1) (hθ : ∀ s y, θ (π (i s) y) = s (θ y)) (ι : Ω →+* κ) (J : Ω' →+* F) (hJ : ∀ c, J (θ c) = algebraMap κ F (ι c)) (t : Finset F)
    (le : ∀ z ∈ M, J z ∈ adjoin L (t : Set F)) (cv : Cv (adjoin L (t : Set F)) ∅) (r : Ge (adjoin κ (t : Set F)) →* Ge M) (hr : ∀ u z, J ((r u).1 z) = u.1 (J z)) {C}
    (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 _ C (h.comp r)) : IsHyperbolicCurveOuterAction p {p} 𝓘 fun (σ : κ ≃ₐ[L] κ) c => ∃ e, (∀ y, ι (π e y) = σ (ι y)) ∧ ∀ x, j (c x) = e * j x * e⁻¹ := by
  have : IsAlgClosure M Ω' := ⟨‹_›, ‹_›⟩
  have key : ∀ s : F ≃ₐ[adjoin L (t : Set F)] F, ∃ s₀ : Ω' ≃ₐ[M] Ω', (∀ z, J (s₀ z) = s (J z)) ∧ ∀ u v, (∀ z, v.1 (s z) = s (u.1 z)) →
      j (h (r v)) = i s₀ * j (h (r u)) * (i s₀)⁻¹ := fun s => by
    obtain ⟨s₀, h₀⟩ := f0_res (K := M) J s.toRingEquiv fun a => s.commutes ⟨_, le _ a.2⟩
    refine ⟨s₀, h₀, fun u v w => ?_⟩
    rw [hj, hj, ← map_inv, ← map_mul, ← map_mul]
    refine congrArg i (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => J.injective ?_))
    simp only [AlgEquiv.mul_apply, hr, h₀]
    exact w _
  obtain ⟨C₂, l, mc₂, hl⟩ := exists_mc_descent_smaller_constants rfl mc cv fun g u v w o => inj (by
    obtain ⟨s₀, -, a⟩ := key g
    have o' : h (r u) = 1 := o
    exact (a u v w).trans (by rw [o', map_one, mul_one, mul_inv_cancel]))
  refine ⟨F, _, inferInstance, inferInstance, _, C₂, IsScalarTower.toAlgHom L _ F, _, mc₂, fun s σ c a ⟨e, b, d⟩ => ?_⟩
  obtain ⟨s₀, h₀, h₁⟩ := key s
  have e₂ : π (i s₀) = π e := AlgEquiv.ext fun y => ι.injective ((algebraMap _ F).injective (by
    rw [b, ← hJ, hθ, h₀, hJ]
    exact (a _).symm))
  obtain ⟨q, hq⟩ := ex (i s₀ * e⁻¹) (by rw [map_mul, map_inv, e₂, mul_inv_cancel])
  refine ⟨q, fun u v w => inj ((h₁ (l u) (l v) fun z => ?_).trans ?_)⟩
  · rw [hl, hl, w]
    exact congrArg (fun x => s (u.1 x)) (s.symm_apply_apply z)
  · rw [map_mul, map_mul, map_inv, d, hq]
    simp only [MonoidHom.comp_apply, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

theorem curveAtPlaceOfCurve_of_constant_extension (mx : MarkedGroupConstantExtension) : CurveAtPlaceOfCurve := by
  classical
  rintro p _ n K Ω P E _ _ _ _ ac _ _ _ _ _ _ X p2 ⟨Ω', _, _, _, M, C, θ, h, i, mc, -, -, hj, hθ⟩
  have := ac.1
  obtain ⟨ι, L₀, _, m₀⟩ := exists_embedding_padicAlgCl_finite_subextension p K Ω
  let _ : Algebra Ω Ω' := θ.toRingHom.toAlgebra
  have : IsScalarTower K Ω Ω' := IsScalarTower.of_algebraMap_eq fun a => (θ.commutes a).symm
  obtain ⟨t, ht⟩ := mc.1.1
  obtain ⟨C₁, ρ, mc₁, hρ⟩ := change_of_constants_adjoin (k' := Ω) mc ht
  obtain ⟨F, _, _, _, J, hJ, cv, -⟩ := exists_constant_extension_trdeg_one (K := Ω') ι
  have e₁ : adjoin (PadicAlgCl p) (t.image J : Set F) = adjoin _ (J '' adjoin Ω (t : Set Ω')) := by rw [adjoin_image_adjoin ι J hJ, Finset.coe_image]
  have cv₁ : Cv (adjoin (PadicAlgCl p) (t.image J : Set F)) ∅ := e₁ ▸ cv _ ⟨mc₁.1.1, mc₁.1.2.1, mc₁.1.2.2.1, mc₁.1.2.2.2.1, Set.finite_empty⟩
  obtain ⟨r, C', hr, mc'⟩ := mx p Ω Ω' F P ι J _ _ C₁ _ _ p2 hJ mc₁ cv₁ e₁
  obtain ⟨L, fd, cv₂⟩ := exists_finite_constants_cv_adjoin (k := L₀) _ cv₁
  have m : ∀ a, (ι.comp (algebraMap K Ω)) a ∈ L := fun a => L.algebraMap_mem ⟨_, m₀ a⟩
  have := mc.1.2.2.2.1
  refine ⟨L, PadicAlgCl p, _, inferInstance, _, inferInstance, ι, FiniteDimensional.trans ℚ_[p] L₀ L, ⟨inferInstance, inferInstance⟩, fun a => ⟨⟨_, m a⟩, rfl⟩,
    action_over_larger_constants X.j.toMonoidHom X.π.toMonoidHom X.inj (fun e => (X.ex e).1) θ h i hj hθ ι J hJ _ (fun z o => ?_) cv₂ (ρ.comp r) (fun u z => (congrArg J (hρ _ _)).trans (hr u z)) mc'⟩
  rw [Finset.coe_image, ← adjoin_image_adjoin (RingHom.codRestrict _ L m) J fun c => (congrArg J (θ.commutes c)).symm.trans (hJ _)]
  exact subset_adjoin _ _ ⟨z, ht.ge o, rfl⟩
end ProPGrothendieck.AbsoluteGenusZero
