import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.DerivedRepresentation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.DeRhamAugmentation₂
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def augmentationFunction (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (f : FiniteAdelicGL₁₁ D → V) (x : RamanujanSelberg.G D.K D.N) : V :=
  ρi (fun ι => twistedInfiniteCoordinate D j ι x)⁻¹ (f (adelicFinitePart D x))

def augmentationZeroForm (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (f : FiniteAdelicGL₁₁ D → V) : Alt D V 0 :=
  AlternatingMap.constOfIsEmpty ℂ (ComplexLieAlgebraCoordinates D) (Fin 0) (augmentationFunction D j ρi f)

lemma augmentationZeroForm_apply (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (f : FiniteAdelicGL₁₁ D → V) X x :
    augmentationZeroForm D j ρi f X x = augmentationFunction D j ρi f x := rfl

lemma twistedCoord_mul (ι : D.K →+* ℂ) (x h : RamanujanSelberg.G D.K D.N) : twistedInfiniteCoordinate D j ι (x * h) = twistedInfiniteCoordinate D j ι x * twistedInfiniteCoordinate D j ι h := by
  rw [twistedCoord_eq_twistedCoordHom, twistedCoord_eq_twistedCoordHom, twistedCoord_eq_twistedCoordHom, map_mul]

lemma aug_ex (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (f : FiniteAdelicGL₁₁ D → V) (x : RamanujanSelberg.G D.K D.N)
    (Y : RealLieAlgebraCoordinates D j) :
    augmentationFunction D j ρi f (x * ex D j Y) = ρi (fun ι => eU D (-(rl D j Y ι))) (augmentationFunction D j ρi f x) := by
  unfold augmentationFunction
  rw [map_mul, finitePart_archExp, mul_one]
  have e : (fun ι => twistedInfiniteCoordinate D j ι (x * ex D j Y)) = (fun ι => twistedInfiniteCoordinate D j ι x) * (fun ι => eU D (rl D j Y ι)) := by
    funext ι; rw [twistedCoord_mul, twistedCoord_eq_twistedCoordHom D j ι (ex D j Y), twistedCoordHom_ex]; rfl
  have e2 : (fun ι => eU D (-(rl D j Y ι))) = (fun ι => eU D (rl D j Y ι))⁻¹ := by
    funext ι; rw [Pi.inv_apply, expUnit_inv]
  rw [e, e2, mul_inv_rev, map_mul, Module.End.mul_apply]

lemma aug_mem {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hE : IsArchimedeanExtension D j σ ρi) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (f : FiniteAdelicGL₁₁ D → V) (hf : f ∈ LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) : augmentationZeroForm D j ρi f ∈ Om D j ρi U 0 := by
  refine ⟨fun X ⟨m, _⟩ => m.elim0, fun X ℓ x => ?_, fun X u hu h x hh => ?_, fun κ hk h hh X x => ?_⟩
  · simp only [augmentationZeroForm_apply, aug_ex]
    exact smooth_neg hE _ ℓ
  · simp only [augmentationZeroForm_apply]
    have hfin : adelicFinitePart D h = u := Units.ext (Matrix.ext fun a b => (hh a b).2)
    have htw : ∀ ι, twistedInfiniteCoordinate D j ι h = 1 := fun ι => by rw [twistedCoord_eq_twistedCoordHom]; exact twistedCoordHom_of_fst D j ι h fun a b => (hh a b).1
    unfold augmentationFunction
    have e : (fun ι => twistedInfiniteCoordinate D j ι (x * h)) = fun ι => twistedInfiniteCoordinate D j ι x := by
      funext ι; rw [twistedCoord_mul, htw, mul_one]
    rw [map_mul, hfin, hf u hu, e]
  · simp only [augmentationZeroForm_apply]
    have hfin : adelicFinitePart D h = 1 := finitePart_eq_one_of_snd D h hh.1
    unfold augmentationFunction
    rw [map_mul, hfin, mul_one]
    have e : (fun ι => twistedInfiniteCoordinate D j ι (x * h)) = (fun ι => twistedInfiniteCoordinate D j ι x) * κ := by
      funext ι; rw [twistedCoord_mul, hh.2 ι]; rfl
    rw [e, mul_inv_rev, map_mul, Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply]

lemma aug_equiv {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hE : IsArchimedeanExtension D j σ ρi)
    (γ : GL (Fin D.N) D.K) (f : FiniteAdelicGL₁₁ D → V) (x : RamanujanSelberg.G D.K D.N) :
    augmentationFunction D j ρi (fun g => σ γ (f ((iK D γ)⁻¹ * g))) x = augmentationFunction D j ρi f ((rationalPointsToAdelic D γ)⁻¹ * x) := by
  unfold augmentationFunction
  rw [map_mul, map_inv (adelicFinitePart D), finitePart_rationalPointsToAdelic]
  have e : (fun ι => twistedInfiniteCoordinate D j ι ((rationalPointsToAdelic D γ)⁻¹ * x)) = (fun ι => twistedInfiniteCoordinate D j ι (rationalPointsToAdelic D γ))⁻¹ * (fun ι => twistedInfiniteCoordinate D j ι x) := by
    funext ι; rw [twistedCoord_mul, twistedCoord_eq_twistedCoordHom D j ι (rationalPointsToAdelic D γ)⁻¹, map_inv (twistedCoordHom D j ι), ← twistedCoord_eq_twistedCoordHom]; rfl
  have hs : σ γ = ρi (fun ι => twistedInfiniteCoordinate D j ι (rationalPointsToAdelic D γ)) := by
    rw [hE.1 γ]; congr 1; funext ι; rw [twistedCoord_eq_twistedCoordHom, twistedCoordHom_iKA]
  rw [e, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply, hs]

lemma real_add_I_smul_imag_eq (Z : ComplexLieAlgebraCoordinates D) :
    (fun ι => rl D j (Y1 D j Z) ι) + Complex.I • (fun ι => rl D j (Y2 D j Z) ι) = Z := by
  funext ι
  by_cases h : Phi D j ι
  · simp only [Pi.add_apply, Pi.smul_apply, lieComponent_of_mem D j _ ι h]
    ext a b
    simp only [Y1, Y2, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.sub_apply]
    field_simp
    ring
  · have h1 := at_least D j ι h
    simp only [Pi.add_apply, Pi.smul_apply, rl_of_not_phi_eq_neg_conjTranspose D j _ ι h]
    ext a b
    simp only [Y1, Y2, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, smul_eq_mul, Matrix.sub_apply, conjEmbedding_involution, star_div₀, star_sub, star_add, star_mul',
      Complex.star_def, Complex.conj_I, map_ofNat, Complex.conj_conj]
    field_simp
    ring

lemma dR_augF_eq_neg {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hE : IsArchimedeanExtension D j σ ρi) (f : FiniteAdelicGL₁₁ D → V)
    (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) (L : ComplexLieAlgebraCoordinates D →L[ℂ] ℂ)
    (hL : ∀ A : ComplexLieAlgebraCoordinates D, HasDerivAt (fun t : ℝ => ℓ (ρi (fun ι => eU D ((t : ℂ) • A ι)) (augmentationFunction D j ρi f x))) (L A) 0)
    (Y : RealLieAlgebraCoordinates D j) : rightDerivative₃ D j (fun y => ℓ (augmentationFunction D j ρi f y)) Y x = -L (fun ι => rl D j Y ι) := by
  unfold rightDerivative₃
  simp only [aug_ex]
  set G : RealLieAlgebraCoordinates D j → ℂ := fun Y' => ℓ (ρi (fun ι => eU D (-(rl D j Y' ι))) (augmentationFunction D j ρi f x)) with hG
  have hd : DifferentiableAt ℝ G 0 := ((smooth_neg hE (augmentationFunction D j ρi f x) ℓ (n := 1)).differentiable one_ne_zero) 0
  have h1 : HasDerivAt (fun t : ℝ => t • Y) Y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
  have h2 : HasDerivAt (G ∘ fun t : ℝ => t • Y) (fderiv ℝ G 0 Y) 0 := by
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have e : (G ∘ fun t : ℝ => t • Y) = fun t : ℝ => ℓ (ρi (fun ι => eU D ((t : ℂ) • (-(rl D j Y ι)))) (augmentationFunction D j ρi f x)) := by
    funext t
    simp only [Function.comp_apply, hG, lieComponent_smul, smul_neg]
  rw [e] at h2
  have := h2.unique (hL (fun ι => -(rl D j Y ι)))
  rw [this]
  have : (fun ι => -(rl D j Y ι)) = -(fun ι => rl D j Y ι) := rfl
  rw [this, map_neg]

lemma augmentationFunction_closed {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hE : IsArchimedeanExtension D j σ ρi) (f : FiniteAdelicGL₁₁ D → V)
    (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) :
    dC D j (fun y => ℓ (augmentationFunction D j ρi f y)) Z x + dRho D ρi Z (augmentationFunction D j ρi f x) ℓ = 0 := by
  obtain ⟨L, hL⟩ := dRho_lin hE (augmentationFunction D j ρi f x) ℓ
  unfold dC
  rw [dR_augF_eq_neg D j hE f x ℓ L (fun A => (hL A).2), dR_augF_eq_neg D j hE f x ℓ L (fun A => (hL A).2), (hL Z).1]
  have hz := congrArg L (real_add_I_smul_imag_eq D j Z)
  rw [map_add, map_smul, smul_eq_mul] at hz
  rw [← hz]
  ring

end ArtinGaloisProofs.DeRhamAugmentation₂
