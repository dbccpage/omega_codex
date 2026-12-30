import Gln.ForMathlib.CommutativeAlgebra.Etale.TranscendenceDegree
import Gln.ForMathlib.Derivation.Unramified
import Gln.ForMathlib.LinearAlgebra.Determinant.MaximalDeterminantBasis
later_mathlib

open MvPolynomial

universe u

noncomputable section

theorem RingHom.Etale.comp {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]
    {f : A →+* S} {g : S →+* T} (hf : f.Etale) (hg : g.Etale) : (g.comp f).Etale := by
  rw [RingHom.etale_iff_formallyUnramified_and_smooth] at hf hg ⊢
  exact ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩

theorem RingHom.Etale.flat {A S : Type u} [CommRing A] [CommRing S] {f : A →+* S} (hf : f.Etale) :
    f.Flat :=
  (iff_flat_and_formallyUnramified.1 hf).1

open scoped _root_.TensorProduct in
open Algebra Algebra.TensorProduct in
theorem RingHom.Etale.isReduced {R S : Type*} [CommRing R] [IsReduced R] [CommRing S]
    {φ : R →+* S} (hφ : φ.Etale) (finite : (minimalPrimes R).Finite) : IsReduced S := by
  algebraize [φ]
  classical
  have := finite.fintype
  have prime (p : minimalPrimes R) : p.1.IsPrime := p.2.isPrime
  let κ (p : minimalPrimes R) := p.1.ResidueField
  have embeds : Function.Injective (algebraMap R (∀ p, κ p)) := by
    have meet : sInf (minimalPrimes R) = ⊥ := by simp
    exact (injective_iff_map_eq_zero _).2 fun a zero ↦
      meet.le (Ideal.mem_sInf.2 fun p hp ↦ by simpa [κ] using congrFun zero ⟨p, hp⟩)
  have fibre (p) : IsReduced (S ⊗[R] κ p) :=
    have := FormallyUnramified.isReduced_of_field (κ p) (κ p ⊗[R] S)
    isReduced_of_injective _ (Algebra.TensorProduct.comm R _ _).injective
  have : IsReduced (S ⊗[R] ∀ p, κ p) := isReduced_of_injective _ (piRight R R S κ).injective
  exact isReduced_of_injective _ (includeLeft_injective (S := R) embeds)

open _root_.TensorProduct Algebra Algebra.TensorProduct in
theorem Algebra.TensorProduct.ker_includeRight {S B T : Type*} [CommRing S] [CommRing B]
    [CommRing T] [Algebra S B] [Algebra S T] (surjective : Function.Surjective (ofId S B)) :
    RingHom.ker (includeRight : T →ₐ[S] B ⊗[S] T) =
      (RingHom.ker (algebraMap S B)).map (algebraMap S T) := by
  let e := (Algebra.TensorProduct.lid S T).toRingEquiv
  calc _ = (RingHom.ker (map (ofId S B) (.id S T))).comap e.symm := Ideal.ext (by simp [e])
    _ = _ := by
      rw [rTensor_ker _ surjective, Ideal.comap_symm]
      exact (Ideal.map_map ..).trans (congrArg₂ _ (by ext; simp [Algebra.smul_def]) rfl)

open _root_.TensorProduct Algebra.TensorProduct in
theorem AlgHom.exists_etale_of_surjective {A S B T C : Type*} [CommRing A] [CommRing S] [CommRing B]
    [CommRing T] [CommRing C] [Algebra A S] [Algebra A B] [Algebra A T] [Algebra A C]
    {φ : S →ₐ[A] T} (hφ : φ.toRingHom.Etale) {π : S →ₐ[A] B} (surjective : Function.Surjective π)
    {ψ : T →ₐ[A] C} (onto : Function.Surjective ψ)
    (ker_eq : RingHom.ker ψ = (RingHom.ker π).map φ) :
    ∃ χ : B →ₐ[A] C, χ.toRingHom.Etale ∧ ∀ s, χ (π s) = ψ (φ s) := by
  algebraize [π.toRingHom, φ.toRingHom]
  let ν : T →ₐ[A] B ⊗[S] T := includeRight.restrictScalars A
  have ν_onto : Function.Surjective ν := includeRight_surjective T surjective
  have ker_ν : RingHom.ker ν = RingHom.ker ψ := (ker_includeRight surjective).trans ker_eq.symm
  let e : B ⊗[S] T ≃ₐ[A] C := (Ideal.quotientKerAlgEquivOfSurjective ν_onto).symm.trans
    ((Ideal.quotientEquivAlgOfEq A ker_ν).trans (Ideal.quotientKerAlgEquivOfSurjective onto))
  have value (t) : e (ν t) = ψ t := by simp [e]
  exact ⟨e.toAlgHom.comp (IsScalarTower.toAlgHom A B _),
    (RingHom.etale_algebraMap.2 inferInstance).comp (.of_bijective e.bijective),
    fun s ↦ (congrArg e (includeRight.commutes s).symm).trans (value _)⟩

theorem AlgHom.exists_surjective_away {A P B : Type*} [CommRing A] [CommRing P] [CommRing B]
    [Algebra A P] [Algebra A B] {φ : P →ₐ[A] B} (surjective : Function.Surjective φ) (r : P)
    (B' : Type*) [CommRing B'] [Algebra A B'] [Algebra B B'] [IsScalarTower A B B']
    [IsLocalization.Away (φ r) B'] : ∃ ψ : Localization.Away r →ₐ[A] B', Function.Surjective ψ ∧
      RingHom.ker ψ = (RingHom.ker φ).map (algebraMap P _) ∧
        ∀ p, ψ (algebraMap P _ p) = algebraMap B B' (φ p) :=
  ⟨IsLocalization.Away.mapₐ _ _ φ r, IsLocalization.Away.mapₐ_surjective_of_surjective r surjective,
    IsLocalization.ker_map _ φ.toRingHom
      (Submonoid.map_powers _ _), by simp [IsLocalization.Away.map]⟩

theorem MvPolynomial.ker_killCompl {R ι κ : Type*} [CommRing R] {e : κ → ι}
    (he : Function.Injective e) :
    RingHom.ker (killCompl (R := R) he) = Ideal.span (X '' (Set.range e)ᶜ) := by
  ext p
  calc killCompl he p = 0 ↔ ∀ m ∈ Set.range (Finsupp.mapDomain e), p.coeff m = 0 := by
        simp [MvPolynomial.ext_iff, coeff_killCompl]
    _ ↔ _ := by
      simp only [Finsupp.mem_range_mapDomain_iff e he, mem_ideal_span_X_image, mem_support_iff]
      exact forall_congr' fun m ↦ by simp [-Set.mem_range]; rw [not_imp_comm]; simp [-Set.mem_range]

namespace Algebra

variable (A : Type*) {S T ι : Type*} [CommRing A] [CommRing S] [CommRing T] [Algebra A S]
  [Algebra A T]

def IsEtaleCoordinates (u : ι → S) : Prop := (aeval u : MvPolynomial ι A →ₐ[A] S).toRingHom.Etale

variable {A}

theorem formallyEtale_aeval_of_basis [FormallySmooth A S] {y : ι → S} (b : Module.Basis ι S Ω[S⁄A])
    (hb : ∀ i, b i = KaehlerDifferential.D A S (y i)) :
    (aeval (R := A) y).toRingHom.FormallyEtale := by
  algebraize [(aeval (R := A) y).toRingHom]
  let dX := (KaehlerDifferential.mvPolynomialBasis A ι).baseChange S
  have maps_basis : KaehlerDifferential.mapBaseChange A (MvPolynomial ι A) S =
      (dX.equiv b (.refl ι)).toLinearMap := by
    refine dX.ext fun i ↦ ?_
    rw [LinearEquiv.coe_coe, dX.equiv_apply]
    simp [dX, hb, RingHom.algebraMap_toAlgebra]
  refine FormallyEtale.of_bijective_mapBaseChange (R := A) ?_
  rw [maps_basis]
  exact LinearEquiv.bijective _

theorem isEtaleCoordinates_of_basis [Finite ι] [Smooth A S] {y : ι → S}
    (b : Module.Basis ι S Ω[S⁄A]) (hb : ∀ i, b i = KaehlerDifferential.D A S (y i)) :
    IsEtaleCoordinates A y := by
  algebraize [(aeval (R := A) y).toRingHom]
  exact ⟨formallyEtale_aeval_of_basis b hb, .of_restrict_scalars_finitePresentation A _ _⟩

theorem isEtaleCoordinates_X : IsEtaleCoordinates A (X : ι → MvPolynomial ι A) := by
  rw [IsEtaleCoordinates, aeval_X_left]
  exact .of_bijective Function.bijective_id

namespace IsEtaleCoordinates

variable {u y : ι → S} (hu : IsEtaleCoordinates A u)
include hu

theorem map {φ : S →ₐ[A] T} (hφ : φ.toRingHom.Etale) : IsEtaleCoordinates A (φ ∘ u) := by
  rw [IsEtaleCoordinates, Function.comp_def, ← comp_aeval]
  exact RingHom.Etale.comp hu hφ

theorem restrictScalars (A₀ : Type*) [CommRing A₀] [Algebra A₀ A] [Algebra A₀ S]
    [IsScalarTower A₀ A S] [Etale A₀ A] : IsEtaleCoordinates A₀ u := by
  let : Algebra (MvPolynomial ι A₀) (MvPolynomial ι A) := algebraMvPolynomial
  have etale : (algebraMap (MvPolynomial ι A₀) (MvPolynomial ι A)).Etale :=
    RingHom.etale_algebraMap.2 (.of_equiv (IsPushout.equiv A₀ (MvPolynomial ι A₀) A _))
  have factors :
      (aeval (R := A₀) u).toRingHom = (aeval (R := A) u).toRingHom.comp (algebraMap _ _) :=
    RingHom.ext fun p ↦ (aeval_map_algebraMap A u p).symm
  rw [IsEtaleCoordinates, factors]
  exact etale.comp hu

theorem smooth [Finite ι] : Smooth A S := by
  algebraize [(aeval (R := A) u).toRingHom]
  have : Etale (MvPolynomial ι A) S := hu
  exact .comp A (MvPolynomial ι A) S

theorem isStandardSmoothOfRelativeDimension [Finite ι] :
    IsStandardSmoothOfRelativeDimension (Nat.card ι) A S := by
  algebraize [(aeval (R := A) u).toRingHom]
  have := (Etale.iff_isStandardSmoothOfRelativeDimension_zero (R := MvPolynomial ι A) (S := S)).1 hu
  have : IsStandardSmoothOfRelativeDimension (Nat.card ι) A (MvPolynomial ι A) := by
    classical
    let P : SubmersivePresentation A (MvPolynomial ι A) ι Empty :=
      { toGenerators := .mvPolynomial A ι
        relation := Empty.elim
        span_range_relation_eq_ker := by
          rw [Set.range_eq_empty, Ideal.span_empty, Generators.ker_mvPolynomial]
        map := Empty.elim
        map_inj := fun x ↦ x.elim
        jacobian_isUnit := by
          rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty, map_one]
          exact isUnit_one }
    exact P.isStandardSmoothOfRelativeDimension (by simp [Presentation.dimension])
  simpa using IsStandardSmoothOfRelativeDimension.trans (Nat.card ι) 0 A (MvPolynomial ι A) S

theorem isTranscendenceBasis [IsDomain A] [IsDomain S] : IsTranscendenceBasis A u := by
  algebraize [(aeval (R := A) u).toRingHom]
  have : Etale (MvPolynomial ι A) S := hu
  have := isAlgebraic_of_formallyUnramified (MvPolynomial ι A) S
  have coord_eq : algebraMap (MvPolynomial ι A) S ∘ X = u := funext (aeval_X u)
  exact coord_eq ▸ (IsTranscendenceBasis.mvPolynomial ι A).algebraMap_comp

theorem exists_basis :
    ∃ b : Module.Basis ι S Ω[S⁄A], ∀ i, b i = KaehlerDifferential.D A S (u i) := by
  algebraize [(aeval (R := A) u).toRingHom]
  have : Etale (MvPolynomial ι A) S := hu
  refine ⟨((KaehlerDifferential.mvPolynomialBasis A ι).baseChange S).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (MvPolynomial ι A) S), fun i ↦ ?_⟩
  simp [RingHom.algebraMap_toAlgebra]

def basis : Module.Basis ι S Ω[S⁄A] := hu.exists_basis.choose

theorem basis_apply (i : ι) : hu.basis i = KaehlerDifferential.D A S (u i) :=
  hu.exists_basis.choose_spec i

open scoped _root_.TensorProduct in
theorem baseChange [Finite ι] (A' : Type*) [CommRing A'] [Algebra A A'] :
    IsEtaleCoordinates A' ((TensorProduct.includeRight : S →ₐ[A] A' ⊗[A] S) ∘ u) := by
  have := hu.smooth
  let := TensorProduct.rightAlgebra (R := A) (A := A') (B := S)
  refine isEtaleCoordinates_of_basis ((hu.basis.baseChange _).map
    (KaehlerDifferential.tensorKaehlerEquiv A A' S (A' ⊗[A] S))) fun i ↦ ?_
  simp [basis_apply, RingHom.algebraMap_toAlgebra]

section Zero

variable {π : S →ₐ[A] T} (surjective : Function.Surjective π)
include surjective

theorem of_surjective {κ : Type*} {e : κ → ι} (he : Function.Injective e)
    (ker_eq : RingHom.ker π = Ideal.span (u '' (Set.range e)ᶜ)) :
      IsEtaleCoordinates A (π ∘ u ∘ e) := by
  obtain ⟨ψ, etale, ψ_apply⟩ := AlgHom.exists_etale_of_surjective hu
    (Function.LeftInverse.surjective (killCompl_rename_app he)) surjective
    (by simp [ker_eq, ker_killCompl, Ideal.map_span, Set.image_image])
  have ψ_X (j : κ) : ψ (X j) = π (u (e j)) := by simpa [killCompl] using ψ_apply (X (e j))
  rwa [aeval_unique ψ, Function.comp_def, funext ψ_X] at etale

theorem etale_of_surjective (ker_eq : RingHom.ker π = Ideal.span (Set.range u)) : Etale A T := by
  have none := hu.of_surjective surjective (Function.injective_of_subsingleton Empty.elim)
    (by simpa [Set.range_eq_empty])
  rw [← RingHom.etale_algebraMap, ← (aeval (π ∘ u ∘ Empty.elim)).comp_algebraMap]
  exact .comp (.of_bijective (isEmptyAlgEquiv A Empty).symm.bijective) none

end Zero

variable {M : Type*} [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower A S M]

theorem derivation_ext {D D' : Derivation A S M} (h : ∀ i, D (u i) = D' (u i)) : D = D' :=
  (KaehlerDifferential.linearMapEquivDerivation A S).symm.injective <|
    hu.basis.ext fun i ↦ by simpa [basis_apply] using h i

theorem exists_derivation (c : ι → M) : ∃ D : Derivation A S M, ∀ i, D (u i) = c i :=
  ⟨(hu.basis.constr S c).compDer (KaehlerDifferential.D A S), fun i ↦ by simp [← hu.basis_apply]⟩

def pderiv (i : ι) : Derivation A S S := (hu.basis.coord i).compDer (KaehlerDifferential.D A S)

@[simp] theorem pderiv_coord [DecidableEq ι] (i j : ι) :
    hu.pderiv i (u j) = Pi.single (M := fun _ ↦ S) i 1 j := by
  simp [pderiv, ← hu.basis_apply, Finsupp.single_apply, Pi.single_apply]

omit hu in
theorem pderiv_mvPolynomial (hX : IsEtaleCoordinates A (X : ι → MvPolynomial ι A)) (i : ι)
    (p : MvPolynomial ι A) : hX.pderiv i p = p.pderiv i := by
  classical
  exact Derivation.congr_fun (MvPolynomial.derivation_ext fun j ↦ by simp) p

variable [Fintype ι]

theorem derivation_apply (D : Derivation A S M) (s : S) : D s = ∑ i, hu.pderiv i s • D (u i) := by
  rw [← D.liftKaehlerDifferential_comp_D, ← hu.basis.sum_repr (KaehlerDifferential.D A S s)]
  simp [pderiv, basis_apply]

variable {N : Type*} [AddCommGroup N] [Module A N] [Module T N]
    [IsScalarTower A T N] (φ : S →ₐ[A] T)

theorem apply_algHom (D : Derivation A T N) (s : S) :
    D (φ s) = ∑ i, φ (hu.pderiv i s) • D (φ (u i)) := by
  algebraize [φ.toRingHom]
  have chain := hu.derivation_apply ((KaehlerDifferential.D A T).compAlgebraMap S) s
  simpa [← algebraMap_smul T] using! congr(D.liftKaehlerDifferential $chain)

variable {φ} in
theorem pderiv_algHom {A' : Type*} [CommRing A'] [Algebra A A'] [Algebra A' T]
    [IsScalarTower A A' T] (hφ : IsEtaleCoordinates A' (φ ∘ u)) (i : ι) (s : S) :
    hφ.pderiv i (φ s) = φ (hu.pderiv i s) := by
  classical
  have on_coord (j) : hφ.pderiv i (φ (u j)) = _ := hφ.pderiv_coord i j
  simpa [on_coord, Pi.single_apply] using hu.apply_algHom φ ((hφ.pderiv i).restrictScalars A) s

variable [DecidableEq ι]

def jacobian (y : ι → S) : S := (Matrix.of fun i j ↦ hu.pderiv j (y i)).det

theorem jacobian_eq_det (y : ι → S) :
    hu.jacobian y = hu.basis.det (KaehlerDifferential.D A S ∘ y) :=
  (Matrix.det_transpose _).symm.trans (hu.basis.det_apply _).symm

theorem jacobian_update_coord (i : ι) (s : S) :
    hu.jacobian (Function.update u i s) = hu.pderiv i s := by
  have coe : KaehlerDifferential.D A S ∘ u = hu.basis := funext fun j ↦ (hu.basis_apply j).symm
  rw [jacobian_eq_det, Function.comp_update, coe, hu.basis.det_update, hu.basis.det_self, one_mul]
  rfl

theorem jacobian_smul (D : Derivation A T N) (y : ι → S) (s : S) :
    φ (hu.jacobian y) • D (φ s) = ∑ i, φ (hu.jacobian (Function.update y i s)) • D (φ (y i)) := by
  let d := KaehlerDifferential.D A S
  have cramer : hu.jacobian y • d s = ∑ i, hu.jacobian (Function.update y i s) • d (y i) := by
    simpa only [jacobian_eq_det, Function.comp_update] using! hu.basis.det_smul_eq_sum (d ∘ y) (d s)
  algebraize [φ.toRingHom]
  simpa [d, ← algebraMap_smul T] using!
    congr(D.liftKaehlerDifferential (KaehlerDifferential.map A A S T $cramer))

variable {φ}

theorem formallyUnramified_of_isUnit_jacobian (hφ : φ.toRingHom.FormallyUnramified)
    (hy : ∀ i, φ (y i) = 0) (unit : IsUnit (φ (hu.jacobian y))) : FormallyUnramified A T := by
  algebraize [φ.toRingHom]
  refine .of_derivation_eq_zero (FormallyUnramified.derivation_eq_zero S fun s ↦ ?_)
  simpa [hy, unit.smul_eq_zero] using! hu.jacobian_smul φ (KaehlerDifferential.D A T) y s

theorem jacobian_algHom {A' : Type*} [CommRing A'] [Algebra A A'] [Algebra A' T]
    [IsScalarTower A A' T] (hφ : IsEtaleCoordinates A' (φ ∘ u)) (y : ι → S) :
    hφ.jacobian (φ ∘ y) = φ (hu.jacobian y) := by
  rw [jacobian, jacobian, AlgHom.map_det]
  congr 1
  ext i j
  exact hu.pderiv_algHom hφ j (y i)

def hessian (g : S) : S := hu.jacobian fun i ↦ hu.pderiv i g

theorem hessian_algHom {A' : Type*} [CommRing A'] [Algebra A A'] [Algebra A' T]
    [IsScalarTower A A' T]
    (hφ : IsEtaleCoordinates A' (φ ∘ u)) (g : S) : hφ.hessian (φ g) = φ (hu.hessian g) :=
  (congrArg _ (funext (hu.pderiv_algHom hφ · g))).trans (hu.jacobian_algHom hφ _)

theorem of_isUnit_jacobian (hy : IsUnit (hu.jacobian y)) : IsEtaleCoordinates A y := by
  have := hu.smooth
  obtain ⟨independent, spans⟩ := hu.basis.is_basis_iff_det.2 (by rwa [← jacobian_eq_det])
  exact isEtaleCoordinates_of_basis (.mk independent spans.ge) (by simp)

theorem localizationAway_jacobian (y : ι → S) :
    IsEtaleCoordinates A fun i ↦ algebraMap S (Localization.Away (hu.jacobian y)) (y i) := by
  let φ := IsScalarTower.toAlgHom A S (Localization.Away (hu.jacobian y))
  have hφ : φ.toRingHom.Etale :=
    RingHom.etale_algebraMap.2 (Etale.of_isLocalizationAway (hu.jacobian y))
  refine (hu.map hφ).of_isUnit_jacobian (y := φ ∘ y) ?_
  rw [hu.jacobian_algHom]
  exact IsLocalization.Away.algebraMap_isUnit _

end IsEtaleCoordinates

end Algebra

theorem Algebra.IsSmoothAt.exists_isEtaleCoordinates (A : Type*) {S : Type*}
    [CommRing A] [CommRing S]
    [Algebra A S] [FinitePresentation A S] (p : Ideal S) [p.IsPrime] [IsSmoothAt A p] :
    ∃ r ∉ p, ∃ (n : ℕ) (u : Fin n → Localization.Away r), IsEtaleCoordinates A u := by
  obtain ⟨r, hr, n, _, _, _⟩ := exists_isStandardEtale_mvPolynomial (R := A) (p := p)
  exact ⟨r, hr, n, _, isEtaleCoordinates_X.map (φ := IsScalarTower.toAlgHom ..)
    (RingHom.etale_algebraMap.2 inferInstance)⟩
