import Mathlib
import Gln.ForMathlib.Compatibility.Declarations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DimensionTheory.KrullHeightDimensionFormula
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Dimension.KrullDimensionTranscendenceDegree
section
namespace FermatProofs.S_IsIntegralClosure_finite_of_finiteType

set_option autoImplicit false

open Polynomial

namespace IsIntegralClosure
p2m_export "IsIntegralClosure" "equiv finite"
namespace FiniteOfFiniteType
p2m_open "IsIntegralClosure"

theorem finite_of_comp_finite_of_injective {R B T : Type*} [CommRing R] [CommRing B]
    [CommRing T] [IsNoetherianRing R] (φ : R →+* B) (g : B →+* T)
    (hg : Function.Injective g) (h : (g.comp φ).Finite) : φ.Finite := by
  letI : Algebra R B := φ.toAlgebra
  letI : Algebra R T := (g.comp φ).toAlgebra
  haveI : Module.Finite R T := h
  let g' : B →ₗ[R] T :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun r b => by
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, RingHom.coe_comp,
          Function.comp_apply, RingHom.id_apply] }
  exact Module.Finite.of_injective g' hg

theorem finite_integralClosure_of_factor
    {R A L R' F' Ω : Type*} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] [Field L] [Algebra A L] [Algebra R L] [IsScalarTower R A L]
    [CommRing R'] [IsDomain R'] [IsIntegrallyClosed R'] [IsNoetherianRing R']
    [Field F'] [Algebra R' F'] [IsFractionRing R' F'] [Field Ω] [Algebra F' Ω] [Algebra R' Ω]
    [IsScalarTower R' F' Ω] (L' : IntermediateField F' Ω) [FiniteDimensional F' L']
    [Algebra.IsSeparable F' L'] (σ : R →+* R') (hσ : σ.Finite) (ι : L →+* Ω)
    (hι : ∀ x, ι x ∈ L') (hcomm : (algebraMap R' Ω).comp σ = ι.comp (algebraMap R L)) :
    Module.Finite A (integralClosure A L) := by
  classical
  letI : Algebra R' (integralClosure R' L') := (integralClosure R' L').algebra
  haveI : IsScalarTower R' (integralClosure R' L') L' :=
    IsScalarTower.subalgebra' R' L' L' (integralClosure R' L')
  have hC' : Module.Finite R' (integralClosure R' L') :=
    IsIntegralClosure.finite R' F' L' (integralClosure R' L')
  have hψ : ((algebraMap R' (integralClosure R' L')).comp σ).Finite :=
    RingHom.Finite.comp (RingHom.finite_algebraMap.mpr hC') hσ
  set C := integralClosure A L with hCdef
  have hint : ∀ c : C, IsIntegral R' (⟨ι (c : L), hι c⟩ : L') := by
    intro c
    obtain ⟨P, hPm, hPc⟩ := isIntegral_trans (R := R) (c : L) c.2
    have h2 : IsIntegral R' (ι (c : L)) := by
      refine ⟨P.map σ, hPm.map σ, ?_⟩
      rw [eval₂_map, hcomm, ← hom_eval₂, hPc, map_zero]
    have h3 : ((IntermediateField.val L').restrictScalars R') ⟨ι (c : L), hι c⟩ = ι (c : L) := rfl
    rw [← h3] at h2
    exact (isIntegral_algHom_iff _ Subtype.val_injective).mp h2
  let gC : C →+* integralClosure R' L' :=
    { toFun := fun c => ⟨⟨ι (c : L), hι c⟩, hint c⟩
      map_one' := by
        apply Subtype.ext; apply Subtype.ext
        change ι ((1 : C) : L) = 1
        rw [OneMemClass.coe_one, map_one]
      map_mul' := fun a b => by
        apply Subtype.ext; apply Subtype.ext
        change ι ((a * b : C) : L) = ι (a : L) * ι (b : L)
        rw [MulMemClass.coe_mul, map_mul]
      map_zero' := by
        apply Subtype.ext; apply Subtype.ext
        change ι ((0 : C) : L) = 0
        rw [ZeroMemClass.coe_zero, map_zero]
      map_add' := fun a b => by
        apply Subtype.ext; apply Subtype.ext
        change ι ((a + b : C) : L) = ι (a : L) + ι (b : L)
        rw [AddMemClass.coe_add, map_add] }
  have hgC : Function.Injective gC := by
    intro a b hab
    have h1 : ι (a : L) = ι (b : L) :=
      congrArg (fun z : integralClosure R' L' => ((z : L') : Ω)) hab
    exact Subtype.ext (ι.injective h1)
  set φ : R →+* C := (algebraMap A C).comp (algebraMap R A) with hφdef
  have hcomp : gC.comp φ = (algebraMap R' (integralClosure R' L')).comp σ := by
    refine RingHom.ext fun r => ?_
    apply Subtype.ext; apply Subtype.ext
    change ι (algebraMap A L (algebraMap R A r)) = algebraMap R' Ω (σ r)
    rw [← IsScalarTower.algebraMap_apply R A L]
    exact (congrArg (fun f : R →+* Ω => f r) hcomm).symm
  have hφ : φ.Finite := finite_of_comp_finite_of_injective φ gC hgC (hcomp ▸ hψ)
  have hAC : (algebraMap A C).Finite := RingHom.Finite.of_comp_finite hφ
  exact RingHom.finite_algebraMap.mp hAC

theorem exists_twist {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (p n : ℕ) [ExpChar k p]
    [ExpChar Ω p] [PerfectRing Ω p] {d : ℕ} (η : MvPolynomial (Fin d) k →+* Ω)
    (hη : Function.Injective η) (hηC : η.comp MvPolynomial.C = algebraMap k Ω)
    (CO : Finset k) :
    ∃ (k' : IntermediateField k Ω) (_ : FiniteDimensional k k')
      (θ : MvPolynomial (Fin d) k' →ₐ[k'] Ω)
      (σ : MvPolynomial (Fin d) k →+* MvPolynomial (Fin d) k'),
      Function.Injective θ ∧ σ.Finite ∧ θ.toRingHom.comp σ = η ∧
      ∀ f : MvPolynomial (Fin d) k, (∀ mo ∈ f.support, MvPolynomial.coeff mo f ∈ CO) →
        (iterateFrobeniusEquiv Ω p n).symm (η f) ∈ θ.range := by
  classical
  set R := MvPolynomial (Fin d) k with hRdef
  haveI : ExpChar R p := inferInstance
  have hηC' : ∀ a : k, η (MvPolynomial.C a) = algebraMap k Ω a := fun a =>
    congrArg (fun f : k →+* Ω => f a) hηC
  let Φ : Ω ≃+* Ω := iterateFrobeniusEquiv Ω p n
  have hΦ : ∀ x : Ω, Φ x = x ^ p ^ n := fun x => iterateFrobeniusEquiv_def Ω p n x
  have hΦsymm : ∀ x : Ω, (Φ.symm x) ^ p ^ n = x := fun x => by
    rw [← hΦ, RingEquiv.apply_symm_apply]

  set T : Set Ω := (fun a : k => Φ.symm (algebraMap k Ω a)) '' (CO : Set k) with hTdef
  haveI : Finite T := (CO.finite_toSet.image _).to_subtype
  set k' : IntermediateField k Ω := IntermediateField.adjoin k T with hk'def
  have hTint : ∀ x ∈ T, IsIntegral k x := by
    rintro _ ⟨a, -, rfl⟩
    exact IsIntegral.of_pow (pow_pos (expChar_pos Ω p) n)
      (by rw [hΦsymm]; exact isIntegral_algebraMap)
  haveI hk'fd : FiniteDimensional k k' := IntermediateField.finiteDimensional_adjoin hTint

  have hΦadj : ∀ x : Ω, x ∈ Algebra.adjoin k T → Φ x ∈ (algebraMap k Ω).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, -, rfl⟩ := hy
      exact ⟨a, (RingEquiv.apply_symm_apply Φ _).symm⟩
    | algebraMap a => exact ⟨a ^ p ^ n, by rw [hΦ, map_pow]⟩
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  have hΦk' : ∀ x : k', ∃ a : k, algebraMap k Ω a = Φ (x : Ω) := by
    intro x
    have hx : (x : Ω) ∈ Algebra.adjoin k T := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun y hy => (hTint y hy).isAlgebraic)]
      exact x.2
    exact RingHom.mem_range.mp (hΦadj _ hx)
  choose ρf hρf using hΦk'
  have hinjk : Function.Injective (algebraMap k Ω) := (algebraMap k Ω).injective
  let ρ : k' →+* k :=
    { toFun := ρf
      map_one' := hinjk (by
        rw [hρf, map_one]; change Φ ((1 : k') : Ω) = 1
        rw [OneMemClass.coe_one, map_one])
      map_mul' := fun x y => hinjk (by
        rw [hρf, map_mul, hρf, hρf]; change Φ ((x * y : k') : Ω) = _
        rw [MulMemClass.coe_mul, map_mul])
      map_zero' := hinjk (by
        rw [hρf, map_zero]; change Φ ((0 : k') : Ω) = 0
        rw [ZeroMemClass.coe_zero, map_zero])
      map_add' := fun x y => hinjk (by
        rw [hρf, map_add, hρf, hρf]; change Φ ((x + y : k') : Ω) = _
        rw [AddMemClass.coe_add, map_add]) }
  have hρ : ∀ x : k', algebraMap k Ω (ρ x) = (x : Ω) ^ p ^ n := fun x => by
    change algebraMap k Ω (ρf x) = _
    rw [hρf, hΦ]
  haveI : ExpChar k' p := expChar_of_injective_ringHom (algebraMap k k').injective p
  have hρ' : ∀ x : k', algebraMap k k' (ρ x) = x ^ p ^ n := by
    intro x
    apply (algebraMap k' Ω).injective
    rw [← IsScalarTower.algebraMap_apply, hρ, map_pow]
    rfl

  set R' := MvPolynomial (Fin d) k' with hR'def
  haveI : ExpChar R' p := inferInstance
  let θ : R' →ₐ[k'] Ω := MvPolynomial.aeval fun i => Φ.symm (η (MvPolynomial.X i))
  have hθC : ∀ x : k', θ (MvPolynomial.C x) = (x : Ω) := fun x => by
    change θ (algebraMap k' R' x) = _
    rw [θ.commutes]; rfl
  have hθX : ∀ i, θ (MvPolynomial.X i) = Φ.symm (η (MvPolynomial.X i)) := fun i =>
    MvPolynomial.aeval_X _ i

  have hΦθ : Φ.toRingHom.comp θ.toRingHom = η.comp (MvPolynomial.map ρ) := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · change Φ (θ (MvPolynomial.C x)) = η (MvPolynomial.map ρ (MvPolynomial.C x))
      rw [hθC, MvPolynomial.map_C, hΦ, ← hρ, hηC']
    · change Φ (θ (MvPolynomial.X i)) = η (MvPolynomial.map ρ (MvPolynomial.X i))
      rw [hθX, MvPolynomial.map_X, RingEquiv.apply_symm_apply]
  have hθinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have h1 : η (MvPolynomial.map ρ P) = 0 := by
      have := congrArg (fun f : R' →+* Ω => f P) hΦθ
      simp only [RingHom.coe_comp, Function.comp_apply] at this
      rw [← this]
      change Φ (θ P) = 0
      rw [hP, map_zero]
    have h2 : MvPolynomial.map ρ P = 0 := hη (by rw [h1, map_zero])
    exact MvPolynomial.map_injective ρ ρ.injective (by rw [h2, map_zero])

  let σ : R →+* R' :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k k')) fun i => MvPolynomial.X i ^ p ^ n
  have hσC : ∀ a : k, σ (MvPolynomial.C a) = MvPolynomial.C (algebraMap k k' a) := fun a => by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.C a) = _
    rw [MvPolynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply]
  have hσX : ∀ i, σ (MvPolynomial.X i) = MvPolynomial.X i ^ p ^ n := fun i => by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.X i) = _
    rw [MvPolynomial.eval₂_X]
  have hθσ : θ.toRingHom.comp σ = η := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · change θ (σ (MvPolynomial.C a)) = η (MvPolynomial.C a)
      rw [hσC, hθC, hηC']
      rfl
    · change θ (σ (MvPolynomial.X i)) = η (MvPolynomial.X i)
      rw [hσX, map_pow, hθX, hΦsymm]
  have hσρ : ∀ P : R', σ (MvPolynomial.map ρ P) = P ^ p ^ n := by
    intro P
    have : σ.comp (MvPolynomial.map ρ) = iterateFrobenius R' p n := by
      refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
      · change σ (MvPolynomial.map ρ (MvPolynomial.C x)) = (MvPolynomial.C x) ^ p ^ n
        rw [MvPolynomial.map_C, hσC, hρ', MvPolynomial.C_pow]
      · change σ (MvPolynomial.map ρ (MvPolynomial.X i)) = (MvPolynomial.X i) ^ p ^ n
        rw [MvPolynomial.map_X, hσX]
    have h := congrArg (fun f : R' →+* R' => f P) this
    simpa only [RingHom.coe_comp, Function.comp_apply, iterateFrobenius_def] using h

  have hσfin : σ.Finite := by
    have hFT : σ.FiniteType := by
      have hcomp : σ.comp (algebraMap k R) = algebraMap k R' := by
        refine RingHom.ext fun a => ?_
        change σ (MvPolynomial.C a) = MvPolynomial.C (algebraMap k k' a)
        exact hσC a
      haveI : Algebra.FiniteType k k' := inferInstance
      haveI : Algebra.FiniteType k R' :=
        Algebra.FiniteType.trans (S := k') inferInstance inferInstance
      have h1 : (algebraMap k R').FiniteType := RingHom.finiteType_algebraMap.mpr ‹_›
      rw [← hcomp] at h1
      exact h1.of_comp_finiteType
    have hI : σ.IsIntegral := by
      intro P
      refine ⟨X ^ (p ^ n) - Polynomial.C (MvPolynomial.map ρ P),
        monic_X_pow_sub_C _ (pow_ne_zero n (expChar_pos R p).ne'), ?_⟩
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, hσρ, sub_self]
    exact hI.to_finite hFT

  have hcoef : ∀ f : R, (∀ mo ∈ f.support, MvPolynomial.coeff mo f ∈ CO) →
      Φ.symm (η f) ∈ θ.range := by
    intro f hf
    have h1 : η f = MvPolynomial.eval₂ (algebraMap k Ω) (fun i => η (MvPolynomial.X i)) f := by
      have : η = MvPolynomial.eval₂Hom (algebraMap k Ω) (fun i => η (MvPolynomial.X i)) := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
        · rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, hηC']
        · rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      exact congrArg (fun φ : R →+* Ω => φ f) this
    rw [h1, ← RingEquiv.coe_toRingHom Φ.symm, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_eq]
    refine Subalgebra.sum_mem _ fun mo hmo => Subalgebra.mul_mem _ ?_ ?_
    · have hc : MvPolynomial.coeff mo f ∈ CO := hf mo hmo
      have hT : Φ.symm (algebraMap k Ω (MvPolynomial.coeff mo f)) ∈ T := ⟨_, hc, rfl⟩
      have hk' : Φ.symm (algebraMap k Ω (MvPolynomial.coeff mo f)) ∈ k' :=
        IntermediateField.subset_adjoin k T hT
      refine (AlgHom.mem_range θ).mpr ⟨MvPolynomial.C ⟨_, hk'⟩, ?_⟩
      rw [hθC]
      rfl
    · refine Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ ?_ _
      exact (AlgHom.mem_range θ).mpr ⟨MvPolynomial.X i, by rw [hθX]; rfl⟩
  exact ⟨k', hk'fd, θ, σ, hθinj, hσfin, hθσ, hcoef⟩

theorem isIntegrallyClosed_mvPolynomial (K : Type*) [Field K] (d : ℕ) :
    IsIntegrallyClosed (MvPolynomial (Fin d) K) := inferInstance

theorem isNoetherianRing_mvPolynomial (K : Type*) [Field K] (d : ℕ) :
    IsNoetherianRing (MvPolynomial (Fin d) K) := inferInstance

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 480000 in

theorem finite_integralClosure (k A K L : Type*) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] :
    Module.Finite A (integralClosure A L) := by
  classical

  obtain ⟨p, hp⟩ := ExpChar.exists k
  haveI := hp
  have hkA : Function.Injective (algebraMap k A) := (algebraMap k A).injective
  haveI : ExpChar A p := expChar_of_injective_ringHom hkA p
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  haveI : ExpChar L p := expChar_of_injective_ringHom hAL p
  letI : Algebra k L := ((algebraMap A L).comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  obtain ⟨d, g, hg, hgfin⟩ := exists_finite_inj_algHom_of_fg k A
  letI : Algebra (MvPolynomial (Fin d) k) A := g.toRingHom.toAlgebra
  haveI : Module.Finite (MvPolynomial (Fin d) k) A := hgfin
  set R := MvPolynomial (Fin d) k with hRdef
  have hRA : Function.Injective (algebraMap R A) := hg
  haveI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  letI : Algebra R K := ((algebraMap A K).comp (algebraMap R A)).toAlgebra
  haveI : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra R L := ((algebraMap A L).comp (algebraMap R A)).toAlgebra
  haveI : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (fun r => by
    change algebraMap A L (algebraMap R A r) = algebraMap K L (algebraMap A K (algebraMap R A r))
    exact IsScalarTower.algebraMap_apply A K L _)
  haveI : IsScalarTower k R L := IsScalarTower.of_algebraMap_eq (fun c => by
    change algebraMap A L (algebraMap k A c) = algebraMap A L (algebraMap R A (algebraMap k R c))
    rw [← IsScalarTower.algebraMap_apply k R A])
  have hRK : Function.Injective (algebraMap R K) := (IsFractionRing.injective A K).comp hRA
  have hRL : Function.Injective (algebraMap R L) := hAL.comp hRA
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hRA
  haveI : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hRK
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hRL
  haveI : ExpChar R p := inferInstance
  haveI : IsNoetherianRing R := inferInstance

  letI : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  haveI : IsScalarTower R (FractionRing R) K := FractionRing.isScalarTower_liftAlgebra R K
  letI : Algebra (FractionRing R) L :=
    ((algebraMap K L).comp (algebraMap (FractionRing R) K)).toAlgebra
  haveI : IsScalarTower (FractionRing R) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower R (FractionRing R) L := IsScalarTower.of_algebraMap_eq (fun r => by
    change algebraMap R L r = algebraMap K L (algebraMap (FractionRing R) K (algebraMap R _ r))
    rw [← IsScalarTower.algebraMap_apply R (FractionRing R) K,
      ← IsScalarTower.algebraMap_apply R K L])
  set F := FractionRing R with hFdef
  haveI : ExpChar F p := expChar_of_injective_ringHom (IsFractionRing.injective R F) p
  haveI : Algebra.IsAlgebraic R A := Algebra.IsIntegral.isAlgebraic
  haveI : Module.Finite F K := Module.Finite.of_isLocalization R A (nonZeroDivisors R)
  haveI : Module.Finite F L := Module.Finite.trans K L

  set Ls : IntermediateField F L := separableClosure F L with hLsdef
  haveI : ExpChar Ls p := expChar_of_injective_ringHom (algebraMap F Ls).injective p
  haveI : IsPurelyInseparable Ls L := separableClosure.isPurelyInseparable F L
  set n := IsPurelyInseparable.exponent Ls L with hndef
  have hpow : ∀ x : L, x ^ p ^ n ∈ Ls := fun x => by
    obtain ⟨y, hy⟩ := IsPurelyInseparable.exponent_def' Ls (L := L) p x
    rw [← hy]; exact y.2
  set m := Module.finrank F L with hmdef
  let b : Module.Basis (Fin m) F L := Module.finBasis F L
  set S : Fin m → F[X] := fun j => minpoly F ((b j) ^ p ^ n) with hSdef
  have hSsep : ∀ j, (S j).Separable := fun j => mem_separableClosure_iff.mp (hpow (b j))
  have hSmonic : ∀ j, (S j).Monic := fun j =>
    minpoly.monic (Algebra.IsIntegral.isIntegral ((b j) ^ p ^ n))

  have hfrac : ∀ (j : Fin m) (i : ℕ), ∃ z : R × (nonZeroDivisors R),
      (S j).coeff i * algebraMap R F z.2 = algebraMap R F z.1 :=
    fun j i => IsLocalization.surj (nonZeroDivisors R) ((S j).coeff i)
  choose nd hnd using hfrac

  set CO : Finset k := (Finset.univ : Finset (Fin m)).biUnion fun j =>
    (Finset.range ((S j).natDegree + 1)).biUnion fun i =>
      ((nd j i).1).coeffs ∪ ((nd j i).2 : R).coeffs with hCOdef
  have hCOnum : ∀ (j : Fin m) (i : ℕ), i ≤ (S j).natDegree →
      ∀ mo ∈ ((nd j i).1).support, MvPolynomial.coeff mo (nd j i).1 ∈ CO := by
    intro j i hi mo hmo
    rw [hCOdef, Finset.mem_biUnion]
    refine ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact Finset.mem_union_left _ (MvPolynomial.mem_coeffs_iff.mpr ⟨mo, hmo, rfl⟩)
  have hCOden : ∀ (j : Fin m) (i : ℕ), i ≤ (S j).natDegree →
      ∀ mo ∈ ((nd j i).2 : R).support, MvPolynomial.coeff mo ((nd j i).2 : R) ∈ CO := by
    intro j i hi mo hmo
    rw [hCOdef, Finset.mem_biUnion]
    refine ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact Finset.mem_union_right _ (MvPolynomial.mem_coeffs_iff.mpr ⟨mo, hmo, rfl⟩)

  let Ω := AlgebraicClosure L
  haveI : ExpChar Ω p := expChar_of_injective_ringHom (algebraMap L Ω).injective p
  let Φ : Ω ≃+* Ω := iterateFrobeniusEquiv Ω p n
  have hΦ : ∀ x : Ω, Φ x = x ^ p ^ n := fun x => iterateFrobeniusEquiv_def Ω p n x
  have hRΩ : algebraMap R Ω = (algebraMap L Ω).comp (algebraMap R L) :=
    IsScalarTower.algebraMap_eq R L Ω
  have hηinj : Function.Injective (algebraMap R Ω) := by
    rw [hRΩ]; exact (algebraMap L Ω).injective.comp hRL
  haveI : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective R Ω).mpr hηinj
  have hηC : (algebraMap R Ω).comp MvPolynomial.C = algebraMap k Ω := by
    refine RingHom.ext fun a => ?_
    change algebraMap R Ω (algebraMap k R a) = algebraMap k Ω a
    rw [← IsScalarTower.algebraMap_apply]
  obtain ⟨k', hk'fd, θ, σ, hθinj, hσfin, hθσ, hcoef⟩ :=
    exists_twist (k := k) (Ω := Ω) p n (algebraMap R Ω) hηinj hηC CO
  have hθσ' : ∀ r : R, θ (σ r) = algebraMap R Ω r := fun r =>
    congrArg (fun f : R →+* Ω => f r) hθσ

  set R' := MvPolynomial (Fin d) k' with hR'def
  haveI : IsNoetherianRing R' := isNoetherianRing_mvPolynomial k' d
  haveI : IsIntegrallyClosed R' := isIntegrallyClosed_mvPolynomial k' d
  letI : Algebra R' Ω := θ.toRingHom.toAlgebra
  have hR'Ω : ∀ P : R', algebraMap R' Ω P = θ P := fun _ => rfl
  haveI : FaithfulSMul R' Ω := (faithfulSMul_iff_algebraMap_injective R' Ω).mpr hθinj
  letI : Algebra (FractionRing R') Ω := FractionRing.liftAlgebra R' Ω
  haveI : IsScalarTower R' (FractionRing R') Ω := FractionRing.isScalarTower_liftAlgebra R' Ω
  set F' := FractionRing R' with hF'def
  have hθrange : ∀ x : Ω, x ∈ θ.range → x ∈ (algebraMap F' Ω).fieldRange := by
    rintro _ ⟨P, rfl⟩
    refine ⟨algebraMap R' F' P, ?_⟩
    rw [← IsScalarTower.algebraMap_apply]
    rfl

  have hlift : ∀ j : Fin m, ∃ Q : F'[X],
      Q.map (algebraMap F' Ω) = ((S j).map (algebraMap F Ω)).map Φ.symm.toRingHom := by
    intro j
    rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    by_cases hci : (S j).coeff i = 0
    · rw [hci, map_zero, map_zero]; exact ⟨0, map_zero _⟩
    have hi : i ≤ (S j).natDegree := Polynomial.le_natDegree_of_ne_zero hci
    have hden : algebraMap R Ω ((nd j i).2 : R) ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero ((nd j i).2).2 (hηinj (by rw [h0, map_zero]))
    have hc : algebraMap F Ω ((S j).coeff i) =
        algebraMap R Ω (nd j i).1 / algebraMap R Ω ((nd j i).2 : R) := by
      rw [eq_div_iff hden, IsScalarTower.algebraMap_apply R F Ω, IsScalarTower.algebraMap_apply R F Ω,
        ← map_mul, hnd]
    change Φ.symm (algebraMap F Ω ((S j).coeff i)) ∈ Set.range (algebraMap F' Ω)
    rw [hc, map_div₀]
    exact (algebraMap F' Ω).fieldRange.div_mem (hθrange _ (hcoef _ (hCOnum j i hi)))
      (hθrange _ (hcoef _ (hCOden j i hi)))
  choose Q hQ using hlift
  have hbroot : ∀ j, Polynomial.aeval (algebraMap L Ω (b j)) (Q j) = 0 := by
    intro j
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQ, Polynomial.eval_map]
    have h1 : algebraMap L Ω (b j) = Φ.symm.toRingHom (Φ (algebraMap L Ω (b j))) :=
      (RingEquiv.symm_apply_apply Φ _).symm
    rw [h1, Polynomial.eval₂_at_apply, Polynomial.eval_map, hΦ, ← map_pow,
      IsScalarTower.algebraMap_eq F L Ω, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
      minpoly.aeval, map_zero, map_zero]
  have hQne : ∀ j, Q j ≠ 0 := by
    intro j hQ0
    have := hQ j
    rw [hQ0, Polynomial.map_zero] at this
    exact (Polynomial.map_ne_zero (Polynomial.map_ne_zero (hSmonic j).ne_zero)) this.symm
  have hQsep : ∀ j, (Q j).Separable := by
    intro j
    rw [← Polynomial.separable_map (algebraMap F' Ω), hQ, Polynomial.separable_map,
      Polynomial.separable_map]
    exact hSsep j
  have hbint : ∀ j, IsIntegral F' (algebraMap L Ω (b j)) := fun j => by
    have ha : IsAlgebraic F' (algebraMap L Ω (b j)) := ⟨Q j, hQne j, hbroot j⟩
    exact ha.isIntegral
  have hbsep : ∀ j, IsSeparable F' (algebraMap L Ω (b j)) := fun j =>
    (hQsep j).of_dvd (minpoly.dvd F' _ (hbroot j))
  set BΩ : Set Ω := Set.range fun j : Fin m => algebraMap L Ω (b j) with hBΩdef
  haveI : Finite BΩ := Set.finite_range _ |>.to_subtype
  set L' : IntermediateField F' Ω := IntermediateField.adjoin F' BΩ with hL'def
  haveI : FiniteDimensional F' L' := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨j, rfl⟩; exact hbint j)
  haveI : Algebra.IsSeparable F' L' :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable F' Ω).mpr
      (by rintro _ ⟨j, rfl⟩; exact hbsep j)

  have hFΩ : ∀ z : F, algebraMap F Ω z ∈ L' := by
    intro z
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← hθσ' a, ← hθσ' s, ← hR'Ω, ← hR'Ω, IsScalarTower.algebraMap_apply R' F' Ω,
      IsScalarTower.algebraMap_apply R' F' Ω]
    exact div_mem (L'.algebraMap_mem _) (L'.algebraMap_mem _)
  have hLΩ : ∀ x : L, algebraMap L Ω x ∈ L' := by
    intro x
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul_mem (hFΩ _) (IntermediateField.subset_adjoin F' BΩ ⟨j, rfl⟩)

  have hcomm : (algebraMap R' Ω).comp σ = (algebraMap L Ω).comp (algebraMap R L) := by
    rw [← hRΩ]
    exact hθσ
  exact finite_integralClosure_of_factor (R := R) (A := A) (L := L) (R' := R') (F' := F')
    (Ω := Ω) L' σ hσfin (algebraMap L Ω) hLΩ hcomm

end IsIntegralClosure.FiniteOfFiniteType

theorem solution
    (k A K L C : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    [CommRing C] [Algebra C L] [Algebra A C] [IsScalarTower A C L] [IsIntegralClosure C A L] :
    Module.Finite A C := by
  haveI := IsIntegralClosure.FiniteOfFiniteType.finite_integralClosure k A K L
  exact Module.Finite.equiv
    (IsIntegralClosure.equiv A (integralClosure A L) L C).toLinearEquiv
end S_IsIntegralClosure_finite_of_finiteType
end FermatProofs
end
section

set_option autoImplicit false

theorem IsIntegralClosure.finite_of_finiteType
    (k A K L C : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    [CommRing C] [Algebra C L] [Algebra A C] [IsScalarTower A C L] [IsIntegralClosure C A L] :
    Module.Finite A C := by p2m_exact_reverting @_root_.FermatProofs.S_IsIntegralClosure_finite_of_finiteType.solution
end
section
namespace FermatProofs.S_Algebra_IsIntegral_ringKrullDim_le_of_injective

set_option autoImplicit false

theorem solution
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R ≤ ringKrullDim S := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [ringKrullDim_eq_bot_of_subsingleton]; exact bot_le
  haveI : Nontrivial S := hinj.nontrivial

  have hbot : ∀ P : Ideal R, (⊥ : Ideal S).comap (algebraMap R S) ≤ P := by
    intro P x hx
    rw [Ideal.mem_comap, Ideal.mem_bot] at hx
    have : x = 0 := hinj (by rw [hx, map_zero])
    rw [this]; exact zero_mem _

  have key : ∀ n : ℕ, ∀ l : LTSeries (PrimeSpectrum R), l.length = n →
      ∃ l' : LTSeries (PrimeSpectrum S), l'.length = n ∧
        l'.last.asIdeal.comap (algebraMap R S) = l.last.asIdeal := by
    intro n
    induction n with
    | zero =>
      intro l hl
      obtain ⟨Q, -, hQ, hQc⟩ :=
        CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral l.last.asIdeal (⊥ : Ideal S) (hbot _)
      exact ⟨RelSeries.singleton _ ⟨Q, hQ⟩, rfl, by simpa using hQc⟩
    | succ n ih =>
      intro l hl
      have hne : l.length ≠ 0 := by omega
      obtain ⟨l'', hl'', hc⟩ := ih l.eraseLast (by simp [RelSeries.eraseLast_length, hl])
      have hrel : l.eraseLast.last < l.last := l.eraseLast_last_rel_last hne
      obtain ⟨Q, hQge, hQ, hQc⟩ :=
        CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral l.last.asIdeal l''.last.asIdeal
          (by rw [hc]; exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hrel.le)
      have hlt : l''.last < ⟨Q, hQ⟩ := by
        refine lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hQge) ?_
        intro heq
        have h1 : l''.last.asIdeal = Q := by rw [heq]
        have h2 : l.eraseLast.last.asIdeal = l.last.asIdeal := by rw [← hc, ← hQc, h1]
        exact (ne_of_lt hrel) (PrimeSpectrum.ext h2)
      refine ⟨l''.snoc ⟨Q, hQ⟩ hlt, by simp [RelSeries.snoc_length, hl''], ?_⟩
      simpa [RelSeries.last_snoc] using hQc
  rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
  refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
  obtain ⟨l', hl', -⟩ := key l.length l rfl
  exact le_iSup_of_le l' (by rw [hl'])
end S_Algebra_IsIntegral_ringKrullDim_le_of_injective
end FermatProofs
end
section

set_option autoImplicit false

theorem Algebra.IsIntegral.ringKrullDim_le_of_injective
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R ≤ ringKrullDim S := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_IsIntegral_ringKrullDim_le_of_injective.solution
end
section
namespace FermatProofs.S_ringKrullDim_le_of_ringHom_isIntegral

set_option autoImplicit false

universe u v

theorem solution
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : φ.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R := by
  letI : Algebra R S := φ.toAlgebra
  refine Order.krullDim_le_of_strictMono (fun P : PrimeSpectrum S => PrimeSpectrum.comap φ P) ?_
  intro P Q hPQ
  have hle : P.asIdeal ≤ Q.asIdeal := le_of_lt hPQ
  have hne : P.asIdeal ≠ Q.asIdeal := fun h => ne_of_lt hPQ (PrimeSpectrum.ext h)
  obtain ⟨x, hxQ, hxP⟩ : ∃ x ∈ Q.asIdeal, x ∉ P.asIdeal := by
    by_contra h
    exact hne (le_antisymm hle fun y hy => by_contra fun hy' => h ⟨y, hy, hy'⟩)
  change P.asIdeal.comap φ < Q.asIdeal.comap φ
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hxQ, hxP⟩ (hφ x)
end S_ringKrullDim_le_of_ringHom_isIntegral
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem ringKrullDim_le_of_ringHom_isIntegral
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : φ.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R := by p2m_exact_reverting @_root_.FermatProofs.S_ringKrullDim_le_of_ringHom_isIntegral.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.fromSpecStalk_app Scheme.Opens.ι_image_le Surjective Scheme.fromSpecStalk_closedPoint Spec.map_apply morphismRestrict_ι Scheme.Opens.range_ι Scheme.Hom iSup_affineOpens_eq_top IsAffineOpen.isoSpec_inv_ι morphismRestrictRestrict IsFinite IsZariskiLocalAtTarget LocallyOfFiniteType Spec StructureSheaf.toStalk IsIntegral Spec.map Scheme Scheme.Hom.toNormalization_fromNormalization IsOpenImmersion functionField_isFractionRing_of_isAffineOpen exists_isAffineOpen_mem_and_subset IsOpenImmersion.isoOfRangeEq isAffineOpen_top IsZariskiLocalAtTarget.iff_of_iSup_eq_top IsAffineOpen IsAffineOpen.range_fromSpec StructureSheaf.IsLocalization.to_stalk Scheme.Opens Scheme.Hom.comp_apply IsOpenImmersion.isoOfRangeEq_hom_fac Scheme.ΓSpecIso"
namespace NormalizationOfVariety
p2m_open "AlgebraicGeometry"

section Algebra

theorem exists_ringKrullDim_eq_natCast (k : Type u) [Field k] (A : Type u) [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ n : ℕ, ringKrullDim A = (n : WithBot ℕ∞) := by
  have h := Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k A
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R := k) (S := A))
  exact ⟨n, by rw [h, hn]; simp⟩

theorem enat_eq_of_add_natCast_eq {a b : ℕ∞} {m : ℕ}
    (h : (a : WithBot ℕ∞) + (m : WithBot ℕ∞) = (b : WithBot ℕ∞) + (m : WithBot ℕ∞)) : a = b := by
  rw [← WithBot.coe_natCast, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj] at h
  exact (ENat.add_left_injective_of_ne_top (ENat.coe_ne_top m)) h

theorem height_eq_height_comap (k : Type u) [Field k] {A B : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra k B]
    [IsScalarTower k A B] [Module.Finite A B] [FaithfulSMul A B] (Q : Ideal B) [Q.IsPrime] :
    Q.height = (Q.comap (algebraMap A B)).height := by
  haveI : Algebra.FiniteType A B := inferInstance
  haveI : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  haveI : Algebra.IsIntegral A B := inferInstance
  haveI : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  set P : Ideal A := Q.comap (algebraMap A B) with hP
  haveI : P.IsPrime := Ideal.comap_isPrime _ _

  have hdim : ringKrullDim B = ringKrullDim A := by
    have h1 := trdeg_add_eq k A (A := B)
    rw [trdeg_eq_zero (R := A) (A := B), add_zero] at h1
    rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k B,
      Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k A, h1]

  have hquot : ringKrullDim (B ⧸ Q) = ringKrullDim (A ⧸ P) := by
    haveI : Algebra.IsIntegral (A ⧸ P) (B ⧸ Q) := Algebra.IsIntegral.quotient
    have hinj : Function.Injective (algebraMap (A ⧸ P) (B ⧸ Q)) :=
      Ideal.quotientMap_injective
    have h1 : ringKrullDim (A ⧸ P) ≤ ringKrullDim (B ⧸ Q) :=
      Algebra.IsIntegral.ringKrullDim_le_of_injective hinj
    have h2 : ringKrullDim (B ⧸ Q) ≤ ringKrullDim (A ⧸ P) :=
      ringKrullDim_le_of_ringHom_isIntegral (algebraMap (A ⧸ P) (B ⧸ Q))
        (algebraMap_isIntegral_iff.mpr inferInstance)
    exact le_antisymm h2 h1

  have hB := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k Q
  have hA := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k P
  haveI : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
  obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast k (A ⧸ P)
  rw [hquot, hm, hdim, ← hA, hm] at hB
  exact enat_eq_of_add_natCast_eq hB

theorem integralClosure_transport {A K L : Type u} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing L] [Algebra A L] (e : K ≃ₐ[A] L)
    (hfin : Module.Finite A (integralClosure A K)) :
    IsFractionRing A L ∧ Module.Finite A (integralClosure A L) ∧
      IsDomain (integralClosure A L) ∧ IsIntegrallyClosed (integralClosure A L) := by
  haveI : IsFractionRing A L := IsLocalization.isLocalization_of_algEquiv _ e
  let Φ : integralClosure A K ≃ₐ[A] integralClosure A L :=
    (e.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv e))
  have h1 : Module.Finite A (integralClosure A L) := Module.Finite.equiv Φ.toLinearEquiv
  haveI : IsDomain (integralClosure A K) := inferInstance
  have h2 : IsDomain (integralClosure A L) :=
    Function.Injective.isDomain Φ.symm.toAlgHom.toRingHom Φ.symm.injective
  have h3 : IsIntegrallyClosed (integralClosure A K) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mpr inferInstance
  have h4 : IsIntegrallyClosed (integralClosure A L) := IsIntegrallyClosed.of_equiv Φ.toRingEquiv
  exact ⟨inferInstance, h1, h2, h4⟩

theorem bijective_algebraMap_integralClosure {A L : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing L] [Algebra A L] [IsFractionRing A L] :
    Function.Bijective (algebraMap A (integralClosure A L)) := by
  have hbot : integralClosure A L = ⊥ :=
    (IsIntegrallyClosedIn.integralClosure_eq_bot_iff L (IsFractionRing.injective A L)).mpr
      ((isIntegrallyClosed_iff_isIntegrallyClosedIn L).mp inferInstance)
  refine ⟨fun a b hab => IsFractionRing.injective A L
    (congrArg (fun x : integralClosure A L => (x : L)) hab), fun x => ?_⟩
  have hx : (x : L) ∈ (⊥ : Subalgebra A L) := hbot ▸ x.2
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hx
  exact ⟨a, Subtype.ext ha⟩

end Algebra

theorem subsingleton_sections_of_eq_bot (X : Scheme.{u}) {U : X.Opens} (h : U = ⊥) :
    Subsingleton Γ(X, U) :=
  CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty h)

theorem primeIdealOf_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : Spec Γ(X, U)) (h : hU.fromSpec.base p ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec.base p, h⟩ = p := by
  apply hU.fromSpec.isOpenEmbedding.injective
  exact hU.fromSpec_primeIdealOf ⟨_, h⟩

theorem ringKrullDim_stalk_eq_height {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) :
    ringKrullDim (X.presheaf.stalk x) = (hU.primeIdealOf ⟨x, hx⟩).asIdeal.height := by
  letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf ⟨x, hx⟩).asIdeal
    (X.presheaf.stalk x)

theorem isIntegrallyClosed_localization_of_stalk {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : Spec Γ(X, U)) (h : hU.fromSpec.base p ∈ U)
    (hn : IsIntegrallyClosed (X.presheaf.stalk (hU.fromSpec.base p))) :
    IsIntegrallyClosed (Localization.AtPrime p.asIdeal) := by
  letI : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec.base p)) :=
    (X.presheaf.germ U _ h).hom.toAlgebra
  haveI := hU.isLocalization_stalk ⟨_, h⟩
  rw [primeIdealOf_fromSpec hU p h] at this
  let e : Localization.AtPrime p.asIdeal ≃ₐ[Γ(X, U)] X.presheaf.stalk (hU.fromSpec.base p) :=
    IsLocalization.algEquiv p.asIdeal.primeCompl _ _
  exact IsIntegrallyClosed.of_equiv e.symm.toRingEquiv

theorem isLocalization_stalk_Spec (R : CommRingCat.{u}) (t : Spec R) :
    letI : Algebra R ((Spec R).presheaf.stalk t) := (StructureSheaf.toStalk R t).hom.toAlgebra
    IsLocalization.AtPrime ((Spec R).presheaf.stalk t) t.asIdeal := by
  convert! StructureSheaf.IsLocalization.to_stalk R t

theorem ringKrullDim_stalk_Spec (R : CommRingCat.{u}) (t : Spec R) :
    ringKrullDim ((Spec R).presheaf.stalk t) = t.asIdeal.height := by
  letI : Algebra R ((Spec R).presheaf.stalk t) := (StructureSheaf.toStalk R t).hom.toAlgebra
  haveI := isLocalization_stalk_Spec R t
  exact IsLocalization.AtPrime.ringKrullDim_eq_height t.asIdeal _

theorem isIntegrallyClosed_stalk_Spec (R : CommRingCat.{u}) [IsDomain R] [IsIntegrallyClosed R]
    (t : Spec R) : IsIntegrallyClosed ((Spec R).presheaf.stalk t) := by
  letI : Algebra R ((Spec R).presheaf.stalk t) := (StructureSheaf.toStalk R t).hom.toAlgebra
  haveI := isLocalization_stalk_Spec R t
  exact isIntegrallyClosed_of_isLocalization ((Spec R).presheaf.stalk t) t.asIdeal.primeCompl
    t.asIdeal.primeCompl_le_nonZeroDivisors

theorem stalk_iso_of_isOpenImmersion {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g] (x : X) :
    Nonempty (Y.presheaf.stalk (g.base x) ≅ X.presheaf.stalk x) := ⟨asIso (g.stalkMap x)⟩

theorem isIso_morphismRestrict_of_chart {X Y : Scheme.{u}} (g : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) {R : CommRingCat.{u}} (c : Spec R ⟶ X) [IsOpenImmersion c]
    (hrange : (g ⁻¹ᵁ U : Set X) = Set.range c.base) (φ : Γ(Y, U) ⟶ R) [IsIso φ]
    (hc : c ≫ g = Spec.map φ ≫ hU.fromSpec) : IsIso (g ∣_ U) := by
  let e : Spec R ≅ (g ⁻¹ᵁ U : Scheme.{u}) :=
    IsOpenImmersion.isoOfRangeEq c (g ⁻¹ᵁ U).ι (by rw [Scheme.Opens.range_ι]; exact hrange.symm)
  have he : e.hom ≫ (g ⁻¹ᵁ U).ι = c := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have h1 : e.hom ≫ (g ∣_ U) = Spec.map φ ≫ hU.isoSpec.inv := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc]
    rw [morphismRestrict_ι, ← Category.assoc, he, hc, IsAffineOpen.isoSpec_inv_ι]
  have h2 : g ∣_ U = e.inv ≫ Spec.map φ ≫ hU.isoSpec.inv := by
    rw [← h1, Iso.inv_hom_id_assoc]
  rw [h2]
  infer_instance

section Chart

variable {k : Type u} [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k))

noncomputable abbrev chartAlgebra (U : Y.Opens) : Algebra k Γ(Y, U) :=
  ((q.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra

theorem chart_finiteType [LocallyOfFiniteType q] {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := chartAlgebra q U
    Algebra.FiniteType k Γ(Y, U) := by
  have h1 : (q.appLE ⊤ U le_top).hom.FiniteType :=
    q.finiteType_appLE (isAffineOpen_top _) hU le_top
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective
  exact h1.comp h2

theorem preimage_fromSpecStalk_genericPoint_eq_top [IsIntegral Y] (U : Y.Opens)
    (hUne : (U : Set Y).Nonempty) :
    (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U = ⊤ := by
  have hη : genericPoint Y ∈ U := ((genericPoint_spec Y).mem_open_set_iff U.2).mpr
    (by obtain ⟨y, hy⟩ := hUne; exact ⟨y, Set.mem_univ _, hy⟩)
  refine eq_top_iff.mpr fun pt _ => ?_
  have hsub : Subsingleton (PrimeSpectrum Y.functionField) := inferInstance
  have hpt : pt = IsLocalRing.closedPoint (Y.presheaf.stalk (genericPoint Y)) :=
    Subsingleton.elim (α := PrimeSpectrum Y.functionField) pt _
  change (Y.fromSpecStalk (genericPoint Y)).base pt ∈ U
  rw [hpt, Scheme.fromSpecStalk_closedPoint]
  exact hη

include q in

theorem chart_facts [IsIntegral Y] [LocallyOfFiniteType q] (U : Y.Opens) (hU : IsAffineOpen U)
    (hUne : (U : Set Y).Nonempty) :
    letI := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
    IsFractionRing Γ(Y, U) Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
        (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) ∧
      Module.Finite Γ(Y, U) (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) ∧
      IsDomain (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) ∧
      IsIntegrallyClosed (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) := by
  letI algL := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
  haveI : Nonempty U := by obtain ⟨y, hy⟩ := hUne; exact ⟨⟨y, hy⟩⟩
  have hη : genericPoint Y ∈ U := ((genericPoint_spec Y).mem_open_set_iff U.2).mpr
    (by obtain ⟨y, hy⟩ := hUne; exact ⟨y, Set.mem_univ _, hy⟩)

  have htop : (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U = ⊤ :=
    preimage_fromSpecStalk_genericPoint_eq_top U hUne
  let eKL : Y.functionField ≅
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) :=
    (Scheme.ΓSpecIso (Y.presheaf.stalk (genericPoint Y))).symm ≪≫
      (Spec (Y.presheaf.stalk (genericPoint Y))).presheaf.mapIso (eqToIso htop).op
  have happ : (Y.fromSpecStalk (genericPoint Y)).app U =
      Y.presheaf.germ U (genericPoint Y) hη ≫ eKL.hom := by
    rw [Scheme.fromSpecStalk_app hη]
    simp only [eKL, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
    rw [show (homOfLE le_top : (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U ⟶ ⊤) = eqToHom htop from
      Subsingleton.elim _ _]
  haveI : IsFractionRing Γ(Y, U) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U hU
  let eA : Y.functionField ≃ₐ[Γ(Y, U)]
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) :=
    AlgEquiv.ofRingEquiv (f := eKL.commRingCatIsoToRingEquiv) (fun a => by
      change eKL.hom (Y.germToFunctionField U a) = ((Y.fromSpecStalk (genericPoint Y)).app U) a
      rw [happ]
      rfl)

  letI := chartAlgebra q U
  haveI := chart_finiteType q hU
  have hfin : Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) Y.functionField) :=
    IsIntegralClosure.finite_of_finiteType k Γ(Y, U) Y.functionField Y.functionField
      (integralClosure Γ(Y, U) Y.functionField)
  exact integralClosure_transport eA hfin

end Chart

section Main

variable {k : Type u} [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k))
  [IsIntegral Y] [LocallyOfFiniteType q]

theorem chart (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
    ∃ cU : Spec (CommRingCat.of (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U))) ⟶
        (Y.fromSpecStalk (genericPoint Y)).normalization,
      IsOpenImmersion cU ∧
      ((Y.fromSpecStalk (genericPoint Y)).fromNormalization ⁻¹ᵁ U :
          Set (Y.fromSpecStalk (genericPoint Y)).normalization) = Set.range cU.base ∧
      cU ≫ (Y.fromSpecStalk (genericPoint Y)).fromNormalization =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) (integralClosure Γ(Y, U)
          Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)))) ≫
          hU.fromSpec := by
  letI := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
  refine ⟨(Y.fromSpecStalk (genericPoint Y)).normalizationOpenCover.f ⟨U, hU⟩,
    by exact (Y.fromSpecStalk (genericPoint Y)).normalizationOpenCover.map_prop ⟨U, hU⟩, ?_, ?_⟩
  · have h := (Y.fromSpecStalk (genericPoint Y)).fromNormalization_preimage ⟨U, hU⟩
    change (Y.fromSpecStalk (genericPoint Y)).fromNormalization ⁻¹ᵁ U = _ at h
    rw [h]
    rfl
  · exact (Y.fromSpecStalk (genericPoint Y)).ι_fromNormalization ⟨U, hU⟩

omit [LocallyOfFiniteType q] in

theorem exists_affine_mem (z : (Y.fromSpecStalk (genericPoint Y)).normalization) :
    ∃ (U : Y.Opens) (_ : IsAffineOpen U), (U : Set Y).Nonempty ∧
      (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base z ∈ U := by
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y)
    (x := (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base z) (U := ⊤) trivial
  exact ⟨U, hU, ⟨_, hzU⟩, hzU⟩

include q in

theorem isIntegrallyClosed_stalk (z : (Y.fromSpecStalk (genericPoint Y)).normalization) :
    IsIntegrallyClosed ((Y.fromSpecStalk (genericPoint Y)).normalization.presheaf.stalk z) := by
  obtain ⟨U, hU, hUne, hzU⟩ := exists_affine_mem (Y := Y) z
  obtain ⟨cU, hcUopen, hrange, -⟩ := chart (Y := Y) U hU
  have hfacts := chart_facts q U hU hUne
  obtain ⟨-, -, hdom, hic⟩ := hfacts
  letI := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
  have hz : z ∈ Set.range cU.base := by rw [← hrange]; exact hzU
  obtain ⟨t, rfl⟩ := hz
  haveI := hcUopen
  haveI := hdom
  haveI := hic
  obtain ⟨e⟩ := stalk_iso_of_isOpenImmersion cU t
  have h1 := isIntegrallyClosed_stalk_Spec _ t
  exact IsIntegrallyClosed.of_equiv e.symm.commRingCatIsoToRingEquiv

include q in

theorem finite_algebraMap_chart (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
    (algebraMap Γ(Y, U) (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U))).Finite := by
  letI := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
  by_cases hUne : (U : Set Y).Nonempty
  · have hfacts := chart_facts q U hU hUne
    obtain ⟨-, hfin, -, -⟩ := hfacts
    rw [RingHom.Finite]
    convert hfin
  · have hbot : U = ⊥ := by
      ext1
      exact Set.not_nonempty_iff_eq_empty.mp hUne
    haveI : Subsingleton Γ(Y, U) := subsingleton_sections_of_eq_bot Y hbot
    rw [RingHom.Finite]
    letI := (algebraMap Γ(Y, U) (integralClosure Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
        (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U))).toAlgebra
    haveI : Subsingleton (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) := Module.subsingleton Γ(Y, U) _
    exact Module.Finite.of_finite

include q in

theorem isFinite_fromNormalization :
    IsFinite (Y.fromSpecStalk (genericPoint Y)).fromNormalization := by
  refine ⟨fun U hU => ?_⟩
  letI := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
  rw [(Y.fromSpecStalk (genericPoint Y)).fromNormalization_app hU]
  have hfin := finite_algebraMap_chart q U hU
  have hiso : ((Y.fromSpecStalk (genericPoint Y)).normalizationObjIso hU).inv.hom.Finite :=
    RingHom.Finite.of_surjective _
      ((Y.fromSpecStalk (genericPoint Y)).normalizationObjIso
        hU).symm.commRingCatIsoToRingEquiv.surjective
  exact hiso.comp hfin

omit [LocallyOfFiniteType q] in

theorem surjective_fromNormalization :
    Function.Surjective (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base := by
  intro y
  have hcl : IsClosed (Set.range (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base) :=
    (Y.fromSpecStalk (genericPoint Y)).fromNormalization.isClosedMap.isClosed_range
  have hη : genericPoint Y ∈ Set.range (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base := by
    refine ⟨((Y.fromSpecStalk (genericPoint Y)).toNormalization).base (IsLocalRing.closedPoint _), ?_⟩
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
    exact Scheme.fromSpecStalk_closedPoint
  have hgen : closure ({genericPoint Y} : Set Y) = Set.univ := genericPoint_spec Y
  have hdense : Dense (Set.range (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base) := by
    rw [dense_iff_closure_eq, ← Set.univ_subset_iff, ← hgen]
    exact closure_mono (Set.singleton_subset_iff.mpr hη)
  have : Set.range (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base = Set.univ := by
    rw [← hcl.closure_eq, hdense.closure_eq]
  obtain ⟨z, hz⟩ := (Set.eq_univ_iff_forall.mp this) y
  exact ⟨z, hz⟩

include q in

theorem height_comap_chart (U : Y.Opens) (hU : IsAffineOpen U) (hUne : (U : Set Y).Nonempty)
    (t : letI := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
      Spec (CommRingCat.of (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)))) :
    letI := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
    t.asIdeal.height = (t.asIdeal.comap (algebraMap Γ(Y, U) (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)))).height := by
  letI algL := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
  have hfacts := chart_facts q U hU hUne
  obtain ⟨hfr, hfin, hdom, -⟩ := hfacts
  haveI := hdom
  haveI := hfin
  haveI : Nonempty U := by obtain ⟨y, hy⟩ := hUne; exact ⟨⟨y, hy⟩⟩
  letI := chartAlgebra q U
  haveI := chart_finiteType q hU
  letI algAbar : Algebra k (integralClosure Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) :=
    ((algebraMap Γ(Y, U) (integralClosure Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U))).comp
        (algebraMap k Γ(Y, U))).toAlgebra
  haveI : IsScalarTower k Γ(Y, U) (integralClosure Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : FaithfulSMul Γ(Y, U) (integralClosure Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)) := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b hab => ?_
    have := congrArg (fun x : integralClosure Γ(Y, U)
      Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U) =>
        (x : Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U)))
      hab
    exact @IsFractionRing.injective _ _ _ _ _ hfr a b this
  haveI : t.asIdeal.IsPrime := t.2
  exact height_eq_height_comap k _

include q in

theorem ringKrullDim_stalk_eq (z : (Y.fromSpecStalk (genericPoint Y)).normalization) :
    ringKrullDim ((Y.fromSpecStalk (genericPoint Y)).normalization.presheaf.stalk z) =
      ringKrullDim (Y.presheaf.stalk ((Y.fromSpecStalk (genericPoint Y)).fromNormalization.base z)) := by
  obtain ⟨U, hU, hUne, hzU⟩ := exists_affine_mem (Y := Y) z
  obtain ⟨cU, hcUopen, hrange, hcomp⟩ := chart (Y := Y) U hU
  letI := ((Y.fromSpecStalk (genericPoint Y)).app U).hom.toAlgebra
  have hz : z ∈ Set.range cU.base := by rw [← hrange]; exact hzU
  obtain ⟨t, rfl⟩ := hz
  haveI := hcUopen

  obtain ⟨e⟩ := stalk_iso_of_isOpenImmersion cU t
  rw [ringKrullDim_eq_of_ringEquiv e.commRingCatIsoToRingEquiv, ringKrullDim_stalk_Spec]

  have hνt : (Y.fromSpecStalk (genericPoint Y)).fromNormalization.base (cU.base t) =
      hU.fromSpec.base ((Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) (integralClosure Γ(Y, U)
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U))))).base t) := by
    rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply]
  have hmem := hνt ▸ hzU
  have hstep : ringKrullDim (Y.presheaf.stalk
      ((Y.fromSpecStalk (genericPoint Y)).fromNormalization.base (cU.base t))) =
      ringKrullDim (Y.presheaf.stalk (hU.fromSpec.base ((Spec.map (CommRingCat.ofHom (algebraMap
        Γ(Y, U) (integralClosure Γ(Y, U) Γ(Spec (Y.presheaf.stalk (genericPoint Y)),
          (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U))))).base t))) := by
    rw [hνt]
  rw [hstep, ringKrullDim_stalk_eq_height hU _ hmem, primeIdealOf_fromSpec hU _ hmem, Spec.map_apply,
    height_comap_chart q U hU hUne t]
  rfl

include q in

theorem isIso_morphismRestrict_fromNormalization (W : Y.Opens)
    (hW : ∀ z ∈ W, IsIntegrallyClosed (Y.presheaf.stalk z)) :
    IsIso ((Y.fromSpecStalk (genericPoint Y)).fromNormalization ∣_ W) := by

  suffices h : ∀ V : (W : Scheme.{u}).affineOpens,
      IsIso (((Y.fromSpecStalk (genericPoint Y)).fromNormalization ∣_ W) ∣_
        (V : (W : Scheme.{u}).Opens)) by
    have := (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (f := (Y.fromSpecStalk (genericPoint Y)).fromNormalization ∣_ W)
      (fun V : (W : Scheme.{u}).affineOpens => (V : (W : Scheme.{u}).Opens))
      (iSup_affineOpens_eq_top _)).mpr (fun V => (MorphismProperty.isomorphisms.iff _).mpr (h V))
    exact (MorphismProperty.isomorphisms.iff _).mp this
  intro V

  rw [← MorphismProperty.isomorphisms.iff,
    (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict (Y.fromSpecStalk (genericPoint Y)).fromNormalization W V),
    MorphismProperty.isomorphisms.iff]
  have hU' : IsAffineOpen (W.ι ''ᵁ (V : (W : Scheme.{u}).Opens)) := V.2.image_of_isOpenImmersion W.ι
  have hU'W : W.ι ''ᵁ (V : (W : Scheme.{u}).Opens) ≤ W := Scheme.Opens.ι_image_le _ _
  generalize W.ι ''ᵁ (V : (W : Scheme.{u}).Opens) = U' at hU' hU'W
  by_cases hU'ne : (U' : Set Y).Nonempty
  ·
    obtain ⟨cU, hcUopen, hrange, hcomp⟩ := chart (Y := Y) U' hU'
    have hfacts := chart_facts q U' hU' hU'ne
    obtain ⟨hfr, -, -, -⟩ := hfacts
    letI := ((Y.fromSpecStalk (genericPoint Y)).app U').hom.toAlgebra
    haveI := hcUopen
    haveI : Nonempty U' := by obtain ⟨y, hy⟩ := hU'ne; exact ⟨⟨y, hy⟩⟩
    haveI : IsIntegrallyClosed Γ(Y, U') := by
      refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
      let P : Spec Γ(Y, U') := ⟨p, hp.isPrime⟩
      have hmem : hU'.fromSpec.base P ∈ U' := by
        have : hU'.fromSpec.base P ∈ Set.range hU'.fromSpec.base := ⟨P, rfl⟩
        rwa [IsAffineOpen.range_fromSpec] at this
      exact isIntegrallyClosed_localization_of_stalk hU' P hmem (hW _ (hU'W hmem))
    haveI := hfr
    have hbij : Function.Bijective (algebraMap Γ(Y, U') (integralClosure Γ(Y, U')
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U'))) :=
      bijective_algebraMap_integralClosure
    haveI : IsIso (CommRingCat.ofHom (algebraMap Γ(Y, U') (integralClosure Γ(Y, U')
        Γ(Spec (Y.presheaf.stalk (genericPoint Y)), (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U')))) :=
      (RingEquiv.ofBijective _ hbij).toCommRingCatIso.isIso_hom
    exact isIso_morphismRestrict_of_chart _ hU' cU hrange (CommRingCat.ofHom _) hcomp
  ·
    have hempty : (U' : Set Y) = ∅ := Set.not_nonempty_iff_eq_empty.mp hU'ne
    haveI : IsEmpty (U' : Scheme.{u}) := ⟨fun x => by
      have hx : (x.1 : Y) ∈ (U' : Set Y) := x.2
      rw [hempty] at hx
      exact hx⟩
    infer_instance

include q in
theorem main :
    ∃ (Y' : Scheme.{u}) (ν : Y' ⟶ Y), IsIntegral Y' ∧
      (∀ z : Y', IsIntegrallyClosed (Y'.presheaf.stalk z)) ∧ IsFinite ν ∧
      Function.Surjective ν.base ∧
      (∀ z : Y', ringKrullDim (Y'.presheaf.stalk z) =
        ringKrullDim (Y.presheaf.stalk (ν.base z))) ∧
      ∀ U : Y.Opens, (∀ z ∈ U, IsIntegrallyClosed (Y.presheaf.stalk z)) → IsIso (ν ∣_ U) :=
  ⟨(Y.fromSpecStalk (genericPoint Y)).normalization, (Y.fromSpecStalk (genericPoint Y)).fromNormalization,
    inferInstance, isIntegrallyClosed_stalk q, isFinite_fromNormalization q,
    surjective_fromNormalization (Y := Y), ringKrullDim_stalk_eq q,
    isIso_morphismRestrict_fromNormalization q⟩

end Main

end AlgebraicGeometry.NormalizationOfVariety

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral.AlgebraicGeometry in

theorem solution
    (k : Type u) [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [LocallyOfFiniteType q] :
    ∃ (Y' : Scheme.{u}) (ν : Y' ⟶ Y), IsIntegral Y' ∧
      (∀ z : Y', IsIntegrallyClosed (Y'.presheaf.stalk z)) ∧ IsFinite ν ∧
      Function.Surjective ν.base ∧
      (∀ z : Y', ringKrullDim (Y'.presheaf.stalk z) =
        ringKrullDim (Y.presheaf.stalk (ν.base z))) ∧
      ∀ U : Y.Opens, (∀ z ∈ U, IsIntegrallyClosed (Y.presheaf.stalk z)) → IsIso (ν ∣_ U) :=
  AlgebraicGeometry.NormalizationOfVariety.main q
end S_AlgebraicGeometry_exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral
    (k : Type u) [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [LocallyOfFiniteType q] :
    ∃ (Y' : Scheme.{u}) (ν : Y' ⟶ Y), IsIntegral Y' ∧
      (∀ z : Y', IsIntegrallyClosed (Y'.presheaf.stalk z)) ∧ IsFinite ν ∧
      Function.Surjective ν.base ∧
      (∀ z : Y', ringKrullDim (Y'.presheaf.stalk z) =
        ringKrullDim (Y.presheaf.stalk (ν.base z))) ∧
      ∀ U : Y.Opens, (∀ z ∈ U, IsIntegrallyClosed (Y.presheaf.stalk z)) → IsIso (ν ∣_ U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral.solution
end
