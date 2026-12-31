import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.GeometricLimit
noncomputable section
open Classical TensorProduct nonZeroDivisors
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.CliffordClosureAutomorphism
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ ClosedSpanComparison GeometricSubgroupClosure
theorem normal (R S : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S] [IsIntegrallyClosed R] [Algebra.Smooth R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : IsIntegrallyClosed S := by
  let e : (S ⊗[R] FractionRing R) ≃ₐ[S] FractionRing S := IsLocalization.algEquiv (Algebra.algebraMapSubmonoid S R⁰) _ _
  rw [isIntegrallyClosed_iff (FractionRing S)]
  intro x hx
  obtain ⟨t, ht⟩ := (toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := FractionRing R)).2 ⟨e.symm x, hx.map e.symm⟩
  have : ∀ t, ∃ y, algebraMap S _ y = (toIntegralClosure R S (FractionRing R) t).1 := fun t => by
    induction t with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb => obtain ⟨a, ha⟩ := ha; obtain ⟨b, hb⟩ := hb; exact ⟨a + b, by simp [← ha, ← hb, add_tmul]⟩
    | tmul s y =>
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral y.2
      refine ⟨r • s, ?_⟩
      show (r • s) ⊗ₜ[R] (1 : FractionRing R) = s ⊗ₜ[R] y.1
      rw [smul_tmul, ← hr, Algebra.algebraMap_eq_smul_one]
  obtain ⟨y, hy⟩ := this t
  refine ⟨y, ?_⟩
  rw [← e.commutes, hy, ht]; simp
theorem algebraMap_fractionFieldClosure_injective (A : Type) [CommRing A] [IsDomain A] : Function.Injective (algebraMap A (FractionFieldClosure A)) :=
  (algebraMap (FractionRing A) (FractionFieldClosure A)).injective.comp (IsFractionRing.injective A (FractionRing A))
theorem bij {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.IsAlgebraic A B]
    (e : FractionFieldClosure A →+* FractionFieldClosure B) (he : ∀ x, e (algebraMap A _ x) = algebraMap B _ (algebraMap A B x)) : Function.Bijective e := by
  let := e.toAlgebra
  have : IsScalarTower A (FractionFieldClosure A) (FractionFieldClosure B) := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply A B (FractionFieldClosure B)]; exact (he x).symm
  have : Algebra.IsAlgebraic B (FractionFieldClosure B) := (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing B)).2 inferInstance
  have : Algebra.IsAlgebraic A (FractionFieldClosure B) := .trans A B _
  have : Algebra.IsAlgebraic (FractionFieldClosure A) (FractionFieldClosure B) := .extendScalars (R := A) (algebraMap_fractionFieldClosure_injective A)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral
def mkG {B : Type} [CommRing B] [IsDomain B] (σ : FractionFieldClosure B ≃+* FractionFieldClosure B) (h : ∀ y : B, σ (algebraMap B _ y) = algebraMap B _ y) : FractionFieldGaloisGroup B :=
  AlgEquiv.ofRingEquiv (f := σ) fun x => RingHom.congr_fun (IsLocalization.ringHom_ext B⁰ (j := σ.toRingHom.comp (algebraMap (FractionRing B) _))
    (k := algebraMap (FractionRing B) (FractionFieldClosure B)) (RingHom.ext h)) x
variable {ka ka' A A' : Type} [Field ka] [Field ka'] [Algebra ka ka'] [CommRing A] [IsDomain A] [Algebra ka A] [CommRing A'] [IsDomain A'] [Algebra ka' A'] [Algebra A A']
  (e : ka' ⊗[ka] A ≃ₐ[ka'] A') (he : ∀ x, e (1 ⊗ₜ x) = algebraMap A A' x)
include he
theorem tm (k : ka') (x : A) : e (k ⊗ₜ x) = algebraMap _ _ k * algebraMap A A' x := by
  rw [← he, ← e.commutes, ← map_mul]; simp
theorem ind (S : Subring A') (h1 : ∀ k, algebraMap ka' A' k ∈ S) (h2 : ∀ x, algebraMap A A' x ∈ S) (y : A') : y ∈ S := by
  obtain ⟨t, rfl⟩ := e.surjective y
  induction t with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | tmul k x => rw [tm e he]; exact mul_mem (h1 k) (h2 x)
theorem inj : Function.Injective (algebraMap A A') := fun x y h =>
  Algebra.TensorProduct.includeRight_injective (B := A) (algebraMap ka ka').injective (e.injective ((he x).trans (h.trans (he y).symm)))
theorem sq (k : ka) : algebraMap A A' (algebraMap ka A k) = algebraMap ka' A' (algebraMap ka ka' k) := by
  rw [← he, ← e.commutes, Algebra.algebraMap_eq_smul_one k, ← smul_tmul, Algebra.algebraMap_eq_smul_one k]; rfl
theorem nice' [Finite ka] [FiniteDimensional ka ka'] {a : A} (h : Nice ka A a) : Nice ka' A' (algebraMap A A' a) := by
  have := h.2.1
  have := h.2.2
  have h0 : algebraMap A A' a ≠ 0 := fun h0 => h.1 (inj e he (h0.trans (map_zero _).symm))
  refine ⟨h0, .equiv inferInstance e, ?_⟩
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h.1)
  have : IsDomain (Localization.Away (algebraMap A A' a)) := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  let u : Localization.Away a ⊗[ka] ka' ≃+* Localization.Away (algebraMap A A' a) :=
    ((Algebra.TensorProduct.comm ka _ _).toRingEquiv.trans (IsLocalization.Away.tensorProductEquivTMulRight ka ka' a (Localization.Away a)).toRingEquiv).trans
      (IsLocalization.ringEquivOfRingEquiv (M := .powers (1 ⊗ₜ a)) (T := .powers (algebraMap A A' a)) _ _ e.toRingEquiv (by rw [Submonoid.map_powers, ← he]; rfl))
  have := u.toMulEquiv.isDomain
  have := Algebra.FormallyEtale.of_isSeparable ka ka'
  have : Algebra.FinitePresentation ka ka' := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.Smooth ka ka' := {}
  have := normal (Localization.Away a) (Localization.Away a ⊗[ka] ka')
  exact .of_equiv u
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.CliffordClosureAutomorphism
