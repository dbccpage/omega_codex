import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.ClosureAutomorphism
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardTranscendenceDegree
open HE CliffordClosureAutomorphism
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] {t : B}
theorem alg (hi : Function.Injective (algebraMap A B)) (h : Algebra.adjoin A {t} = ⊤) (ht : IsAlgebraic A t) : Algebra.IsAlgebraic A B := ⟨fun x => by
  have : Algebra.adjoin A {t} ≤ Subalgebra.algebraicClosure A B := Algebra.adjoin_le (Set.singleton_subset_iff.2 ht)
  exact this (by rw [h]; trivial)⟩
theorem trdeg (h : Algebra.adjoin A {t} = ⊤) (ht : Transcendental A t) : Algebra.trdeg A B = 1 := by
  have e : A[X] ≃ₐ[A] B := AlgEquiv.ofBijective (aeval t) ⟨transcendental_iff_injective.1 ht, by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval, h]⟩
  rw [← e.trdeg_eq, Polynomial.trdeg_of_isDomain]
theorem onto (h : Algebra.adjoin A {t} = ⊤) (ht : Transcendental A t) (e : FractionFieldClosure A →+* FractionFieldClosure B) (he : ∀ x, e (algebraMap A _ x) = algebraMap B _ (algebraMap A B x)) (g : FractionFieldGaloisGroup A) :
    ∃ g' : FractionFieldGaloisGroup B, ∀ x, g' (e x) = e (g x) := by
  let := e.toAlgebra
  have : IsScalarTower A (FractionFieldClosure A) (FractionFieldClosure B) := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply A B (FractionFieldClosure B)]; exact (he x).symm
  have : Algebra.IsAlgebraic A (FractionFieldClosure A) := (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing A)).2 inferInstance
  have : Algebra.IsAlgebraic B (FractionFieldClosure B) := (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing B)).2 inferInstance
  have h1 : Transcendental (FractionFieldClosure A) (algebraMap B (FractionFieldClosure B) t) := fun h => ht ((isAlgebraic_algebraMap_iff (algebraMap_fractionFieldClosure_injective B)).1 (h.restrictScalars A))
  let φ : (FractionFieldClosure A)[X] →ₐ[FractionFieldClosure A] FractionFieldClosure B := aeval (algebraMap B (FractionFieldClosure B) t)
  have hφ : Function.Injective φ := transcendental_iff_injective.1 h1
  let := φ.toRingHom.toAlgebra
  have : FaithfulSMul (FractionFieldClosure A)[X] (FractionFieldClosure B) := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  have hB : ∀ S : Subring (FractionFieldClosure B), (∀ x, e (algebraMap A _ x) ∈ S) → algebraMap B _ t ∈ S → ∀ y : B, algebraMap B _ y ∈ S := fun S h1 h2 y => by
    have hy : y ∈ Algebra.adjoin A {t} := by rw [h]; trivial
    induction hy using Algebra.adjoin_induction with
    | mem x hx => rwa [hx]
    | algebraMap x => rw [← he]; exact h1 x
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hr := hB φ.toRingHom.range (fun x => ⟨C _, aeval_C _ _⟩) ⟨X, aeval_X _⟩
  let ψ : B →+* (FractionFieldClosure A)[X] := (AlgEquiv.ofInjective φ hφ).symm.toRingEquiv.toRingHom.comp ((algebraMap B (FractionFieldClosure B)).codRestrict φ.range hr)
  have hψ : ∀ y, φ (ψ y) = algebraMap B _ y := fun y => congrArg Subtype.val ((AlgEquiv.ofInjective φ hφ).apply_symm_apply ⟨_, hr y⟩)
  let := ψ.toAlgebra
  have : IsScalarTower B (FractionFieldClosure A)[X] (FractionFieldClosure B) := .of_algebraMap_eq fun x => (hψ x).symm
  have : Algebra.IsAlgebraic (FractionFieldClosure A)[X] (FractionFieldClosure B) := .extendScalars (R := B) fun x y hxy => algebraMap_fractionFieldClosure_injective B (by rw [← hψ, ← hψ]; exact congrArg φ hxy)
  have : IsAlgClosure (FractionFieldClosure A)[X] (FractionFieldClosure B) := ⟨inferInstance, inferInstance⟩
  let σ := IsAlgClosure.equivOfEquiv (FractionFieldClosure B) (FractionFieldClosure B) (mapEquiv g.toRingEquiv)
  have hσ : ∀ p, σ (φ p) = φ (p.map g.toRingEquiv) := IsAlgClosure.equivOfEquiv_algebraMap (FractionFieldClosure B) (FractionFieldClosure B) (mapEquiv g.toRingEquiv)
  have h2 : ∀ x, σ (e x) = e (g x) := fun x => by
    have := hσ (C x)
    rw [map_C, aeval_C, aeval_C] at this
    exact this
  refine ⟨mkG σ (hB (σ.toRingHom.eqLocus (RingHom.id _)) (fun x => (h2 _).trans (congrArg e (g.commutes (algebraMap A _ x)))) ?_), h2⟩
  have := hσ X
  rw [map_X, aeval_X] at this
  exact this
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardTranscendenceDegree
