import Gln.AnabelianGeometry.PadicSection.Basic.Order
import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.TensorProduct

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

open scoped TensorProduct

namespace Embeddings
variable {K L E T : Type} [Field K] [Field L] [Field E] [Field T]

theorem exists_factor (i : L →+* T) (j : K →+* T) (h : ∀ c, j c ∈ i.fieldRange) :
    ∃ φ : K →+* L, i.comp φ = j :=
  ⟨i.rangeRestrictFieldEquiv.symm.toRingHom.comp (j.codRestrict _ h),
    RingHom.ext fun c => congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, h c⟩)⟩

theorem isAlgebraic_map [Algebra K E] [Algebra.IsAlgebraic K E] [Algebra L T] (f : E →+* T)
    (h : ∀ c, f (algebraMap K E c) ∈ (algebraMap L T).fieldRange) (x : E) : IsAlgebraic L (f x) := by
  obtain ⟨φ, hφ⟩ := exists_factor (algebraMap L T) (f.comp (algebraMap K E)) h
  exact (Algebra.IsAlgebraic.isAlgebraic x).ringHom_of_comp_eq φ f φ.injective hφ

theorem exists_conj {R : Type} [CommRing R] [Algebra K T] [IsAlgClosure K T] {μ ν : R →+* T}
    (hμ : Function.Injective μ) (hν : Function.Injective ν)
    (hμK : (algebraMap K T).fieldRange ≤ Subfield.closure μ.range)
    (hνK : (algebraMap K T).fieldRange ≤ Subfield.closure ν.range) :
    ∃ g : T ≃+* T, ∀ x, g (μ x) = ν x := by
  have : IsDomain R := hμ.isDomain μ
  have closure {μ : R →+* T} (hμ : Function.Injective μ)
      (hK : (algebraMap K T).fieldRange ≤ Subfield.closure μ.range) :
      ∃ (_ : Algebra (FractionRing R) T) (_ : IsAlgClosure (FractionRing R) T),
        ∀ x, algebraMap (FractionRing R) T (algebraMap R _ x) = μ x := by
    let A := (IsFractionRing.lift (K := FractionRing R) hμ).toAlgebra
    rw [← IsFractionRing.lift_fieldRange (K := FractionRing R) hμ] at hK
    exact ⟨A, ⟨IsAlgClosure.isAlgClosed K, ⟨isAlgebraic_map (K := K) (.id T) fun c => hK ⟨c, rfl⟩⟩⟩,
      IsFractionRing.lift_algebraMap hμ⟩
  have conj (T' : Type) [Field T'] [Algebra (FractionRing R) T'] [IsAlgClosure (FractionRing R) T'] :
      ∃ g : T ≃+* T', ∀ x, g (μ x) = algebraMap (FractionRing R) T' (algebraMap R _ x) := by
    obtain ⟨_, _, h⟩ := closure hμ hμK
    exact ⟨IsAlgClosure.equiv (FractionRing R) T T', fun x => h x ▸ AlgEquiv.commutes _ _⟩
  obtain ⟨_, _, h⟩ := closure hν hνK
  simpa only [h] using conj T

variable {p : ℕ} [Fact p.Prime] (X : Curve p)

theorem trdeg_constants : Algebra.trdeg X.constants X.Ω = 1 := by
  have h := (trdeg_add_eq X.k X.constants (A := X.Ω)).trans (trdeg_add_eq X.k X.F (A := X.Ω)).symm
  rwa [trdeg_eq_zero (R := X.k) (A := X.constants), trdeg_eq_zero (R := X.F) (A := X.Ω),
    ConstantExtensionPlaces.trdeg_of_isCurve X.isCurve, zero_add, add_zero] at h

theorem exists_injective (l r : X.Ω →+* T) (agree : ∀ a, IsAlgebraic X.k a → l a = r a)
    (independent : ∀ a b, l a = r b → IsAlgebraic X.k a) :
    ∃ μ : X.Ω ⊗[X.constants] X.Ω →+* T, Function.Injective μ ∧ ∀ a b, μ (a ⊗ₜ b) = l a * r b := by
  have general (κ A B : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Field A] [IsAlgClosed A] [Field B]
      [Algebra κ A] [Algebra κ B] (hB : Algebra.trdeg κ B = 1) (l : A →+* T) (r : B →+* T)
      (h : ∀ c, l (algebraMap κ A c) = r (algebraMap κ B c)) (t : B) (ht : r t ∉ l.range) :
      ∃ μ : A ⊗[κ] B →+* T, Function.Injective μ ∧ ∀ a b, μ (a ⊗ₜ b) = l a * r b := by
    algebraize [l, r, l.comp (algebraMap κ A)]
    have : IsScalarTower κ B T := .of_algebraMap_eq h
    refine ⟨(ConstantExtensionPlaces.mu κ B A T).toRingHom, ConstantExtensionPlaces.IsLinearlyDisjointIn.injective fun _ _ => ConstantExtensionPlaces.li hB (t := t) ?_ ?_, fun _ _ => rfl⟩
    · exact fun a ha => minpoly.mem_range_of_degree_eq_one κ a
        (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible ha.isIntegral))
    · exact fun ha => ht (minpoly.mem_range_of_degree_eq_one A _
        (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible ha.isIntegral)))
  have : IsAlgClosed X.constants := IsAlgClosure.isAlgClosed X.k
  obtain ⟨t, ht, -⟩ := X.isCurve.finite
  refine general X.constants X.Ω X.Ω (trdeg_constants X) l r
    (fun c => agree c (mem_algebraicClosure_iff.1 c.2)) (algebraMap X.F X.Ω t) fun ⟨a, h⟩ => ht ?_
  have ha := independent _ _ h
  rwa [r.injective ((agree a ha).symm.trans h), isAlgebraic_algebraMap_iff (RingHom.injective _)] at ha

theorem exists_extension [IsAlgClosed T] (l : X.Ω →+* T) (i : X.F →+* T)
    (h : ∀ c, l (algebraMap X.k X.Ω c) = i (algebraMap X.k X.F c)) :
    ∃ r : X.Ω →+* T, (∀ f, r (algebraMap X.F X.Ω f) = i f) ∧ ∀ a, IsAlgebraic X.k a → l a = r a := by
  algebraize [i, i.comp (algebraMap X.k X.F)]
  let r : X.Ω →ₐ[X.F] T := IsAlgClosed.lift
  let j : X.constants →ₐ[X.k] T := (r.restrictScalars X.k).comp X.constants.val
  let _ := j.toRingHom.toAlgebra
  have : IsScalarTower X.k X.constants T := .of_algebraMap_eq fun c => (j.commutes c).symm
  let l' : X.Ω →ₐ[X.k] T := ⟨l, h⟩
  obtain ⟨σ, hσ⟩ := X.restrictConstants_surjective (l'.restrictNormal' X.constants)
  refine ⟨(r.comp σ.toAlgHom).toRingHom, (r.comp σ.toAlgHom).commutes, fun a ha => ?_⟩
  lift a to X.constants using mem_algebraicClosure_iff.2 ha
  change l a = r (σ a)
  rw [← coe_restrictConstants, hσ]
  exact (l'.restrictNormal_commutes X.constants a).symm

end Embeddings

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
