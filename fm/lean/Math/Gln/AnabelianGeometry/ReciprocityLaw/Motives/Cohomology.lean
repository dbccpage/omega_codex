import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.MainPart04

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
open ProPGrothendieck ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.FreeCase

def Kummer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] [IsAlgClosed F], Nonempty (k →+* PadicAlgCl p) →
    (∀ (L L' : Type) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (e : L →ₐ[k] L'),
      FW.Fn k L → FW.Fn k L' → ∃ U, Up (k := k) e.toRingHom U) ∧
    ∃ (b : ∀ C : IntermediateField k F, PadicH1OfSubfield p C →+ FW.Pic k C) (χ : RingAut k → ℚ_[p]ˣ),
      (∀ g, χ g = Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom (cyclotomicCharacter k p g)) ∧
      ∀ C, Cv C ∅ →
        (∃ (w : ℕ) (e : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] PadicH1OfSubfield p C), ∀ v, b C (e v) = 0 ↔ ∀ i, ‖v i‖ ≤ 1) ∧
        (∀ x (n : ℕ), p ^ n • x = 0 → x ∈ (b C).range) ∧ ∀ a : ConstantPreservingAutomorphisms k F,
          (∀ s : RingAut C, (∀ z : C, a.1.1 z = s z) → ∃ U, Up s.symm.toRingHom U ∧
            ∀ v v', CarriesFunctionTo a.1.1 v.1 v'.1 → b C (χ a.1.2 • v') = U (b C v)) ∧
          ∀ (X : IntermediateField k F) (e : C →ₐ[k] X) U, Cv X ∅ → a.1.2 = 1 →
            (∀ z : C, a.1.1 z = e z) → Up e.toRingHom U →
            ∃ d ≠ (0 : ℕ), ∀ v v', CarriesFunctionTo a.1.1 v.1 v'.1 → U (b X v') = d • b C v

def CohomologyTrace : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K k Γ : Type) [Field K] [NumberField K] [Field k] [Algebra K k]
    [IsAlgClosure K k] [Group Γ] [TopologicalSpace Γ] [MeasureValuedCocycles.Pf Γ] (π : Γ →* k ≃ₐ[K] k)
    (f : Γ → ℚ_[ℓ]), Continuous π → IsOpen (π.range : Set (k ≃ₐ[K] k)) →
    IsCorrespondenceTrace (fun γ => (π γ).toRingEquiv) f →
    MonodromyTensorLemmas.IsCorrespondenceTrace₂ (fun γ => ⇑(π γ)) fun γ => algebraMap ℚ_[ℓ] ℂ_[ℓ]
      (f γ / ((cyclotomicCharacter k ℓ (π γ).toRingEquiv : ℤ_[ℓ]) : ℚ_[ℓ]))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
