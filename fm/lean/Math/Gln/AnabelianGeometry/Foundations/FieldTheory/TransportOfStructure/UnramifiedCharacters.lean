import Gln.AnabelianGeometry.Foundations.FieldTheory.TransportOfStructure.Subgroups
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.Statements

namespace PadicSections
namespace G

section UnramifiedCharTransport
variable {E A A' : Type} [Field E] [Field A] [Field A'] [Algebra E A] [Algebra E A']
variable (φ : A ≃ₐ[E] A') (p : ℕ)

theorem conjByFieldIso_ne_one_iff (g : GaloisClosureAutGroup E A) : ConjByFieldIso φ g ≠ 1 ↔ g ≠ 1 :=
  (map_ne_one_iff (ConjByFieldIso φ) (ConjByFieldIso φ).injective)

theorem unr_back {M₀ : Type} [Monoid M₀] (N : Subgroup (GaloisClosureAutGroup E A))
    (x : GaloisClosureAutGroup E A) (χ : GeometricSpanWith p (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x) →* M₀)
    (hχ : (∀ h : GeometricSpanWith p (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x), (h : GaloisClosureAutGroup E A') ∈ SubgroupConjByFieldIso φ N → χ h = 1) ∧
      ∀ h : GeometricSpanWith p (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x), ∀ W : ValuationSubring A', W ≠ ⊤ →
        IsInertiaElement (h : GaloisClosureAutGroup E A') W → χ h = 1) :
    (∀ h : GeometricSpanWith p N x, (h : GaloisClosureAutGroup E A) ∈ N → (χ.comp (GeometricSpanCongr φ p N x).toMonoidHom) h = 1) ∧
      ∀ h : GeometricSpanWith p N x, ∀ W : ValuationSubring A, W ≠ ⊤ →
        IsInertiaElement (h : GaloisClosureAutGroup E A) W → (χ.comp (GeometricSpanCongr φ p N x).toMonoidHom) h = 1 :=
  ⟨fun h hN => hχ.1 (GeometricSpanCongr φ p N x h) ((subgroupConjByFieldIso_mem φ N h).mpr hN),
    fun h W hW hI => hχ.2 (GeometricSpanCongr φ p N x h) (ValuationSubringImageUnderIso φ W) ((valuationSubringImageUnderIso_top φ W).not.mpr hW)
      ((isInertiaElement_conjByFieldIso_iff φ h W).mpr hI)⟩

theorem unr_fwd {M₀ : Type} [Monoid M₀] (N : Subgroup (GaloisClosureAutGroup E A))
    (x : GaloisClosureAutGroup E A) (χ : GeometricSpanWith p N x →* M₀)
    (hχ : (∀ h : GeometricSpanWith p N x, (h : GaloisClosureAutGroup E A) ∈ N → χ h = 1) ∧
      ∀ h : GeometricSpanWith p N x, ∀ W : ValuationSubring A, W ≠ ⊤ →
        IsInertiaElement (h : GaloisClosureAutGroup E A) W → χ h = 1) :
    (∀ h : GeometricSpanWith p (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x), (h : GaloisClosureAutGroup E A') ∈ SubgroupConjByFieldIso φ N →
        (χ.comp (GeometricSpanCongr φ p N x).symm.toMonoidHom) h = 1) ∧
      ∀ h : GeometricSpanWith p (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x), ∀ W : ValuationSubring A', W ≠ ⊤ →
        IsInertiaElement (h : GaloisClosureAutGroup E A') W → (χ.comp (GeometricSpanCongr φ p N x).symm.toMonoidHom) h = 1 := by
  constructor
  · intro h' hN
    obtain ⟨h, rfl⟩ := (GeometricSpanCongr φ p N x).surjective h'
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact hχ.1 h ((subgroupConjByFieldIso_mem φ N h).mp hN)
  · intro h' W' hW hI
    obtain ⟨h, rfl⟩ := (GeometricSpanCongr φ p N x).surjective h'
    obtain ⟨W, rfl⟩ := valuationSubringImageUnderIso_surj φ W'
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact hχ.2 h W ((valuationSubringImageUnderIso_top φ W).not.mp hW) ((isInertiaElement_conjByFieldIso_iff φ h W).mp hI)

theorem killedByUnramifiedChars_conjByFieldIso (r : ℕ) (x : GaloisClosureAutGroup E A) (hK : KilledByUnramifiedChars p r x) :
    KilledByUnramifiedChars p r (ConjByFieldIso φ x) := by
  intro N' hN' χ hχ
  obtain ⟨N, rfl⟩ := subgroupConjByFieldIso_surj φ N'
  exact hK N ((isOpenNormalGalois_subgroupConjByFieldIso_iff φ N).mp hN') _ (unr_back φ p N x χ hχ)

def PowerRelationKilledInClosure (r : ℕ) [Fact r.Prime] (E A : Type) [Field E] [Field A] [Algebra E A] : Prop :=
  ∀ x y : GaloisClosureAutGroup E A, x ∈ GeometricAutSubgroup p E A → x ≠ 1 → IsProPrimeElement r x →
    ∀ a : ℤ_[r], IsUnit a → (∀ n : ℕ, 1 ≤ n → a ^ n ≠ 1) → IsConjugateAdicPower r x y a → KilledByUnramifiedChars p r x

include φ in
theorem powerRelationKilledInClosure_of_fieldIso (r : ℕ) [Fact r.Prime] (h : PowerRelationKilledInClosure p r E A) :
    PowerRelationKilledInClosure p r E A' := by
  intro x' y' hx h1 hr a ha hroot hrel
  obtain ⟨x, rfl⟩ := conjByFieldIso_surj φ x'
  obtain ⟨y, rfl⟩ := conjByFieldIso_surj φ y'
  exact killedByUnramifiedChars_conjByFieldIso φ p r x (h x y ((conjByFieldIso_mem_geometricGroup_iff φ p x).mp hx) ((conjByFieldIso_ne_one_iff φ x).mp h1)
    ((proPrime_conjByFieldIso_iff φ r x).mp hr) a ha hroot ((powerRelation_conjByFieldIso_iff φ r x y a).mp hrel))

end UnramifiedCharTransport

end G
end PadicSections
