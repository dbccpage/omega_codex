import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.FiniteFormLemmas

namespace PadicSections
namespace G

def PermHomOfStableFinset {E A : Type} [Field E] [Field A] [Algebra E A] (T : Finset A)
    (hT : ∀ g : GaloisClosureAutGroup E A, ∀ a ∈ T, g a ∈ T) : GaloisClosureAutGroup E A →* Equiv.Perm T where
  toFun g := ⟨fun a => ⟨g a, hT g a a.2⟩, fun a => ⟨g.symm a, hT g.symm a a.2⟩,
    fun a => Subtype.ext (g.symm_apply_apply a), fun a => Subtype.ext (g.apply_symm_apply a)⟩
  map_one' := by ext; rfl
  map_mul' := by intro g h; ext; rfl

theorem permHomOfStableFinset_eq {E A : Type} [Field E] [Field A] [Algebra E A] {T : Finset A}
    {hT : ∀ g : GaloisClosureAutGroup E A, ∀ a ∈ T, g a ∈ T} {g h : GaloisClosureAutGroup E A} (e : ∀ a ∈ T, g a = h a) :
    PermHomOfStableFinset T hT g = PermHomOfStableFinset T hT h := by
  ext a
  exact e a a.2

theorem permHomOfStableFinset_app {E A : Type} [Field E] [Field A] [Algebra E A] {T : Finset A}
    {hT : ∀ g : GaloisClosureAutGroup E A, ∀ a ∈ T, g a ∈ T} {g h : GaloisClosureAutGroup E A}
    (e : PermHomOfStableFinset T hT g = PermHomOfStableFinset T hT h) : ∀ a ∈ T, g a = h a := by
  intro a ha
  exact congrArg (fun σ : Equiv.Perm T => ((σ ⟨a, ha⟩ : T) : A)) e

theorem permHomOfStableFinset_one {E A : Type} [Field E] [Field A] [Algebra E A] {T : Finset A}
    {hT : ∀ g : GaloisClosureAutGroup E A, ∀ a ∈ T, g a ∈ T} {g : GaloisClosureAutGroup E A} (e : ∀ a ∈ T, g a = a) :
    PermHomOfStableFinset T hT g = 1 := by
  rw [← (PermHomOfStableFinset T hT).map_one]
  exact permHomOfStableFinset_eq (fun a ha => by rw [e a ha]; rfl)

end G
end PadicSections
