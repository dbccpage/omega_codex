import Gln.ArtinConjecture.AllFields.GaloisPoints.NormalityAndFlatness
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TameFieldsSpan.TameFieldsSpan
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.LetterSelection.Letters
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}

structure GPt.IsTame {R : Type} [CommRing R] (P : GPt F n R) (ξ : Derivation ℤ R R) : Prop where
  t : ∀ j, ξ (P.t j) = 0
  mapsTrivialityIdeal : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ a ∈ P.trivialityIdeal g, ξ a ∈ P.trivialityIdeal g

theorem Clean.span_tame (h : Clean n b S) (f : IsFree ∅ z) (hd : ∀ v, Wild v → z.pt.Distinct v) {d} (hm : d ∈ (upt n b S).fib z.f ∅) :
    d.1 ∈ Submodule.span z.k {d | ∃ ξ, (upt n b S).IsTame ξ ∧ d = z.f ∘ ξ} :=
  Submodule.span_mono (by rintro _ ⟨ξ, a, c, e⟩; exact ⟨ξ, ⟨a, c⟩, e⟩) (ArtinAllFieldsProofs.YLetters1.span_tame h f hd hm)

theorem Clean.eventually_letters {A} (h : Clean n (.std F A) S) {r : Type} [Fintype r] [DecidableEq r] (g : r → F.G) :
    ∀ᶠ T in big F, ∀ le : S ≤ T, ∃ (u : r → F.G) (ξ : r × Fin (n + 1) × Fin (n + 1) → Derivation ℤ (Y n (.std F A) T) (Y n (.std F A) T)),
      (∀ s, u s ∈ Subgroup.closure (inertiaOff F.G S.set)) ∧ (∀ a, (upt n (.std F A) T).IsTame (ξ a)) ∧
      lower n _ le (Matrix.of fun a c : r × Fin (n + 1) × Fin (n + 1) =>
        ξ a (((upt n (.std F A) T).x (g c.1 * u c.1)).y c.2.1 c.2.2)).det ∉ I0 n (.std F A) S := by
  classical
  exact ArtinAllFieldsProofs.YLetters2.eventually_letters h (fun w => by simp [Frame.deg_std]) g (fun T ξ => (upt n (.std F A) T).IsTame ξ)
    (fun T hT y f hd d hm => hT.span_tame f hd hm)

end ArtinAllFields.Gal
