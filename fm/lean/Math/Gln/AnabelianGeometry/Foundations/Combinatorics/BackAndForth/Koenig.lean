import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.KoenigStatement
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.KoenigInverseLimit

namespace PadicSections
namespace G
namespace KoenigIsomorphismsProof

open LabelledGroupData KoenigIsomorphisms

theorem koenig_holds : KoenigLemmaForIsomorphisms := by
  intro Q _ D D' hD hD' π π' hdesc hne
  let X : ℕ → Type := fun N => IsoSet (D N) (D' N)
  have hf : ∀ N, Finite (X N) := fun N => by
    have := hD N
    have := hD' N
    have : Finite ((D N).Gp ≃* (D' N).Gp) :=
      Finite.of_injective (fun e : (D N).Gp ≃* (D' N).Gp => (e : (D N).Gp → (D' N).Gp))
        DFunLike.coe_injective
    exact Subtype.finite
  have hn : ∀ N, Nonempty (X N) := fun N => (hne N).to_subtype
  let f : ∀ N, X (N + 1) → X N := fun N e =>
    ⟨Classical.choose (hdesc N e.1 e.2), (Classical.choose_spec (hdesc N e.1 e.2)).1⟩
  obtain ⟨s, hs⟩ := KoenigInverseSequence.exists_compatible_sequence_of_finite X f
  refine ⟨fun N => (s N).1, fun N => (s N).2, fun N x => ?_⟩
  have h := (Classical.choose_spec (hdesc N (s (N + 1)).1 (s (N + 1)).2)).2 x
  have e1 : (f N (s (N + 1))).1 = (s N).1 := congrArg Subtype.val (hs N)
  show (s N).1 (π N x) = π' N ((s (N + 1)).1 x)
  rw [← e1]
  exact h

end KoenigIsomorphismsProof
end G
end PadicSections
