import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData

namespace PadicSections
namespace G
namespace KoenigIsomorphisms

open LabelledGroupData

def KoenigLemmaForIsomorphisms : Prop :=
  ∀ (Q : Type) [Group Q] (D D' : ℕ → Dat Q), (∀ N, Finite (D N).Gp) → (∀ N, Finite (D' N).Gp) →
    ∀ (π : ∀ N, (D (N + 1)).Gp →* (D N).Gp) (π' : ∀ N, (D' (N + 1)).Gp →* (D' N).Gp),
    (∀ N, ∀ e ∈ IsoSet (D (N + 1)) (D' (N + 1)), ∃ e' ∈ IsoSet (D N) (D' N),
      ∀ x, e' (π N x) = π' N (e x)) →
    (∀ N, (IsoSet (D N) (D' N)).Nonempty) →
    ∃ e : ∀ N, (D N).Gp ≃* (D' N).Gp, (∀ N, e N ∈ IsoSet (D N) (D' N)) ∧
      ∀ N x, e N (π N x) = π' N (e (N + 1) x)

end KoenigIsomorphisms
end G
end PadicSections
