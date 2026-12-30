import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.SupportBijection

namespace PadicSections
namespace G
open B

def SupportPreservingIsoMonomialZMod : Prop :=
  ∀ (X X' : Type) [Infinite X] [Infinite X'] (l : ℕ) [Fact l.Prime]
    (ab : SumZeroFinsupp X (ZMod l) ≃+ SumZeroFinsupp X' (ZMod l)),
    (∀ v w : SumZeroFinsupp X (ZMod l), (v : X →₀ ZMod l).support ⊆ (w : X →₀ ZMod l).support ↔
        (ab v : X' →₀ ZMod l).support ⊆ (ab w : X' →₀ ZMod l).support) →
    ∃ (be : X ≃ X') (u : ZMod l), u ≠ 0 ∧
      ∀ v : SumZeroFinsupp X (ZMod l), (ab v : X' →₀ ZMod l) = u • Finsupp.mapDomain be (v : X →₀ ZMod l)

section Lev
variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F']

theorem aOut_of_l (l : ℕ) [Fact l.Prime] (R : F → F' → Prop) (h5 : SupportPreservingIsoMonomialZMod)
    [Infinite (HPlace k F)] [Infinite (HPlace k' F')]
    (hL : DegreeZeroDivisorModIso (k := k) (k' := k') l R) (hS : DivisorIsoKeepsSupports (k := k) (k' := k') l R) :
    PlaceBijectionDivisorUnit (k := k) (k' := k') l R := by
  obtain ⟨ab, hab⟩ := hL
  obtain ⟨be, u, hu, hbe⟩ := h5 _ _ l ab (hS ab hab)
  refine ⟨be, u, hu, fun f f' D D' hR hD hD' => ?_⟩
  obtain ⟨v, hv, hv'⟩ := hab f f' D D' hR hD hD'
  rw [← hv', hbe v, hv]

end Lev
end G
end PadicSections
