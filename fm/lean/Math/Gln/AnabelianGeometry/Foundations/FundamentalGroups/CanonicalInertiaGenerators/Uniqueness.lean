import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootsInTower

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

def CanonicalGeneratorUniqueOfRoots : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    PtNorm a → ∀ (z : ℕ → k), twRoots k l z → ∀ (i : Fin n) (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)), GenusZeroSpecialisation.Over l a (a i) W →
    ∀ si si' : MarkedLineGaloisGroup l a, (∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (z m) W si) → (∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (z m) W si') → si = si'

theorem canonicalGeneratorUniqueOfRoots_holds : CanonicalGeneratorUniqueOfRoots := by
  intro k _ l n a hk hl hl0 _ z hz i W _ si si' hs hs'
  haveI := hk
  have hb := towerBase_ratFunc (k' := k) l hl hl0
  have h := canonical_inertia_generators k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a) hb z hz W
  have c : ∀ s : MarkedLineGaloisGroup l a, (∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (z m) W s) → twCan z W s := fun s hs =>
    ⟨(hs 0).1, fun V hV t ht b m y hy hv => (hs b).2 V hV t ht m y hy hv⟩
  exact h.1.unique (c si hs) (c si' hs')

end G
end PadicSections
