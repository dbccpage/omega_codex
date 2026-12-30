import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.Defs

namespace PadicSections
namespace G

def IsAdditiveActionCocycle {P M : Type} [Group P] [AddCommGroup M] (act : P → M →+ M) (c : P → M) : Prop :=
  ∀ x y, c (x * y) = c x + act x (c y)

def FiltrationStepCorrection : Prop :=
  ∀ (A P M : Type) [Group A] [TopologicalSpace A] [Group P] [AddCommGroup M] (F : PshFilt A)
    (j : ℕ) (nu : F.K j →* Multiplicative M), Function.Surjective nu →
    (∀ a : F.K j, nu a = 1 ↔ (a : A) ∈ F.K (j + 1)) →
    ∀ (r r' : P →* A) (act : P → M →+ M)
      (hn : ∀ x (a : A), a ∈ F.K j → r x * a * (r x)⁻¹ ∈ F.K j),
      (∀ x (a : F.K j), nu ⟨r x * a * (r x)⁻¹, hn x a a.2⟩ =
        Multiplicative.ofAdd (act x (Multiplicative.toAdd (nu a)))) →
      ∀ (hd : ∀ x, r' x * (r x)⁻¹ ∈ F.K j) (adm : (P → M) → Prop),
      adm (fun x => Multiplicative.toAdd (nu ⟨r' x * (r x)⁻¹, hd x⟩)) →
      (∀ c, adm c → IsAdditiveActionCocycle act c → ∃ m, ∀ x, c x = act x m - m) →
      ∃ ka ∈ F.K j, ∀ x, r' x * (pshConj ka r x)⁻¹ ∈ F.K (j + 1)

def CocycleInflationRestriction : Prop :=
  ∀ (P M : Type) [Group P] [AddCommGroup M] (N : Subgroup P), N.Normal → ∀ (ph : P),
    (∀ x : P, ∃ g ∈ N, ∃ s : ℤ, x = g * ph ^ s) →
    ∀ (act : P → M →+ M), act 1 = AddMonoidHom.id M →
      (∀ x y m, act (x * y) m = act x (act y m)) →
      (∀ m, (∀ g ∈ N, act g m = m) → m = 0) →
      ∀ (adm : (P → M) → Prop), (∀ c m, adm c → adm (fun x => c x - (act x m - m))) →
      (∀ c, adm c → IsAdditiveActionCocycle act c → ∃ m, ∀ g ∈ N, c g = act g m - m) →
      ∀ c, adm c → IsAdditiveActionCocycle act c → ∃ m, ∀ x, c x = act x m - m

end G
end PadicSections
