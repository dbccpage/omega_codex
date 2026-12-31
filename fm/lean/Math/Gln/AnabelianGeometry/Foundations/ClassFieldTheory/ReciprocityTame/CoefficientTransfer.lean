import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def TameReciprocityClosure : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (et : HE.GK K →* (HE.Cl K)ˣ),
    IsOpen ((et.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ M, HE.below w ≠ x.1) →
      ∀ i, HE.InertAt i w → et i = 1) →
    (∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ g, et g ^ n = 1) →
    ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M, v.1.valuation (a - 1) < 1) →
      ∏ x ∈ D.support, et (frX x) ^ D x = 1

theorem tameReciprocity_of_closure (hC : TameReciprocityClosure) : TameCharacterReciprocity := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK M et hop hin hord a D ha hD haM
  obtain ⟨n, hn0, hpn, hn⟩ := hord
  have : NeZero n := ⟨hn0.ne'⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : NeZero (n : K) := ⟨by rw [Ne, CharP.cast_eq_zero_iff K p]; exact hpn⟩
  have : NeZero (n : ℚ_[l]) := ⟨by exact_mod_cast hn0.ne'⟩
  have hc1 : Nat.card (rootsOfUnity n (PadicAlgCl l)) = n :=
    HasEnoughRootsOfUnity.natCard_rootsOfUnity _ n
  have hc2 : Nat.card (rootsOfUnity n (HE.Cl K)) = n :=
    HasEnoughRootsOfUnity.natCard_rootsOfUnity _ n
  let e : rootsOfUnity n (PadicAlgCl l) ≃* rootsOfUnity n (HE.Cl K) :=
    mulEquivOfCyclicCardEq (hc1.trans hc2.symm)
  let r : HE.GK K →* rootsOfUnity n (PadicAlgCl l) :=
    et.codRestrict (rootsOfUnity n (PadicAlgCl l)) (fun g => by
      rw [mem_rootsOfUnity]; exact hn g)
  let et' : HE.GK K →* (HE.Cl K)ˣ := (rootsOfUnity n (HE.Cl K)).subtype.comp (e.toMonoidHom.comp r)
  have hker : et.ker ≤ et'.ker := fun g hg => by
    rw [MonoidHom.mem_ker] at hg ⊢
    have : r g = 1 := Subtype.ext hg
    simp [et', this]
  have key := hC p hp ka K hK M et' (Subgroup.isOpen_mono hker hop)
    (fun w hw hwM i hi => by
      have : r i = 1 := Subtype.ext (hin w hw hwM i hi)
      simp [et', this])
    ⟨n, hn0, hpn, fun g => by
      show (((e (r g)) : (HE.Cl K)ˣ)) ^ n = 1
      exact (mem_rootsOfUnity n (e (r g) : (HE.Cl K)ˣ)).1 (e (r g)).2⟩ a D ha hD haM
  have h2 : ∏ x ∈ D.support, r (frX x) ^ D x = 1 := by
    apply e.injective
    apply Subtype.ext
    rw [map_one, map_prod]
    simpa [et', map_zpow] using key
  have := congrArg (fun z : rootsOfUnity n (PadicAlgCl l) => (z : (PadicAlgCl l)ˣ)) h2
  simpa [r] using this

end FunctionFieldLFunctionRoots
end G
end PadicSections
