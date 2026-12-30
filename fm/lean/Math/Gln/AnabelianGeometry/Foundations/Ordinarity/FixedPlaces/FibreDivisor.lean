import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.FixedPlaces.PlacesAndDivisors

universe u

namespace PadicSections
namespace O

open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

noncomputable def ChosenDivisorOf (f : F) : HDiv k F := Classical.epsilon (IsDivOf k F f)

theorem isDivOf_chosenDivisorOf (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {f : F}
    (hf : f ≠ 0) : IsDivOf k F f (ChosenDivisorOf f) :=
  Classical.epsilon_spec (hdiv f hf)

theorem isDivOf_map_divisor_push (s : ConstantPreservingAut₃ k F) {h : F} {D : HDiv k F} (hD : IsDivOf k F h D) :
    IsDivOf k F (s.σ h) (HDiv.push s D) := fun W t ht => by
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V _ (IsUnif.of_push s V ht)

section
variable (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
  (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
  {P0 : HPlace k F} {n : ℤ} (hn : 1 ≤ n) {w : F} (hw1 : InL (Finsupp.single P0 n) w)
  (hw0 : ¬ InL (Finsupp.single P0 (n - 1)) w)
include hu hdiv hn hw1 hw0

omit hu hn in
theorem chosenDivisorOf_apply_pole : (ChosenDivisorOf w : HDiv k F) P0 = -n := by
  classical
  have hne : w ≠ 0 := by
    rintro rfl
    exact hw0 fun V t ht => by simp
  have hD := isDivOf_chosenDivisorOf hdiv hne
  obtain ⟨V, t, ht, hV⟩ : ∃ V t, IsUnif V t ∧
      ¬ V.1.valuation w ≤ V.1.valuation t ^ (-(Finsupp.single P0 (n - 1) : HDiv k F) V) := by
    by_contra h
    push Not at h
    exact hw0 h
  by_cases hVP : V = P0
  · subst hVP
    have a := hw1 V t ht
    rw [valuation_le_uniformizer_zpow_iff₃ V ht hD] at a hV
    rw [Finsupp.single_eq_same] at a hV
    omega
  · exfalso
    apply hV
    have a := hw1 V t ht
    rwa [Finsupp.single_apply, if_neg (fun h => hVP h.symm), neg_zero] at a ⊢

theorem one_lt_valuation_pole_and_le_one_elsewhere : w ≠ 0 ∧ 1 < P0.1.valuation w ∧
    ∀ V : HPlace k F, V ≠ P0 → V.1.valuation w ≤ 1 := by
  classical
  have hle : ∀ V : HPlace k F, V ≠ P0 → V.1.valuation w ≤ 1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hu V
    have := hw1 V t ht
    rwa [Finsupp.single_apply, if_neg (fun h => hV h.symm), neg_zero, zpow_zero] at this
  have hne : w ≠ 0 := by
    rintro rfl
    exact hw0 fun V t ht => by simp
  refine ⟨hne, ?_, hle⟩
  have hD := isDivOf_chosenDivisorOf hdiv hne
  obtain ⟨V, t, ht, hV⟩ : ∃ V t, IsUnif V t ∧
      ¬ V.1.valuation w ≤ V.1.valuation t ^ (-(Finsupp.single P0 (n - 1) : HDiv k F) V) := by
    by_contra h
    push Not at h
    exact hw0 h
  by_cases hVP : V = P0
  · subst hVP
    have a := hw1 V t ht
    rw [valuation_le_uniformizer_zpow_iff₃ V ht hD] at a hV
    rw [Finsupp.single_eq_same] at a hV
    have b : ¬ (V.1.valuation w ≤ V.1.valuation t ^ (0 : ℤ)) := by
      rw [valuation_le_uniformizer_zpow_iff₃ V ht hD]; omega
    rw [zpow_zero] at b
    exact not_le.1 b
  · exfalso
    apply hV
    rw [Finsupp.single_apply, if_neg (fun h => hVP h.symm), neg_zero, zpow_zero]
    exact hle V hVP

end

end O
end PadicSections
