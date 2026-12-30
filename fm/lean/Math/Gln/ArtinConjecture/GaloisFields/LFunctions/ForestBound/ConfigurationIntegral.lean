import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.IteratedIntegralBound
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.A6Rest

theorem finsum_le_Phi {m : ℕ} {Kd : Type*} (KP : Kd → Prop) (rg : Kd → Set ℝ) (hrg : ∀ k, MeasurableSet (rg k))
    (C : (Fin m → Kd) → Prop) (hC : ∀ κ, C κ → ∀ a, KP (κ a)) (f : (Fin m → Kd) → (Fin m → ℝ) → ℂ) :
    ‖∑ᶠ (κ : Fin m → Kd) (_ : C κ), ∫ t in Set.univ.pi (fun a => rg (κ a)), f κ t‖ₑ ≤
      Phi (fun k : {k // KP k} => volume.restrict (rg k.1)) m (fun ξ =>
        if ∀ a, (ξ a).2 ∈ rg (ξ a).1.1 then ‖f (fun a => (ξ a).1.1) (fun a => (ξ a).2)‖ₑ else 0) := by
  set F : (Fin m → Kd) → ℂ := fun κ => ∫ t in Set.univ.pi (fun a => rg (κ a)), f κ t
  have e0 : (∑ᶠ (κ : Fin m → Kd) (_ : C κ), F κ) = ∑ᶠ κ, if C κ then F κ else 0 :=
    finsum_congr fun κ => finsum_eq_if
  rw [e0]
  have h1 : ‖∑ᶠ κ, if C κ then F κ else 0‖ₑ ≤ ∑' κ, ‖if C κ then F κ else 0‖ₑ := by
    by_cases hfin : (Function.support fun κ => if C κ then F κ else 0).Finite
    · rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
      exact (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum _)
    · rw [finsum_of_infinite_support hfin]; simp
  refine h1.trans ?_
  have h2 : ∑' κ, ‖if C κ then F κ else 0‖ₑ ≤ ∑' κ, {κ : Fin m → Kd | ∀ a, KP (κ a)}.indicator (fun κ => ‖F κ‖ₑ) κ := by
    refine ENNReal.tsum_le_tsum fun κ => ?_
    by_cases hκ : C κ
    · rw [if_pos hκ, Set.indicator_of_mem (show κ ∈ {κ : Fin m → Kd | ∀ a, KP (κ a)} from hC κ hκ)]
    · rw [if_neg hκ]; simp
  refine h2.trans ?_
  rw [← tsum_subtype]
  let e : (Fin m → {k // KP k}) ≃ {κ : Fin m → Kd | ∀ a, KP (κ a)} :=
    { toFun := fun κ' => ⟨fun a => (κ' a).1, fun a => (κ' a).2⟩
      invFun := fun κ => fun a => ⟨κ.1 a, κ.2 a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq]
  unfold Phi
  refine ENNReal.tsum_le_tsum fun κ' => ?_
  have hS : MeasurableSet (Set.univ.pi fun a => rg (κ' a).1) := MeasurableSet.univ_pi fun a => hrg _
  have hμ : (volume.restrict (Set.univ.pi fun a => rg (κ' a).1) : Measure (Fin m → ℝ)) =
      Measure.pi fun a => volume.restrict (rg (κ' a).1) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  change ‖∫ t in Set.univ.pi (fun a => rg (κ' a).1), f (fun a => (κ' a).1) t‖ₑ ≤ _
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  rw [hμ.symm]
  rw [← lintegral_indicator hS, ← lintegral_indicator hS]
  congr 1; funext t
  by_cases ht : t ∈ Set.univ.pi fun a => rg (κ' a).1
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    simp only
    rw [if_pos (by simpa using ht)]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
end ArtinGaloisProofs.A6Rest
