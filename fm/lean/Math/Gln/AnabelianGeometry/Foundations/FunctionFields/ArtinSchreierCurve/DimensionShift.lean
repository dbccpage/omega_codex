import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.GenusUpperBound
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.NonSpecialPlaces

namespace PadicSections
namespace H

open PadicSections.B

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem degreeOnePlaces_deg_single (hdeg : ∀ V : HPlace E FE, V.deg = 1) (V : HPlace E FE) (n : ℤ) :
    HDiv.deg (Finsupp.single V n) = n := by
  rw [HDiv.deg, Finsupp.sum_single_index (by simp), hdeg]
  simp

theorem degreeOnePlaces_deg_add (D D' : HDiv E FE) : HDiv.deg (D + D') = HDiv.deg D + HDiv.deg D' :=
  map_add (degHom E FE) D D'

theorem degreeOnePlaces_deg_sub (D D' : HDiv E FE) : HDiv.deg (D - D') = HDiv.deg D - HDiv.deg D' :=
  map_sub (degHom E FE) D D'

theorem degreeOnePlaces_single_step {g : ℤ} (hg : IsGenus E FE g) (hdeg : ∀ V : HPlace E FE, V.deg = 1)
    (V : HPlace E FE) (n : ℕ) (D : HDiv E FE) :
    Module.finrank E (LSp (D + Finsupp.single V (n : ℤ))) ≤ Module.finrank E (LSp D) + n := by
  induction n generalizing D with
  | zero =>
    have e0 : D + Finsupp.single V ((0 : ℕ) : ℤ) = D := by
      rw [Nat.cast_zero, Finsupp.single_zero, add_zero]
    rw [e0]
    omega
  | succ n ih =>
    have h1 := PadicSections.V.LocCh_le_succ hg (D + Finsupp.single V (n : ℤ)) V (hdeg V)
    have e : D + Finsupp.single V ((n + 1 : ℕ) : ℤ) =
        D + Finsupp.single V (n : ℤ) + Finsupp.single V 1 := by
      rw [add_assoc, ← Finsupp.single_add]
      push_cast
      rfl
    rw [e]
    have := ih D
    omega

theorem degreeOnePlaces_mono_bound {g : ℤ} (hg : IsGenus E FE g) (hdeg : ∀ V : HPlace E FE, V.deg = 1) :
    ∀ A : HDiv E FE, 0 ≤ A → ∀ D : HDiv E FE,
      (Module.finrank E (LSp (D + A)) : ℤ) ≤ Module.finrank E (LSp D) + HDiv.deg A := by
  intro A
  refine Finsupp.induction A ?_ ?_
  · intro _ D
    have e0 : D + (0 : HDiv E FE) = D := add_zero D
    rw [e0]
    simp [HDiv.deg]
  · intro a b f haf hb ih hA D
    have hfa : f a = 0 := Finsupp.notMem_support_iff.1 haf
    have hb0 : 0 ≤ b := by
      have := (Finsupp.le_def.1 hA) a
      simpa [hfa] using this
    have hf0 : 0 ≤ f := by
      rw [Finsupp.le_def]
      intro V
      by_cases hV : V = a
      · subst hV; rw [hfa]; simp
      · have := (Finsupp.le_def.1 hA) V
        simpa [Finsupp.single_apply, Ne.symm hV] using this
    obtain ⟨nb, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
    have h1 := ih hf0 (D + Finsupp.single a (nb : ℤ))
    have h2 := degreeOnePlaces_single_step hg hdeg a nb D
    rw [← add_assoc, degreeOnePlaces_deg_add, degreeOnePlaces_deg_single hdeg]
    omega

theorem degreeOnePlaces_unif_ne (V : HPlace E FE) {t : FE} (ht : IsUnif V t) :
    V.1.valuation t ≠ 0 := by
  have hx : ∃ x, x ∉ V.1 := by
    by_contra h
    rw [not_exists] at h
    exact V.2.2 (top_unique fun x _ => not_not.1 (h x))
  obtain ⟨x, hx⟩ := hx
  have hxv : 1 < V.1.valuation x := by rw [← not_le, V.1.valuation_le_one_iff]; exact hx
  have hx0 : V.1.valuation x ≠ 0 := ne_of_gt (zero_lt_one.trans hxv)
  have h1 : V.1.valuation x⁻¹ < 1 := by
    rw [map_inv₀]; exact (inv_lt_one₀ (zero_lt_iff.2 hx0)).2 hxv
  have h2 := ht.2 _ h1
  intro h0
  rw [h0, map_inv₀] at h2
  exact inv_ne_zero hx0 (le_antisymm h2 zero_le)

theorem degreeOnePlaces_shift {g : ℤ} (hg : IsGenus E FE g) (f : FE) (hf : f ≠ 0) (Df : HDiv E FE)
    (hDf : IsDivOf E FE f Df) (D : HDiv E FE) :
    Module.finrank E (LSp (D - Df)) ≤ Module.finrank E (LSp D) := by
  have hfin := (hg.1 D).1
  let φ : FE →ₗ[E] FE := LinearMap.mulLeft E f⁻¹
  have hinj : Function.Injective φ := fun a b h => by
    simpa [φ, hf] using h
  have hle : (LSp (D - Df)).map φ ≤ LSp D := by
    rintro _ ⟨h, hh, rfl⟩
    have hh' : h ∈ LSp (D - Df) := hh
    rw [PadicSections.V.CPMove_mem] at hh' ⊢
    intro V t ht
    have h1 := hh' V t ht
    have h2 := hDf V t ht
    have ht0 := degreeOnePlaces_unif_ne V ht
    show V.1.valuation (f⁻¹ * h) ≤ _
    rw [map_mul, map_inv₀, h2]
    calc (V.1.valuation t ^ Df V)⁻¹ * V.1.valuation h
        ≤ (V.1.valuation t ^ Df V)⁻¹ * V.1.valuation t ^ (-((D - Df) V)) :=
          mul_le_mul_of_nonneg_left h1 zero_le
      _ = V.1.valuation t ^ (-(D V)) := by
          rw [← zpow_neg, ← zpow_add₀ ht0, Finsupp.sub_apply]
          congr 1
          ring
  have := Submodule.finrank_mono hle
  rwa [← (Submodule.equivMapOfInjective φ hinj _).finrank_eq] at this

end H
end PadicSections
