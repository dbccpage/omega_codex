import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.Reduction

noncomputable section

namespace PadicSections.G

open B

theorem deg_eq_sum_of_place_deg_one₃ {K F : Type} [Field K] [Field F] [Algebra K F]
    (hdeg : ∀ V : HPlace K F, V.deg = 1) (E : HDiv K F) :
    HDiv.deg E = ∑ V ∈ E.support, E V := by
  unfold HDiv.deg Finsupp.sum
  simp [hdeg]

theorem card_support_le_deg {K F : Type} [Field K] [Field F] [Algebra K F]
    (hdeg : ∀ V : HPlace K F, V.deg = 1) {E : HDiv K F} (hE : 0 ≤ E) :
    (E.support.card : ℤ) ≤ HDiv.deg E := by
  rw [deg_eq_sum_of_place_deg_one₃ hdeg, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun V hV => ?_
  have h1 := hE V
  have h2 : E V ≠ 0 := Finsupp.mem_support_iff.1 hV
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h1
  push_cast; omega

theorem coeff_le_deg_of_nonneg {K F : Type} [Field K] [Field F] [Algebra K F]
    (hdeg : ∀ V : HPlace K F, V.deg = 1) {E : HDiv K F} (hE : 0 ≤ E) (V : HPlace K F) :
    E V ≤ HDiv.deg E := by
  rw [deg_eq_sum_of_place_deg_one₃ hdeg]
  by_cases hV : V ∈ E.support
  · exact Finset.single_le_sum (f := fun W => E W) (fun W _ => hE W) hV
  · rw [Finsupp.notMem_support_iff.1 hV]
    exact Finset.sum_nonneg fun W _ => hE W

theorem finite_effective_support_subset_coeff_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : Finset (HPlace K F)) (d : ℤ) :
    {E : HDiv K F | 0 ≤ E ∧ E.support ⊆ S ∧ ∀ V, E V ≤ d}.Finite := by
  let f : HDiv K F → (S → ℤ) := fun E V => E V
  apply Set.Finite.of_finite_image (f := f)
  · apply Set.Finite.subset (Set.Finite.pi (t := fun _ : S => Set.Icc (0 : ℤ) d)
      (fun _ => Set.finite_Icc 0 d))
    rintro _ ⟨E, ⟨h0, -, hd⟩, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    exact fun V => ⟨h0 V, hd V⟩
  · rintro E ⟨-, hE, -⟩ E' ⟨-, hE', -⟩ h
    ext V
    by_cases hV : V ∈ S
    · exact congrFun h ⟨V, hV⟩
    · have a : V ∉ E.support := fun h' => hV (hE h')
      have b : V ∉ E'.support := fun h' => hV (hE' h')
      rw [Finsupp.notMem_support_iff.1 a, Finsupp.notMem_support_iff.1 b]

end PadicSections.G
