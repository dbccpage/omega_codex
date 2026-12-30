import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.MovingLemmas
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.MovingAssembly
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.CommonPoleBound
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem exists_long_reduced_divisor_of (p : ℕ) (hW4 : GeneralReducedMember p) : ExistsLongReducedDivisor p := by
  intro k F _ _ _ hS S N
  classical
  obtain ⟨hk, -, -, -, hF⟩ := id hS
  have := hk
  obtain ⟨⟨g, hg⟩, -, -, -, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hDP := PadicSections.K.deg_principal_eq_zero k F hF
  obtain ⟨V0⟩ : Nonempty (HPlace k F) := hinf.nonempty
  let m : ℕ := (max N (2 * (g : ℤ) + 1)).toNat
  let H : HDiv k F := Finsupp.single V0 (m : ℤ)
  have hH0 : 0 ≤ H := fun V => by
    simp only [H, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  have hdH : H.deg = m := by
    unfold HDiv.deg
    simp [H, Finsupp.sum_single_index, hdeg1 V0]
  have hm : max N (2 * (g : ℤ) + 1) ≤ m := Int.self_le_toNat _
  haveI : FiniteDimensional k (LSp H) := (hg.1 H).1
  let b := Module.finBasis k (LSp H)
  have h1 : (1 : F) ∈ LSp H := PadicSections.K.RPlaceX_one_mem fun W => by simpa using hH0 W
  obtain ⟨j0, -⟩ : ∃ j, b.repr ⟨1, h1⟩ j ≠ 0 := by
    by_contra hc
    push_neg at hc
    have h0 : b.repr ⟨1, h1⟩ = 0 := Finsupp.ext hc
    have : (⟨1, h1⟩ : LSp H) = 0 := b.repr.injective (by rw [h0, map_zero])
    exact one_ne_zero (congrArg Subtype.val this)
  obtain ⟨x, E, hx, hdiv, hred, hoff⟩ := hW4 k F hS g hg H (by omega) _ b
    (MvPolynomial.X j0) (MvPolynomial.X_ne_zero j0) S
  rw [MvPolynomial.eval_X] at hx
  have hne := basis_combination_ne_zero_of_coord_ne_zero b hx
  have hdiv' : IsDivOf k F (LinearSystemMember (fun i => (b i : F)) x) E := by rw [JLin_basis_eq_coe_sum]; exact hdiv
  have hE0 := hDP E ⟨_, hne, hdiv'⟩
  refine ⟨E + H, fun V => ?_, ?_⟩
  · rcases hred V with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, fun hV => by have := hoff V hV; omega⟩
  · rw [divisor_deg_add₁₄, hE0, hdH]; omega

end G
end PadicSections

end
