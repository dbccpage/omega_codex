import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.JetVanishing
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.Evaluation

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem valueAtPlace_jet_eq_zero_of_high_order (hF : IsFunField k F) (Q : HPlace k F) (t : F) (c : k)
    (hu : IsUnif Q (t - algebraMap k F c)) {n : ℕ} (J : Fin n → (F →ₗ[k] F))
    (hJ : ∀ g : F, g ∈ Q.1 → (∀ i, J i g ∈ Q.1) ∧ ∃ a : Fin n → k,
        (∀ i, Q.1.valuation (J i g - algebraMap k F (a i)) < 1) ∧
        Q.1.valuation (g - ∑ i, algebraMap k F (a i) * (t - algebraMap k F c) ^ (i : ℕ)) ≤
          Q.1.valuation (t - algebraMap k F c) ^ n)
    {g : F} (hg : g ∈ Q.1) (hv : Q.1.valuation g ≤ Q.1.valuation (t - algebraMap k F c) ^ n) :
    ∀ i, ValueAtPlace₂ hF Q (J i g) = 0 := by
  obtain ⟨-, a, ha, hle⟩ := hJ g hg
  have hs : Q.1.valuation (∑ i, algebraMap k F (a i) * (t - algebraMap k F c) ^ (i : ℕ)) ≤
      Q.1.valuation (t - algebraMap k F c) ^ n := by
    have e : (∑ i, algebraMap k F (a i) * (t - algebraMap k F c) ^ (i : ℕ)) =
        g - (g - ∑ i, algebraMap k F (a i) * (t - algebraMap k F c) ^ (i : ℕ)) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le hv hle)
  have h0 := jetCoefficientsVanish_holds k F hF Q _ hu n a hs
  intro i
  apply valueAtPlace₂_eq hF Q
  have := ha i
  rwa [h0 i] at this

theorem moving_divisor_apply_point {N n : ℕ} (Z : Fin N → HPlace k F) (w : HPlace k F) (G₀ : HDiv k F)
    (hZZ : ∀ i j, i ≠ j → Z i ≠ Z j) (hZw : ∀ j, Z j ≠ w) (j : Fin N) (hG : G₀ (Z j) = 0) :
    (((n : ℤ) • ∑ j, Finsupp.single (Z j) (1 : ℤ) + Finsupp.single w 1 - G₀ : HDiv k F)) (Z j) = n := by
  classical
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finset_sum_apply,
    hG, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i _ hij => if_neg (hZZ i j hij)) (by simp), if_pos rfl,
    if_neg (hZw j).symm]
  ring

theorem moving_divisor_apply_extra_point {N n : ℕ} (Z : Fin N → HPlace k F) (w : HPlace k F) (G₀ : HDiv k F)
    (hZw : ∀ j, Z j ≠ w) (hG : G₀ w = 0) :
    (((n : ℤ) • ∑ j, Finsupp.single (Z j) (1 : ℤ) + Finsupp.single w 1 - G₀ : HDiv k F)) w = 1 := by
  classical
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finset_sum_apply,
    hG, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero (fun i _ => if_neg (hZw i))]
  simp

end G
end PadicSections

end
