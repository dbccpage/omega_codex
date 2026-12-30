import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

def FunctionFieldBaseFacts : Prop := CurveBasicProperties.{0}

def GeneralReducedMembersAllChar : Prop := ∀ p : ℕ, GeneralReducedMember p

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem divisor_deg_add₈ (D E : HDiv k F) : (D + E).deg = D.deg + E.deg :=
  (degHom k F).map_add D E

theorem divisor_deg_sub₈ (D E : HDiv k F) : (D - E).deg = D.deg - E.deg :=
  (degHom k F).map_sub D E

theorem divisor_deg_zsmul₅ (m : ℤ) (D : HDiv k F) : (m • D).deg = m * D.deg := by
  show degHom k F (m • D) = m * degHom k F D
  rw [map_zsmul, smul_eq_mul]

theorem divisor_deg_single_one₃ (V : HPlace k F) (hV : V.deg = 1) :
    HDiv.deg (Finsupp.single V (1 : ℤ) : HDiv k F) = 1 := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]
  simp [hV]

theorem exists_reduced_divisor_linearly_equivalent (p : ℕ) (hW : GeneralReducedMember p) (hs : IsOddCharFunctionField p k F) (g : ℤ) (hg : IsGenus k F g)
    (G : HDiv k F) (hG : 2 * g + 1 ≤ G.deg) (hG1 : 1 ≤ G.deg + 1 - g) :
    ∃ A : HDiv k F, (∀ V, A V = 0 ∨ A V = 1) ∧ A - G ∈ Prin k F := by
  have := (hg.1 G).1
  have hN : 0 < Module.finrank k (LSp G) := by
    have := (hg.1 G).2; omega
  let b := Module.finBasis k (LSp G)
  obtain ⟨x, E, hx, hE, hred, -⟩ :=
    hW k F hs g hg G hG _ b (MvPolynomial.X ⟨0, hN⟩) (MvPolynomial.X_ne_zero _) ∅
  refine ⟨E + G, hred, ?_⟩
  rw [add_sub_cancel_right]
  refine ⟨_, ?_, hE⟩
  intro h0
  have h1 : (∑ i, x i • b i : LSp G) = 0 := Subtype.ext h0
  have h2 := (Fintype.linearIndependent_iff.1 b.linearIndependent) x h1 ⟨0, hN⟩
  simp at hx
  exact hx h2

theorem exists_reducedEffectiveDivisor_ge_deg_add_le (hinf : Infinite (HPlace k F)) (hdeg : ∀ V : HPlace k F, V.deg = 1)
    (B₁ : HDiv k F) (hB₁ : IsReducedEffectiveDivisor B₁) (m : ℕ) :
    ∃ B : HDiv k F, IsReducedEffectiveDivisor B ∧ B₁ ≤ B ∧ B₁.deg + m ≤ B.deg := by
  induction m with
  | zero => exact ⟨B₁, hB₁, le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨B, hB, hle, hd⟩ := ih
    classical
    obtain ⟨V, hV⟩ := Infinite.exists_notMem_finset B.support
    have hBV : B V = 0 := by simpa using hV
    refine ⟨B + Finsupp.single V 1, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro W
      have := hB.1 W
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      have : (0 : ℤ) ≤ Finsupp.single V 1 W := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      omega
    · intro W
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · have := hB.2 W; omega
    · intro W
      have := hle W
      simp only [Finsupp.coe_add, Pi.add_apply]
      have : (0 : ℤ) ≤ Finsupp.single V 1 W := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      omega
    · rw [divisor_deg_add₈, divisor_deg_single_one₃ V (hdeg V)]
      push_cast; omega

end

end G
end PadicSections
