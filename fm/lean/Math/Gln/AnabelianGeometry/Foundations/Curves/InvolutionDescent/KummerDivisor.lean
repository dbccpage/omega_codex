import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct
import Gln.AnabelianGeometry.Foundations.Curves.DivisorDescent.AutomorphismAction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace BaseKummerDivisor

theorem exists_principal_kummer_divisor {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (hF : B.IsFunField k F)
    (l s n : ℕ) (hl : l ≠ 0) (r f f₁ : F) (hr : r ≠ 0) (hf : f ≠ 0)
    (hrel : f ^ (l ^ n) = r ^ (l ^ (s + n)) * f₁ ^ (l ^ s)) (D₁ : B.HDiv k F)
    (hd₁ : B.IsDivOf k F f₁ (l ^ n • D₁)) :
    ∃ Dr : B.HDiv k F, Dr ∈ B.Prin k F ∧ B.IsDivOf k F f (l ^ s • (Dr + D₁)) := by
  obtain ⟨Dr, hDr⟩ := (PadicSections.V.CBaseT_base k F hF).2.2.1 r hr
  obtain ⟨Df, hDf⟩ := (PadicSections.V.CBaseT_base k F hF).2.2.1 f hf
  refine ⟨Dr, ⟨r, hr, hDr⟩, ?_⟩
  have h1 := B.CutNOPushA_pow hDf (l ^ n)
  have h2 := B.CutNOPushA_mul (B.CutNOPushA_pow hDr (l ^ (s + n))) (B.CutNOPushA_pow hd₁ (l ^ s))
  rw [← hrel] at h2
  have h3 := DivisorAutomorphismAction.isDivOf_unique hF h1 h2
  have h4 : (l ^ n) • Df = (l ^ n) • (l ^ s • (Dr + D₁)) := by
    rw [h3]
    simp only [smul_add, smul_smul, ← pow_add, Nat.add_comm]
  have h5 := smul_right_injective (B.HDiv k F) (pow_ne_zero n hl) h4
  rw [← h5]
  exact hDf

end BaseKummerDivisor

end PadicSections.G.Mv

