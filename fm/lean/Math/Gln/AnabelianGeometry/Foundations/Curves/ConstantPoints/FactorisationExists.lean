import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.FactorisationInduction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

variable {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra k A] [Field F]
  [Algebra A F] [Algebra L F]

theorem hasUniformizerFactorisation_of_mem_span
    (hkc : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (V : HPlace k L) (hV : V.deg = 1) {t : L} (ht : IsUnif V t) (P : HPlace A F)
    (hPV : P.1.comap (algebraMap L F) = V.1) [IsAlgClosed A] (hF : IsFunField A F) {d : F}
    (hd : d ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L))) (hd0 : d ≠ 0) :
    HasUniformizerFactorisation A V t d := by
  obtain ⟨-, hU, hD, -⟩ := CBaseT_base A F hF
  obtain ⟨τ, hτ⟩ := hU P
  obtain ⟨Dd, hDd⟩ := hD d hd0
  refine hasUniformizerFactorisation_of_pow_le hkc V hV ht P hPV hτ (Dd P).toNat d hd hd0 ?_
  rw [hDd P τ hτ, ← zpow_natCast]
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero P hτ)) hτ.1).2
    (Int.self_le_toNat _)

theorem pow_mul_mem_span_image_valuationRing (V : HPlace k L) {t : L} (ht : IsUnif V t) (n : ℕ) {d : F}
    (hd : d ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L))) :
    algebraMap L F t ^ n * d ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L)) := by
  induction n with
  | zero => rw [pow_zero, one_mul]; exact hd
  | succ n ih => rw [pow_succ', mul_assoc]; exact unif_mul_mem_span_place V ht ih

end G
end PadicSections
