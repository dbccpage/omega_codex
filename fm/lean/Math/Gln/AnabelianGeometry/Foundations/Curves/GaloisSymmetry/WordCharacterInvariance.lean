import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.InvariantProduct

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel B

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (ht : Idx X.J X.t → Kt)

theorem automorphismScalingConstant_eq_one (ist : Idx X.J X.t) (hnz : ∀ i, ht i ≠ 0)
    (hfix : ∀ de : Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt, de (ht ist) = ht ist)
    (g : ScalingSubgroup X Kt yt ht) : AutomorphismScalingConstant X Kt yt ht g ist = 1 := by
  have h := automorphismScalingConstant_spec X Kt yt ht g ist
  rw [hfix] at h
  have h2 : algebraMap X.k Kt (AutomorphismScalingConstant X Kt yt ht g ist) = 1 := by
    have := mul_right_cancel₀ (hnz ist) (h.symm.trans (one_mul _).symm)
    exact this
  exact (algebraMap X.k Kt).injective (h2.trans (map_one _).symm)

theorem scalingCharacter_wordWithDigits (ist : Idx X.J X.t) (hc1 : ∀ g : ScalingSubgroup X Kt yt ht, AutomorphismScalingConstant X Kt yt ht g ist = 1)
    (g : ScalingSubgroup X Kt yt ht) (w : List (LetterTuple X)) (i : ℕ) :
    wordCharacterProduct (ScalingTeichmullerCharacter X om Kt yt ht) g (WordWithDigits X ist w i) = wordCharacterProduct (ScalingTeichmullerCharacter X om Kt yt ht) g w := by
  have key : ∀ e : LetterTuple X, ∀ a, ScalingTeichmullerCharacter X om Kt yt ht g (Function.update e ist a) = ScalingTeichmullerCharacter X om Kt yt ht g e := by
    intro e a
    unfold ScalingTeichmullerCharacter
    congr 1
    refine Finset.prod_congr rfl fun i' _ => ?_
    by_cases h : i' = ist
    · subst h; rw [hc1, one_pow, one_pow]
    · rw [Function.update_of_ne h]
  unfold wordCharacterProduct WordWithDigits
  rw [List.map_ofFn]
  conv_rhs => rw [← List.ofFn_get w, List.map_ofFn]
  simp only [Function.comp_def, key]

end

end Hzk
end G
end PadicSections
