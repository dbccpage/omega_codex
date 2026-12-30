import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.OrderDivisibility

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel B

theorem digitWordValue_lt_pow_length₂ {ι : Type} (q : ℕ) (u : List (ι → ℕ)) (hu : ∀ d ∈ u, ∀ i, d i < q) (i : ι) :
    DigitWordValue q u i < q ^ u.length := by
  induction u with
  | nil => simp [DigitWordValue]
  | cons d u ih =>
    have h1 := hu d List.mem_cons_self i
    have h2 := ih (fun d' hd' => hu d' (List.mem_cons_of_mem _ hd'))
    simp only [DigitWordValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, List.length_cons, pow_succ]
    nlinarith

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (ht : Idx X.J X.t → Kt)

theorem digitWordValue_lt_pow_length (w : List (LetterTuple X)) (i : Idx X.J X.t) :
    DigitWordValue (qq X) (w.map (LetterToNat X)) i < qq X ^ w.length := by
  have := digitWordValue_lt_pow_length₂ (qq X) (w.map (LetterToNat X)) (by
    intro d hd i
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd
    exact (e i).2) i
  rwa [List.length_map] at this

theorem teichmullerUnit_prod_eq_wordCharacter (hnz : ∀ i, ht i ≠ 0) (g : ScalingSubgroup X Kt yt ht) (w : List (LetterTuple X)) :
    TeichmullerUnitOrOne X om (∏ i, AutomorphismScalingConstant X Kt yt ht g i ^ (DigitWordValue (qq X) (w.map (LetterToNat X)) i)) =
      wordCharacterProduct (ScalingTeichmullerCharacter X om Kt yt ht) g w := by
  have hc := automorphismScalingConstant_ne X Kt yt ht hnz g
  induction w with
  | nil => simp [DigitWordValue, wordCharacterProduct, teichmullerUnitOrOne_one]
  | cons d u ih =>
    have e : ∀ i, AutomorphismScalingConstant X Kt yt ht g i ^ (DigitWordValue (qq X) ((d :: u).map (LetterToNat X)) i) =
        AutomorphismScalingConstant X Kt yt ht g i ^ ((d i : ℕ)) *
          AutomorphismScalingConstant X Kt yt ht g i ^ (DigitWordValue (qq X) (u.map (LetterToNat X)) i) := by
      intro i
      simp only [List.map_cons, DigitWordValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, LetterToNat]
      rw [pow_add, pow_mul]
      have hcq : AutomorphismScalingConstant X Kt yt ht g i ^ (qq X) = AutomorphismScalingConstant X Kt yt ht g i := by
        haveI := Fintype.ofFinite X.k
        have := FiniteField.pow_card (AutomorphismScalingConstant X Kt yt ht g i)
        rwa [← Nat.card_eq_fintype_card] at this
      rw [hcq]
    simp_rw [e]
    rw [Finset.prod_mul_distrib, teichmullerUnitOrOne_mul X om (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hc i))
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hc i)), ih]
    simp [wordCharacterProduct, ScalingTeichmullerCharacter]

theorem apply_monomial_digitWordValue_of_character_eq_one (hnz : ∀ i, ht i ≠ 0) (g : ScalingSubgroup X Kt yt ht) (w : List (LetterTuple X))
    (hw : wordCharacterProduct (ScalingTeichmullerCharacter X om Kt yt ht) g w = 1) :
    g.1 (hpt X Kt ht (DigitWordValue (qq X) (w.map (LetterToNat X)))) =
      hpt X Kt ht (DigitWordValue (qq X) (w.map (LetterToNat X))) := by
  have hc := automorphismScalingConstant_ne X Kt yt ht hnz g
  rw [← teichmullerUnit_prod_eq_wordCharacter X om Kt yt ht hnz] at hw
  have h1 := teichmullerUnitOrOne_inj X om (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hc i)) hw
  unfold hpt
  rw [map_prod]
  have e : ∀ i, g.1 (ht i ^ DigitWordValue (qq X) (w.map (LetterToNat X)) i) =
      algebraMap X.k Kt (AutomorphismScalingConstant X Kt yt ht g i ^ DigitWordValue (qq X) (w.map (LetterToNat X)) i) *
        ht i ^ DigitWordValue (qq X) (w.map (LetterToNat X)) i := by
    intro i
    rw [map_pow, automorphismScalingConstant_spec, mul_pow, map_pow]
  simp_rw [e]
  rw [Finset.prod_mul_distrib, ← map_prod, h1, map_one, one_mul]

end

end Hzk
end G
end PadicSections
