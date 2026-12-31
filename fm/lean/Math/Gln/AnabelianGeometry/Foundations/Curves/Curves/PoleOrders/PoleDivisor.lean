import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PointInjectivity
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.PoleDivisor
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence

noncomputable section

namespace PadicSections
namespace V

open B

section InverseUniformizerPoleDivisor
variable {L FL : Type} [Field L] [Field FL] [Algebra L FL]

theorem mul_mem_riemannRochSpace_add₄ {D D' : HDiv L FL} {f g : FL} (hf : InL D f) (hg : InL D' g) :
    InL (D + D') (f * g) := by
  intro V t ht
  rw [map_mul, Finsupp.coe_add, Pi.add_apply, neg_add, zpow_add₀ (Voc_unif_ne_zero V ht)]
  exact mul_le_mul' (hf V t ht) (hg V t ht)

theorem pow_mem_riemannRochSpace_nsmul₂ {D : HDiv L FL} {f : FL} (hf : InL D f) (i : ℕ) :
    InL (i • D) (f ^ i) := by
  induction i with
  | zero => rw [pow_zero, zero_nsmul]; exact one_InL le_rfl
  | succ i ih => rw [pow_succ, succ_nsmul]; exact mul_mem_riemannRochSpace_add₄ ih hf

theorem transcendental_of_valuation_ne_one (hF : IsFunField L FL) (V : HPlace L FL) {x : FL} (hx0 : x ≠ 0)
    (hv : V.1.valuation x ≠ 1) : Transcendental L x := by
  intro halg
  obtain ⟨c, rfl⟩ := hF.2.2 _ halg
  have hc : c ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
  exact hv (place_valuation_algebraMap_eq_one₂₆ V hc)

end InverseUniformizerPoleDivisor

theorem exists_subspace_le_riemannRochSpace_poleDivisor (hZ : ZeroDivisorDegreeEqFinrank) {L FL : Type} [Field L] [CharZero L] [Field FL]
    [Algebra L FL] (hF : IsFunField L FL) (P : HPlace L FL) (hP : P.deg = 1) :
    ∃ (B C : HDiv L FL) (n : ℕ), 0 ≤ B ∧ B P = 1 ∧ 0 ≤ C ∧ 1 ≤ n ∧ B.deg ≤ n ∧
      ∀ r : ℕ, ∃ W : Submodule L FL, FiniteDimensional L W ∧
        Module.finrank L W = (r + 1) * n ∧ W ≤ LSp (r • B + C) := by
  classical
  obtain ⟨t, ht⟩ := Sec4RUnifB_unif.{0} L FL hF P
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero P ht (by rw [h, map_zero])
  have hz0 : t⁻¹ ≠ 0 := inv_ne_zero ht0
  have hvz : P.1.valuation t⁻¹ = P.1.valuation t ^ (-1 : ℤ) := by rw [map_inv₀, zpow_neg_one]
  have htr : Transcendental L t⁻¹ := transcendental_of_valuation_ne_one hF P hz0 (by
    rw [hvz]; intro h
    have := (valuation_uniformizer_zpow_le_iff₃ P ht (-1) 0).1 (by rw [h, zpow_zero])
    omega)
  obtain ⟨Dz, hDz⟩ := PadicSections.H.exists_divisor_of_ne_zero L FL hF t⁻¹ hz0
  have hpole : TowGenUp_IsPole t⁻¹ (DivisorPolePart₃ Dz) := TowGenUpP_pole_of hDz
  have hBapp : ∀ V, (DivisorPolePart₃ Dz) V = max 0 (-(Dz V)) := fun V =>
    Finsupp.mapRange_apply (hf := by simp)
  have hB0 : 0 ≤ DivisorPolePart₃ Dz := fun V => by rw [hBapp]; exact le_max_left _ _
  have hDzP : Dz P = -1 := by
    have h := hDz P t ht
    rw [hvz] at h
    have a := (valuation_uniformizer_zpow_le_iff₃ P ht _ _).1 h.le
    have b := (valuation_uniformizer_zpow_le_iff₃ P ht _ _).1 h.ge
    omega
  have hBP : (DivisorPolePart₃ Dz) P = 1 := by rw [hBapp, hDzP]; norm_num
  have hB'0 : 0 ≤ DivisorPolePart₃ Dz - Finsupp.single P 1 := fun V => by
    by_cases hV : V = P
    · subst hV; simp [hBP]
    · simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, Ne.symm hV, if_false,
        sub_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact hB0 V
  have hdegB : (DivisorPolePart₃ Dz).deg = 1 + (DivisorPolePart₃ Dz - Finsupp.single P 1).deg := by
    rw [divisor_deg_sub₁₅, divisor_deg_single₁₁, hP]; push_cast; ring
  have hup := poleDegreeLeFieldDegree_of_zeroDivisorDegree hZ L FL hF t⁻¹ htr _ hpole
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank (IntermediateField.adjoin L ({t⁻¹} : Set FL)) FL = n :=
    ⟨_, rfl⟩
  rw [hn] at hup
  have hn1 : 1 ≤ n := by have := divisor_deg_nonneg₂ hB'0; omega
  have : FiniteDimensional (IntermediateField.adjoin L ({t⁻¹} : Set FL)) FL :=
    Module.finite_of_finrank_pos (by omega)
  let u := Module.finBasisOfFinrankEq (IntermediateField.adjoin L ({t⁻¹} : Set FL)) FL hn
  have hDu : ∀ j, ∃ D : HDiv L FL, IsDivOf L FL (u j) D := fun j => PadicSections.H.exists_divisor_of_ne_zero L FL hF _ (u.ne_zero j)
  choose Du hDu using hDu
  let C : HDiv L FL := ∑ j, Finsupp.mapRange (fun k : ℤ => |k|) abs_zero (Du j)
  have hCV : ∀ V, C V = ∑ j, |Du j V| := fun V => by
    simp only [C, Finsupp.finsetSum_apply, Finsupp.mapRange_apply]
  have hC0 : 0 ≤ C := fun V => by rw [hCV]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
  have huC : ∀ j, InL C (u j) := fun j => InL_of_le (hDu j) (fun V => by
    have h1 : |Du j V| ≤ C V := by
      rw [hCV]
      exact Finset.single_le_sum (f := fun j => |Du j V|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := neg_abs_le (Du j V)
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply]
    linarith)
  have hzB : InL (DivisorPolePart₃ Dz) t⁻¹ := fun V s hs => by
    rcases hpole V s hs with ⟨h0, hm⟩ | ⟨_, heq⟩
    · rw [h0, neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff _).2 hm
    · exact heq.le
  refine ⟨DivisorPolePart₃ Dz, C, n, hB0, hBP, hC0, hn1, hup, fun r => ?_⟩
  let v : Fin (r + 1) × Fin n → FL := fun p => t⁻¹ ^ (p.1 : ℕ) * u p.2
  have hb : LinearIndependent L (fun i : Fin (r + 1) =>
      (⟨t⁻¹, IntermediateField.mem_adjoin_simple_self L t⁻¹⟩ :
        IntermediateField.adjoin L ({t⁻¹} : Set FL)) ^ (i : ℕ)) := by
    apply LinearIndependent.of_comp (IntermediateField.adjoin L ({t⁻¹} : Set FL)).val.toLinearMap
    have := (linearIndependent_pow_of_transcendental₁₀ htr).comp (fun i : Fin (r + 1) => (i : ℕ)) Fin.val_injective
    have e : ((IntermediateField.adjoin L ({t⁻¹} : Set FL)).val.toLinearMap ∘ fun i : Fin (r + 1) =>
        (⟨t⁻¹, IntermediateField.mem_adjoin_simple_self L t⁻¹⟩ :
          IntermediateField.adjoin L ({t⁻¹} : Set FL)) ^ (i : ℕ)) =
        (fun i : ℕ => t⁻¹ ^ i) ∘ (fun i : Fin (r + 1) => (i : ℕ)) := by
      funext i; simp
    rw [e]; exact this
  have hli := linearIndependent_smul hb u.linearIndependent
  have hv : (fun p : Fin (r + 1) × Fin n =>
      (⟨t⁻¹, IntermediateField.mem_adjoin_simple_self L t⁻¹⟩ :
        IntermediateField.adjoin L ({t⁻¹} : Set FL)) ^ (p.1 : ℕ) • u p.2) = v := by
    funext p
    rw [Algebra.smul_def]
    rfl
  rw [hv] at hli
  refine ⟨Submodule.span L (Set.range v), FiniteDimensional.span_of_finite L (Set.finite_range v), ?_, ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine mem_of_InL (inL_mono₆ ?_ (mul_mem_riemannRochSpace_add₄ (pow_mem_riemannRochSpace_nsmul₂ hzB p.1) (huC p.2)))
    exact add_le_add (nsmul_le_nsmul_left hB0 (Nat.lt_succ_iff.mp p.1.2)) le_rfl

end V
end PadicSections
