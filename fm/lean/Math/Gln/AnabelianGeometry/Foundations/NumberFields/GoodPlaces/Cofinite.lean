import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs
import Gln.AnabelianGeometry.Foundations.NumberFields.GoodPlaces.UnitAlmostEverywhere
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ResidueAlgebraic
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FiniteResidueField
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.ValuationSubrings

noncomputable section

namespace PadicSections
namespace G
namespace GoodPlacesCofinite

open IsLocalRing IntermediateField

theorem pow_of_alg {F L : Type} [Field F] [Finite F] [Field L] [Algebra F L] (p : ℕ)
    [Fact p.Prime] [CharP F p] (x : L) (hx : IsAlgebraic F x) :
    ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x := by
  classical
  letI := Fintype.ofFinite F
  haveI : FiniteDimensional F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  haveI : Finite F⟮x⟯ := Module.finite_of_finite F
  letI := Fintype.ofFinite F⟮x⟯
  obtain ⟨d, -, hd⟩ := FiniteField.card F p
  have hr : 0 < Module.finrank F F⟮x⟯ := Module.finrank_pos
  have hc : Fintype.card F⟮x⟯ = p ^ ((d : ℕ) * Module.finrank F F⟮x⟯) := by
    rw [Module.card_eq_pow_finrank (K := F), hd, ← pow_mul]
  refine ⟨(d : ℕ) * Module.finrank F F⟮x⟯,
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero d.ne_zero hr.ne'), ?_⟩
  have h := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯)
  rw [hc] at h
  simpa using congrArg Subtype.val h

theorem fixed_mem {K : Type} [Field K] [CharZero K] (c : HE.Cl K)
    (h : ∀ g : HE.GK K, g c = c) : ∃ k : K, algebraMap K (HE.Cl K) k = c :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed c).2 h

end GoodPlacesCofinite

open GenusZeroSpecialisation HR IsLocalRing

theorem exists_finite_good_off : ∀ (l n : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K]
    (a : Fin n → Option (HE.Cl K)), PtNorm a → Fixed a → ∃ S : Set (ValuationSubring K), S.Finite ∧
      ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∃ p : ℕ, Good p l u a := by
  intro l n hl K _ _ a ha hf
  classical
  have hk : ∀ i, ∃ c : K, ∀ z, a i = some z → algebraMap K (HE.Cl K) c = z := by
    intro i
    cases h : a i with
    | none => exact ⟨0, fun z hz => by cases hz⟩
    | some z =>
      obtain ⟨c, hc⟩ := GoodPlacesCofinite.fixed_mem z (fun g => by
        have := hf g i
        rw [h] at this
        exact Option.some_injective _ this)
      exact ⟨c, fun z' hz' => by cases hz'; exact hc⟩
  choose cf hcf using hk
  let T : K → Set (ValuationSubring K) := fun x => {w | w ≠ ⊤ ∧ x ≠ 0 ∧ w.valuation x ≠ 1}
  refine ⟨T (l : K) ∪ (⋃ i, T (cf i)) ∪ ⋃ i, ⋃ j, T (cf i - cf j), ?_, ?_⟩
  · exact ((GoodPlacesFiniteness.fin _).union (Set.finite_iUnion fun i => GoodPlacesFiniteness.fin _)).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun j => GoodPlacesFiniteness.fin _)
  intro u hu hS
  set w := HE.below u with hwdef
  have hw : w ≠ ⊤ := comap_algebraMap_ne_top₂ hu
  have hnot : ∀ x : K, x ≠ 0 → w ∉ T x → w.valuation x = 1 := fun x hx h => by
    by_contra h'
    exact h ⟨hw, hx, h'⟩
  have hl1 : w.valuation (l : K) = 1 :=
    hnot _ (Nat.cast_ne_zero.2 hl.ne_zero) (fun h => hS (Or.inl (Or.inl h)))
  have hc1 : ∀ i, cf i ≠ 0 → w.valuation (cf i) = 1 := fun i h0 =>
    hnot _ h0 (fun h => hS (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩))))
  have hd1 : ∀ i j, cf i ≠ cf j → w.valuation (cf i - cf j) = 1 := fun i j h0 =>
    hnot _ (sub_ne_zero.2 h0)
      (fun h => hS (Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h⟩⟩)))
  haveI : Finite (ResidueField w) := ValuationSubringLocalisation.fin_res w hw
  set p := ringChar (ResidueField w) with hpdef
  haveI : CharP (ResidueField w) p := ringChar.charP _
  have hp : p.Prime := CharP.char_is_prime (ResidueField w) p
  haveI : Fact p.Prime := ⟨hp⟩
  let φ : ResidueField w →+* ClosureResidueField u := ResidueField.map (FamCut.BelowInclusion u)
  letI : Algebra (ResidueField w) (ClosureResidueField u) := φ.toAlgebra
  haveI : CharP (ClosureResidueField u) p := charP_of_injective_ringHom φ.injective p
  refine ⟨p, hu, hp, ?_, inferInstance, ?_, ?_⟩
  · intro hpl
    have h0 : residue w (l : w) = 0 := by
      rw [map_natCast, ← hpl]
      exact CharP.cast_eq_zero _ p
    rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h0
    have h1 : w.valuation (l : K) < 1 := by simpa using h0
    rw [hl1] at h1
    exact lt_irrefl _ h1
  · intro x
    obtain ⟨y, rfl⟩ := residue_surjective x
    obtain ⟨P, hP, hPe⟩ := FamCut.residue_algebraic_over_residueField_below u y.2
    refine GoodPlacesCofinite.pow_of_alg p _ ⟨P, hP, ?_⟩
    rw [Polynomial.aeval_def]
    exact hPe
  · have hmem : ∀ i z, a i = some z → z ∈ u := by
      intro i z hz
      rw [← hcf i z hz]
      show cf i ∈ w
      by_cases h0 : cf i = 0
      · rw [h0]; exact w.zero_mem
      · exact (w.valuation_le_one_iff _).1 (hc1 i h0).le
    intro i j hij
    simp only [abar] at hij
    cases hi : a i with
    | none =>
      cases hj : a j with
      | none => exact ha.1 (hi.trans hj.symm)
      | some z =>
        rw [hi, hj] at hij
        simp [redPt, hmem j z hj] at hij
    | some z =>
      cases hj : a j with
      | none =>
        rw [hi, hj] at hij
        simp [redPt, hmem i z hi] at hij
      | some z' =>
        rw [hi, hj] at hij
        simp only [redPt, hmem i z hi, hmem j z' hj, dif_pos, Option.some.injEq] at hij
        by_contra hne
        have hcne : cf i ≠ cf j := by
          intro he
          apply hne
          apply ha.1
          rw [hi, hj, ← hcf i z hi, ← hcf j z' hj, he]
        have h2 : u.valuation (z - z') < 1 := by
          rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
            ValuationSubring.valuation_lt_one_iff] at hij
          simpa using hij
        have hv := hd1 i j hcne
        have hinv : (cf i - cf j)⁻¹ ∈ w := by
          rw [← w.valuation_le_one_iff, map_inv₀, hv, inv_one]
        have hmem2 : cf i - cf j ∈ w := (w.valuation_le_one_iff _).1 hv.le
        have e : z - z' = algebraMap K (HE.Cl K) (cf i - cf j) := by
          rw [map_sub, hcf i z hi, hcf j z' hj]
        rw [e] at h2
        have h5 : u.valuation (algebraMap K (HE.Cl K) (cf i - cf j))⁻¹ ≤ 1 := by
          rw [u.valuation_le_one_iff, ← map_inv₀]
          exact hinv
        have hne0 : algebraMap K (HE.Cl K) (cf i - cf j) ≠ 0 :=
          (map_ne_zero _).2 (sub_ne_zero.2 hcne)
        have h6 : u.valuation (algebraMap K (HE.Cl K) (cf i - cf j)) *
            u.valuation (algebraMap K (HE.Cl K) (cf i - cf j))⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hne0, map_one]
        have h7 := mul_lt_one_of_lt_of_le h2 h5
        rw [h6] at h7
        exact lt_irrefl _ h7

end G
end PadicSections
