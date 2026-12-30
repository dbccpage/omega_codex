import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.SumOverFibres
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

theorem charSumEqEffectiveDivisorSum_of_lines (q : ℕ) (hD1 : PlacesHaveDegreeOne.{u}) (hDP : PrincipalDivisorDegreeZero₄.{u})
    (hVal : PairingCharEqEval.{u} q) (hLines : FixedLinesCountCastEqOne.{u} q) : CharSumEqEffectiveDivisorSum.{u} q := by
  intro k F _ _ _ _ _ hq halg hF g hg m hG D hD hA
  classical
  set P' : HDiv k F := (g - 1) • Finsupp.single m.P0 1 with hP'
  have hP'deg : P'.deg = g - 1 := by
    rw [hP', divisor_deg_zsmul₈, divisor_deg_single₁₀, hD1 k F hF m.P0]; simp
  have hP'rat : HDiv.push m.pi P' = P' := by
    rw [hP', map_zsmul, divisor_push_single₄, m.P0_rat]
  set S : Set (HDiv k F) := {E | m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E.deg = g - 1} with hS
  let φ : HDiv k F → PicardZero k F := fun E => if h : (E - P').deg = 0 then Pic0ClassOfDegZero (E - P') h else 0
  have hφ : ∀ E (h : (E - P').deg = 0), φ E = Pic0ClassOfDegZero (E - P') h := fun E h => dif_pos h
  have hdegS : ∀ E ∈ S, (E - P').deg = 0 := fun E hE => by
    rw [divisor_deg_sub₁₄, hE.2.2, hP'deg]; ring
  have hratS : ∀ E ∈ S, m.IsRat (E - P') := fun E hE => by
    show HDiv.push m.pi (E - P') = E - P'
    rw [map_sub, (hE.1 : HDiv.push m.pi E = E), hP'rat]
  have h1 : ∑ᶠ E ∈ S, m.ch D (E - P') = ∑ᶠ E ∈ S, m.chP (Pic0ClassOfDegZero D hD) (φ E) := by
    refine finsum_mem_congr rfl fun E hE => ?_
    rw [hφ E (hdegS E hE)]
    exact hVal k F hq halg hF m hG D (E - P') hD (hdegS E hE) hA (hratS E hE)
  have hc : m.cCoef g (m.ch D) = ∑ᶠ E ∈ S, m.ch D (E - P') := rfl
  rw [hc, h1]
  unfold FrobeniusModel.cM
  refine (finsum_comp_eq_of_card_fibre_cast_eq_one S (m.W0 g) φ (m.chP (Pic0ClassOfDegZero D hD)) ?_ ?_ ?_).2
  · exact hG.subset fun x hx => hx.1
  · intro E hE
    refine ⟨?_, E - P', hdegS E hE, (hφ E (hdegS E hE)).symm, ?_⟩
    · rw [hφ E (hdegS E hE)]
      unfold FrobeniusModel.piP
      rw [push_pic0ClassOfDegZero]
      exact pic0ClassOfDegZero_congr _ _ _ _ (hratS E hE)
    · rw [sub_add_cancel]
      intro hbot
      have hIn : InL E (1 : F) := by
        intro V t ht
        rw [map_one]
        exact one_le_zpow_of_nonpos₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le
          (by linarith [hE.2.1 V])
      have h1mem : (1 : F) ∈ LSp E := Submodule.subset_span hIn
      rw [hbot] at h1mem
      exact one_ne_zero ((Submodule.mem_bot k).1 h1mem)
  · intro x hx
    obtain ⟨hxfix, D', hD', hcl, hL⟩ := hx
    have hfibeq : {E | E ∈ S ∧ φ E = x} =
        {E | m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - (D' + P') ∈ Prin k F} := by
      ext E
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hE, hφE⟩
        refine ⟨hE.1, hE.2.1, ?_⟩
        rw [hφ E (hdegS E hE), ← hcl, pic0ClassOfDegZero_eq_iff] at hφE
        have : E - (D' + P') = E - P' - D' := by abel
        rw [this]; exact hφE
      · rintro ⟨hr, he, hp⟩
        have hdeg : E.deg = g - 1 := by
          have h0 := hDP k F hF _ hp
          rw [divisor_deg_sub₁₄, divisor_deg_add₁₈, hD', hP'deg] at h0
          linarith
        have hE : E ∈ S := ⟨hr, he, hdeg⟩
        refine ⟨hE, ?_⟩
        rw [hφ E (hdegS E hE), ← hcl, pic0ClassOfDegZero_eq_iff]
        have : E - P' - D' = E - (D' + P') := by abel
        rw [this]; exact hp
    have hfix : HDiv.push m.pi (D' + P') - (D' + P') ∈ Prin k F := by
      have h := hxfix
      rw [← hcl] at h
      unfold FrobeniusModel.piP at h
      rw [push_pic0ClassOfDegZero, pic0ClassOfDegZero_eq_iff] at h
      rw [map_add, hP'rat]
      have : HDiv.push m.pi D' + P' - (D' + P') = HDiv.push m.pi D' - D' := by abel
      rw [this]; exact h
    obtain ⟨hfin, hcard⟩ := hLines k F hq halg hF g hg m (D' + P') hfix hL
    refine ⟨by rw [hfibeq]; exact hfin, ?_⟩
    have hcc : Nat.card {E // E ∈ S ∧ φ E = x} = Nat.card {E : HDiv k F //
        m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - (D' + P') ∈ Prin k F} := by
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight fun E => by
        have := congrArg (E ∈ ·) hfibeq
        simpa using this
    rw [hcc]; exact hcard

end O
end PadicSections
