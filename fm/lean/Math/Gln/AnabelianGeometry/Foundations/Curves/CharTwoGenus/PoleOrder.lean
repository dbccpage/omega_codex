import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.ValuationAtPole

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem pole_order_even_and_valuation_eq [IsAlgClosed K] (hF : IsFunField K Y) {a : K} {z y : Y}
    (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21) (D : HDiv K Y) (hD : IsDivOf K Y z D)
    (V : HPlace K Y) (t : Y) (ht : IsUnif V t) (hV : D V < 0) :
    (2 : ℤ) ∣ D V ∧ V.1.valuation y = V.1.valuation t ^ (21 * D V / 2) ∧ z ∉ V.1 := by
  have ht0 := Voc_unif_ne_zero V ht
  have hzv : V.1.valuation z = V.1.valuation t ^ D V := hD V t ht
  have hz1 : 1 < V.1.valuation z := by
    rw [hzv]
    have h1 : V.1.valuation t ^ (0 : ℤ) < V.1.valuation t ^ D V := by
      by_contra hc
      have := le_of_zpow_le_zpow_of_lt_one₃ ht0 ht.1 (not_lt.1 hc)
      omega
    simpa using h1
  have hzV : z ∉ V.1 := by
    rw [← V.1.valuation_le_one_iff]; exact not_le.2 hz1
  obtain ⟨-, hyz⟩ := valuation_sq_eq_pow_twentyOne_at_pole hy V hzV
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow (by norm_num)] at hyz
    exact absurd hyz.symm (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hz1)))
  obtain ⟨Dy, hDy⟩ := (PadicSections.V.CBaseT_base K Y hF).2.2.1 y hy0
  have hyv : V.1.valuation y = V.1.valuation t ^ Dy V := hDy V t ht
  rw [hyv, hzv, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at hyz
  have he := eq_of_zpow_eq_zpow_of_lt_one ht0 ht.1 hyz
  have hdvd : (2 : ℤ) ∣ D V := by
    have h1 : (2 : ℤ) ∣ 21 * D V := ⟨Dy V, by push_cast at he; linarith [he]⟩
    omega
  refine ⟨hdvd, ?_, hzV⟩
  rw [hyv]
  congr 1
  push_cast at he
  omega

theorem kloosterman_exists_unique_pole [IsAlgClosed K] {a : K} {z y : Y} (hz : Transcendental K z)
    (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (hgen : ∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y)) :
    Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = 2 ∧
      ∃ P : HPlace K Y, z ∉ P.1 ∧ (∀ V : HPlace K Y, V ≠ P → z ∈ V.1) ∧
        ∀ t : Y, IsUnif P t → P.1.valuation z = P.1.valuation t ^ (-2 : ℤ) ∧
          P.1.valuation y = P.1.valuation t ^ (-21 : ℤ) := by
  classical
  have hF := isFunField_of_kloosterman_equation hz hy hgen
  obtain ⟨⟨D, hD⟩, hall⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds K Y hF z hz
  obtain ⟨hfd, hrk⟩ := hall D hD
  have hle := (finrank_adjoin_le_two_of_kloosterman_equation hy hgen).2
  have hpos : 0 < Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y := Module.finrank_pos
  obtain ⟨-, hunif, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base K Y hF
  set E := PadicSections.O.DivisorPolePart₂ D with hEdef
  have hE : ∀ V, E V = max (-(D V)) 0 := fun V => Finsupp.mapRange_apply
  have hsum : HDiv.deg E = ∑ V ∈ E.support, E V := by
    unfold HDiv.deg Finsupp.sum
    refine Finset.sum_congr rfl fun V _ => ?_
    show E V * (V.deg : ℤ) = E V
    rw [hdeg1 V]; simp
  have hge : ∀ V ∈ E.support, (2 : ℤ) ≤ E V := by
    intro V hV
    rw [Finsupp.mem_support_iff, hE] at hV
    have hneg : D V < 0 := by by_contra h; apply hV; simp only [max_eq_right_iff]; omega
    obtain ⟨t, ht⟩ := hunif V
    obtain ⟨⟨c, hc⟩, -, -⟩ := pole_order_even_and_valuation_eq hF hy D hD V t ht hneg
    rw [hE]
    omega
  have hcard : (2 : ℤ) * E.support.card ≤ ∑ V ∈ E.support, E V := by
    have := Finset.card_nsmul_le_sum E.support (fun V => E V) (2 : ℤ) hge
    simpa [nsmul_eq_mul, mul_comm] using this
  rw [← hsum, ← hrk] at hcard
  have hle' : (Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y : ℤ) ≤ 2 := by
    exact_mod_cast hle
  have hc1 : E.support.card = 1 := by
    have hc0 : E.support.card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero] at h0
      rw [h0, Finset.sum_empty, ← hrk] at hsum
      omega
    omega
  obtain ⟨P, hP⟩ := Finset.card_eq_one.1 hc1
  rw [hP, Finset.sum_singleton, ← hrk] at hsum
  have hPge := hge P (by rw [hP]; exact Finset.mem_singleton_self P)
  have hrk2 : Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = 2 := by
    have : (Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y : ℤ) = 2 := by omega
    exact_mod_cast this
  have hDP : D P = -2 := by
    have h := hsum
    rw [hE, hrk2] at h
    rw [hE] at hPge
    have : ¬ (0 : ℤ) ≥ -(D P) := by
      intro h0; rw [max_eq_right h0] at h; omega
    rw [max_eq_left (by omega)] at h
    push_cast at h
    omega
  have hoff : ∀ V, V ≠ P → 0 ≤ D V := by
    intro V hV
    have : V ∉ E.support := by rw [hP]; simpa using hV
    rw [Finsupp.notMem_support_iff, hE] at this
    by_contra h
    have : max (-(D V)) 0 = -(D V) := max_eq_left (by omega)
    omega
  have hzoff : ∀ V : HPlace K Y, V ≠ P → z ∈ V.1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hunif V
    rw [← V.1.valuation_le_one_iff, hD V t ht]
    have h0 := hoff V hV
    have ht0 := Voc_unif_ne_zero V ht
    have : V.1.valuation t ^ D V ≤ V.1.valuation t ^ (0 : ℤ) := by
      by_contra hc
      push Not at hc
      have := le_of_zpow_le_zpow_of_lt_one₃ ht0 ht.1 hc.le
      have : D V = 0 := by omega
      rw [this] at hc; exact lt_irrefl _ hc
    simpa using this
  have hPneg : D P < 0 := by rw [hDP]; norm_num
  refine ⟨hrk2, P, ?_, hzoff, fun t ht => ?_⟩
  · obtain ⟨t, ht⟩ := hunif P
    exact (pole_order_even_and_valuation_eq hF hy D hD P t ht hPneg).2.2
  · refine ⟨by rw [hD P t ht, hDP], ?_⟩
    rw [(pole_order_even_and_valuation_eq hF hy D hD P t ht hPneg).2.1, hDP]
    norm_num

end G
end PadicSections
