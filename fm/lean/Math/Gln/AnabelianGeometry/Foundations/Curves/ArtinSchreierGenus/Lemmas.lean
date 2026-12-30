import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityValuation
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

theorem le_of_zpow_le_zpow_of_lt_one₃ {G : Type} [LinearOrderedCommGroupWithZero G] {w : G} (hw0 : w ≠ 0)
    (hw : w < 1) {a b : ℤ} (h : w ^ a ≤ w ^ b) : b ≤ a := by
  have hu : 1 < w⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 hw0)).2 hw
  have key : ∀ z : ℤ, w ^ z = w⁻¹ ^ (-z) := fun z => by rw [inv_zpow', neg_neg]
  rw [key a, key b] at h
  have := (zpow_le_zpow_iff_right₀ hu).1 h
  omega

theorem eq_of_zpow_eq_zpow_of_lt_one {G : Type} [LinearOrderedCommGroupWithZero G] {w : G} (hw0 : w ≠ 0)
    (hw : w < 1) {a b : ℤ} (h : w ^ a = w ^ b) : a = b :=
  le_antisymm (le_of_zpow_le_zpow_of_lt_one₃ hw0 hw h.ge) (le_of_zpow_le_zpow_of_lt_one₃ hw0 hw h.le)

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem artinSchreier_valuation_at_pole [IsAlgClosed K] (hF : IsFunField K Y) {p : ℕ} (hp : p.Prime)
    (f : K[X]) (hd : 0 < f.natDegree) (hpd : ¬ p ∣ f.natDegree) (z y : Y)
    (hy : y ^ p - y = aeval z f) (D : HDiv K Y) (hD : IsDivOf K Y z D) (V : HPlace K Y)
    (t : Y) (ht : IsUnif V t) (hV : D V < 0) :
    (p : ℤ) ∣ D V ∧ V.1.valuation y = V.1.valuation t ^ ((f.natDegree : ℤ) * D V / p) ∧ z ∉ V.1 := by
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
  obtain ⟨-, hy1, hyz⟩ := artinSchreier_valuation_at_infinity p hp.two_le f hd z y hy V hzV
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
  obtain ⟨Dy, hDy⟩ := (PadicSections.V.CBaseT_base K Y hF).2.2.1 y hy0
  have hyv : V.1.valuation y = V.1.valuation t ^ Dy V := hDy V t ht
  rw [hyv, hzv, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at hyz
  have he := eq_of_zpow_eq_zpow_of_lt_one ht0 ht.1 hyz
  have hdvd : (p : ℤ) ∣ D V := by
    have h1 : (p : ℤ) ∣ (f.natDegree : ℤ) * D V := ⟨Dy V, by linarith [he]⟩
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    rcases hpz.dvd_or_dvd h1 with h | h
    · exact absurd (Int.natCast_dvd_natCast.1 h) hpd
    · exact h
  refine ⟨hdvd, ?_, hzV⟩
  rw [hyv]
  congr 1
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [show (f.natDegree : ℤ) * D V = Dy V * p by linarith [he], Int.mul_ediv_cancel _ hp0]

theorem aeval_mem_place_of_mem₂ (V : HPlace K Y) (f : K[X]) (z : Y) (hz : z ∈ V.1) :
    aeval z f ∈ V.1 := by
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem V.1.toSubring fun i _ => ?_
  show _ ∈ V.1
  rw [Algebra.smul_def]
  exact V.1.mul_mem _ _ (V.2.1 _) (V.1.pow_mem hz i)

theorem artinSchreier_root_mem_place_of_mem (V : HPlace K Y) {p : ℕ} (hp : 2 ≤ p) (f : K[X]) (z y : Y)
    (hy : y ^ p - y = aeval z f) (hz : z ∈ V.1) : y ∈ V.1 := by
  by_contra hyV
  have hy1 : 1 < V.1.valuation y := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact hyV
  have hlt : V.1.valuation y < V.1.valuation y ^ p := by
    calc V.1.valuation y = V.1.valuation y ^ 1 := (pow_one _).symm
      _ < V.1.valuation y ^ p := pow_lt_pow_right₀ hy1 (by omega)
  have h1 : V.1.valuation (y ^ p - y) = V.1.valuation y ^ p := by
    rw [← map_pow]; exact Valuation.map_sub_eq_of_lt_left _ (by rwa [map_pow])
  have h2 : V.1.valuation (y ^ p - y) ≤ 1 := by
    rw [V.1.valuation_le_one_iff, hy]; exact aeval_mem_place_of_mem₂ V f z hz
  rw [h1] at h2
  exact absurd (lt_of_lt_of_le (hy1.trans hlt) h2) (lt_irrefl _)

theorem artinSchreier_pole_valuation [IsAlgClosed K] {p : ℕ} (hp : p.Prime) (f : K[X]) (hd : 0 < f.natDegree)
    (hpd : ¬ p ∣ f.natDegree) (z y : Y) (hz : Transcendental K z) (hy : y ^ p - y = aeval z f)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) :
    Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = p ∧
      ∃ P : HPlace K Y, z ∉ P.1 ∧ (∀ V : HPlace K Y, V ≠ P → z ∈ V.1 ∧ y ∈ V.1) ∧
        ∀ t : Y, IsUnif P t → P.1.valuation z = P.1.valuation t ^ (-(p : ℤ)) ∧
          P.1.valuation y = P.1.valuation t ^ (-(f.natDegree : ℤ)) := by
  classical
  have hF := isFunField_of_artinSchreier_generators hp.two_le f z y hz hy hgen
  obtain ⟨⟨D, hD⟩, hall⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds K Y hF z hz
  obtain ⟨hfd, hrk⟩ := hall D hD
  have hle := (finiteDimensional_adjoin_and_finrank_le_of_artinSchreier hp.two_le f z y hy hgen).2
  have hpos : 0 < Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y := Module.finrank_pos
  obtain ⟨-, hunif, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base K Y hF
  set E := PadicSections.O.DivisorPolePart₂ D with hEdef
  have hE : ∀ V, E V = max (-(D V)) 0 := fun V => Finsupp.mapRange_apply
  have hsum : HDiv.deg E = ∑ V ∈ E.support, E V := by
    unfold HDiv.deg Finsupp.sum
    refine Finset.sum_congr rfl fun V _ => ?_
    show E V * (V.deg : ℤ) = E V
    rw [hdeg1 V]; simp
  have hge : ∀ V ∈ E.support, (p : ℤ) ≤ E V := by
    intro V hV
    rw [Finsupp.mem_support_iff, hE] at hV
    have hneg : D V < 0 := by by_contra h; apply hV; simp only [max_eq_right_iff]; omega
    obtain ⟨t, ht⟩ := hunif V
    obtain ⟨⟨c, hc⟩, -, -⟩ := artinSchreier_valuation_at_pole hF hp f hd hpd z y hy D hD V t ht hneg
    rw [hE]
    have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
    have : c < 0 := by
      by_contra h; push Not at h
      have : (0 : ℤ) ≤ p * c := mul_nonneg (by omega) h
      omega
    have : (p : ℤ) * c ≤ -p := by nlinarith
    rw [hc]; omega
  have hcard : (p : ℤ) * E.support.card ≤ ∑ V ∈ E.support, E V := by
    have := Finset.card_nsmul_le_sum E.support (fun V => E V) (p : ℤ) hge
    simpa [nsmul_eq_mul, mul_comm] using this
  rw [← hsum, ← hrk] at hcard
  have hc1 : E.support.card = 1 := by
    have hc0 : E.support.card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero] at h0
      rw [h0, Finset.sum_empty, ← hrk] at hsum
      omega
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    by_contra h1
    have : (2 : ℤ) ≤ E.support.card := by exact_mod_cast (show 2 ≤ E.support.card by omega)
    have : (p : ℤ) * 2 ≤ (p : ℤ) * E.support.card := by nlinarith
    have : (Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y : ℤ) ≤ p := by exact_mod_cast hle
    nlinarith
  obtain ⟨P, hP⟩ := Finset.card_eq_one.1 hc1
  rw [hP, Finset.sum_singleton, ← hrk] at hsum
  have hPge := hge P (by rw [hP]; exact Finset.mem_singleton_self P)
  have hrkp : Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = p := by
    have : (Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y : ℤ) ≤ p := by exact_mod_cast hle
    have : (Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y : ℤ) = p := by
      have := hsum ▸ hPge; omega
    exact_mod_cast this
  have hDP : D P = -(p : ℤ) := by
    have h := hsum
    rw [hE, hrkp] at h
    rw [hE] at hPge
    have : ¬ (0 : ℤ) ≥ -(D P) := by
      intro h0; rw [max_eq_right h0] at h; have := hp.pos; omega
    rw [max_eq_left (by omega)] at h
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
  have hPneg : D P < 0 := by rw [hDP]; have := hp.pos; omega
  refine ⟨hrkp, P, ?_, fun V hV => ⟨hzoff V hV, artinSchreier_root_mem_place_of_mem V hp.two_le f z y hy (hzoff V hV)⟩,
    fun t ht => ?_⟩
  · obtain ⟨t, ht⟩ := hunif P
    exact (artinSchreier_valuation_at_pole hF hp f hd hpd z y hy D hD P t ht hPneg).2.2
  · refine ⟨by rw [hD P t ht, hDP], ?_⟩
    rw [(artinSchreier_valuation_at_pole hF hp f hd hpd z y hy D hD P t ht hPneg).2.1, hDP]
    congr 1
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [mul_neg, Int.neg_ediv_of_dvd (dvd_mul_left _ _), Int.mul_ediv_cancel _ hp0]

end G
end PadicSections
