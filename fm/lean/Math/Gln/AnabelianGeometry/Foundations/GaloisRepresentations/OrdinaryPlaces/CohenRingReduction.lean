import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Reduction

namespace PadicSections.G.ResidueFieldReduction

noncomputable section

open PadicSections.G.RamifiedWittVectors PadicSections.G.RamifiedWittReduction

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem charP_w (w : ValuationSubring (HE.Cl K)) : CharP w p :=
  ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff (HE.Cl K) p x, ← map_natCast w.subtype x]
    exact (map_eq_zero_iff _ Subtype.val_injective).symm⟩

theorem perf_w (w : ValuationSubring (HE.Cl K)) : letI := charP_w w; PerfectRing w p := by
  letI := charP_w w
  refine PerfectRing.ofSurjective w p ?_
  intro x
  set y := (frobeniusEquiv (HE.Cl K) p).symm (x : HE.Cl K) with hy
  have hyp : y ^ p = x := by
    have := frobenius_apply_frobeniusEquiv_symm (HE.Cl K) p (x : HE.Cl K)
    rwa [frobenius_def] at this
  have hmem : y ∈ w := by
    rw [← w.valuation_le_one_iff]
    by_contra h
    push Not at h
    have h2 := one_lt_pow₀ h (Fact.out : p.Prime).ne_zero
    rw [← map_pow, hyp] at h2
    exact absurd ((w.valuation_le_one_iff _).mpr x.2) (not_le.mpr h2)
  refine ⟨⟨y, hmem⟩, ?_⟩
  apply Subtype.ext
  simp [frobenius_def, hyp]

theorem kSet_le (w : ValuationSubring (HE.Cl K)) {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) : w.valuation x ≤ 1 := by
  obtain ⟨n, hn, hx⟩ := hx
  by_contra h
  push Not at h
  have h2 : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have := pow_lt_pow_right₀ h h2
  rw [pow_one, ← map_pow, hx] at this
  exact lt_irrefl _ this

theorem valuation_of_mem_constantField (w : ValuationSubring (HE.Cl K)) {x : HE.Cl K} (hx : x ∈ HR.kF (K := K) p) (h0 : x ≠ 0) :
    w.valuation x = 1 := by
  have hc : CharP (HE.Cl K) p := inferInstance
  have h1 := HR.FrobeniusFixedConstants.mem_kF (Fact.out : p.Prime) hc hx
  have a := kSet_le w h1
  have b := kSet_le w (HR.FrobeniusFixedConstants.kSet_inv h1)
  rw [map_inv₀] at b
  have hv : w.valuation x ≠ 0 := by simpa using h0
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.mpr hv)).mp b)

theorem CO_red (E : Polynomial ℤ) {Ω : Type} [Field Ω] [CharP Ω p]
    (h4 : ∀ a b : Ω, pw p E Ω ∣ tc p E (a + b) - tc p E a - tc p E b) (F : Subfield Ω) (y : Ω) (hy : y ∈ F)
    {x : RamifiedWittVector p E Ω} (hx : x ∈ TeichmullerGeneratedSubring p E F y) : ∃ c ∈ F, pw p E Ω ∣ x - tc p E c := by
  have hx0 : x ∈ Subring.closure ({pw p E Ω, tc p E y} ∪ {x | ∃ a ∈ F, x = tc p E a ^ p ^ 0} ∪ {x | pw p E Ω ^ (0 + 1) ∣ x}) :=
    (iInf_le (fun n : ℕ => Subring.closure
      ({pw p E Ω, tc p E y} ∪ {x | ∃ a ∈ F, x = tc p E a ^ p ^ n} ∪ {x | pw p E Ω ^ (n + 1) ∣ x})) 0) hx
  clear hx
  induction hx0 using Subring.closure_induction with
  | mem z hz =>
    rcases hz with (hz | hz) | hz
    · rcases hz with rfl | rfl
      · exact ⟨0, zero_mem _, by rw [ramifiedTeichmuller_zero, sub_zero]⟩
      · exact ⟨y, hy, by rw [sub_self]; exact dvd_zero _⟩
    · obtain ⟨a, ha, rfl⟩ := hz
      exact ⟨a, ha, by rw [pow_zero, pow_one, sub_self]; exact dvd_zero _⟩
    · exact ⟨0, zero_mem _, by rw [ramifiedTeichmuller_zero, sub_zero]; simpa using hz⟩
  | zero => exact ⟨0, zero_mem _, by rw [ramifiedTeichmuller_zero, sub_zero]; exact dvd_zero _⟩
  | one => exact ⟨1, one_mem _, by rw [ramifiedTeichmuller_one, sub_self]; exact dvd_zero _⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha, hu⟩ := hu; obtain ⟨b, hb, hv⟩ := hv
    refine ⟨a + b, add_mem ha hb, ?_⟩
    have : u + v - tc p E (a + b) = (u - tc p E a) + (v - tc p E b) - (tc p E (a + b) - tc p E a - tc p E b) := by ring
    rw [this]; exact dvd_sub (dvd_add hu hv) (h4 a b)
  | neg u _ hu =>
    obtain ⟨a, ha, hu⟩ := hu
    refine ⟨-a, neg_mem ha, ?_⟩
    have h := h4 a (-a)
    rw [add_neg_cancel, ramifiedTeichmuller_zero] at h
    have : -u - tc p E (-a) = -(u - tc p E a) + (0 - tc p E a - tc p E (-a)) := by ring
    rw [this]; exact dvd_add (dvd_neg.mpr hu) h
  | mul u v _ _ hu hv =>
    obtain ⟨a, ha, hu⟩ := hu; obtain ⟨b, hb, hv⟩ := hv
    refine ⟨a * b, mul_mem ha hb, ?_⟩
    rw [ramifiedTeichmuller_mul]
    have : u * v - tc p E a * tc p E b = u * (v - tc p E b) + tc p E b * (u - tc p E a) := by ring
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hu _)

end

end PadicSections.G.ResidueFieldReduction
