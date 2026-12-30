import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.FiniteValuationRings

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open IsDedekindDomain

section
variable {O K : Type} [CommRing O] [IsDomain O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K]

def AdicValuationSubring (w : HeightOneSpectrum O) : ValuationSubring K := (w.valuation K).valuationSubring

theorem algebraMap_mem_adicValuationSubring (w : HeightOneSpectrum O) (o : O) : algebraMap O K o ∈ AdicValuationSubring (K := K) w :=
  w.valuation_le_one (K := K) o

theorem mem_adicValuationSubring_iff (w : HeightOneSpectrum O) (x : K) :
    x ∈ AdicValuationSubring w ↔ w.valuation K x ≤ 1 := Iff.rfl

theorem adicValuationSubring_valuation_lt_one_iff (w : HeightOneSpectrum O) (x : K) :
    (AdicValuationSubring w).valuation x < 1 ↔ w.valuation K x < 1 :=
  (Valuation.isEquiv_valuation_valuationSubring (w.valuation K)).lt_one_iff_lt_one.symm

theorem mem_valuationCentre_adicValuationSubring_iff (w : HeightOneSpectrum O) (o : O) :
    o ∈ ValuationCentre (algebraMap O K) (AdicValuationSubring w) (algebraMap_mem_adicValuationSubring w) ↔ o ∈ w.asIdeal := by
  rw [mem_valuationCentre_iff, adicValuationSubring_valuation_lt_one_iff, w.valuation_lt_one_iff_mem]

theorem valuationCentre_adicValuationSubring (w : HeightOneSpectrum O) :
    ValuationCentre (algebraMap O K) (AdicValuationSubring w) (algebraMap_mem_adicValuationSubring w) = w.asIdeal :=
  Ideal.ext (mem_valuationCentre_adicValuationSubring_iff w)

theorem adicValuationSubring_ne_top (w : HeightOneSpectrum O) : AdicValuationSubring (K := K) w ≠ ⊤ := by
  intro htop
  obtain ⟨o, ho, ho0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have h1 : w.valuation K (algebraMap O K o) < 1 := (w.valuation_lt_one_iff_mem o).2 ho
  have hne : (algebraMap O K o) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 ho0
  have h2 : (algebraMap O K o)⁻¹ ∈ AdicValuationSubring (K := K) w := by rw [htop]; trivial
  rw [mem_adicValuationSubring_iff, map_inv₀] at h2
  have h0 : 0 < w.valuation K (algebraMap O K o) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hne
  have := (inv_le_one₀ h0).1 h2
  exact absurd h1 (not_lt.2 this)

theorem mem_range_of_forall_mem_adicValuationSubring (x : K) (h : ∀ w : HeightOneSpectrum O, x ∈ AdicValuationSubring (K := K) w) :
    ∃ o : O, algebraMap O K o = x :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one K x h

theorem exists_eq_algebraMap_div_algebraMap (x : K) : ∃ b c : O, c ≠ 0 ∧ x = algebraMap O K b / algebraMap O K c := by
  obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := O) x
  exact ⟨b, c, nonZeroDivisors.ne_zero hc, rfl⟩

theorem exists_eq_adicValuationSubring_of_ne_top (v : ValuationSubring K) (hv : ∀ o : O, algebraMap O K o ∈ v) (htop : v ≠ ⊤) :
    ∃ w : HeightOneSpectrum O, v = AdicValuationSubring w := by
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  set P := ValuationCentre (algebraMap O K) v hv with hPdef
  have hP : P ≠ ⊥ := by
    intro hb
    apply htop
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb0, rfl⟩ := exists_eq_algebraMap_div_algebraMap (O := O) x
    have hvb : v.valuation (algebraMap O K b) = 1 := by
      refine le_antisymm ((v.valuation_le_one_iff _).2 (hv b)) (not_lt.1 fun hlt => ?_)
      have : b ∈ P := (mem_valuationCentre_iff _ v hv b).2 hlt
      rw [hb, Ideal.mem_bot] at this
      exact hb0 this
    rw [← v.valuation_le_one_iff, map_div₀, hvb, div_one]
    exact (v.valuation_le_one_iff _).2 (hv a)
  let w : HeightOneSpectrum O := ⟨P, inferInstance, hP⟩
  refine ⟨w, le_antisymm ?_ ?_⟩
  · exact le_of_valuationCentre_eq (algebraMap O K) hinj exists_eq_algebraMap_div_algebraMap v (AdicValuationSubring w) hv (algebraMap_mem_adicValuationSubring w)
      (valuationCentre_adicValuationSubring w).symm hP
  · refine le_of_valuationCentre_eq (algebraMap O K) hinj exists_eq_algebraMap_div_algebraMap (AdicValuationSubring w) v (algebraMap_mem_adicValuationSubring w) hv
      (valuationCentre_adicValuationSubring w) ?_
    rw [valuationCentre_adicValuationSubring w]; exact hP

theorem exists_ideal_pow_mul_mem_range_algebraMap (I : Ideal O) (x : K)
    (h : ∀ w : HeightOneSpectrum O, ¬ I ≤ w.asIdeal → x ∈ AdicValuationSubring w) :
    ∃ N : ℕ, ∀ a ∈ I ^ N, ∃ b : O, algebraMap O K a * x = algebraMap O K b := by
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  let T : Ideal O :=
    { carrier := {a | ∃ b : O, algebraMap O K a * x = algebraMap O K b}
      add_mem' := by
        rintro a c ⟨b1, h1⟩ ⟨b2, h2⟩
        exact ⟨b1 + b2, by rw [map_add, add_mul, h1, h2, map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨b, hb⟩
        exact ⟨c * b, by rw [smul_eq_mul, map_mul, mul_assoc, hb, map_mul]⟩ }
  have hT : ∀ a, a ∈ T ↔ ∃ b : O, algebraMap O K a * x = algebraMap O K b := fun _ => Iff.rfl
  have hle : I ≤ T.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro J ⟨hTJ, hJ⟩
    obtain ⟨b, c, hc, hx⟩ := exists_eq_algebraMap_div_algebraMap (O := O) x
    have hcT : c ∈ T := (hT c).2 ⟨b, by
      rw [hx, mul_div_cancel₀ _ ((map_ne_zero_iff _ hinj).2 hc)]⟩
    have hJ0 : J ≠ ⊥ := by
      intro hb
      have := hTJ hcT
      rw [hb, Ideal.mem_bot] at this
      exact hc this
    let w : HeightOneSpectrum O := ⟨J, hJ, hJ0⟩
    by_contra hIJ
    have hxw := h w hIJ
    have hPw : ValuationCentre (algebraMap O K) (AdicValuationSubring w) (algebraMap_mem_adicValuationSubring w) ≠ ⊥ := by
      rw [valuationCentre_adicValuationSubring w]; exact hJ0
    obtain ⟨a, s, hs, hxs⟩ := exists_eq_div_notMem_valuationCentre (algebraMap O K) hinj exists_eq_algebraMap_div_algebraMap (AdicValuationSubring w)
      (algebraMap_mem_adicValuationSubring w) hPw x hxw
    have hs0 : algebraMap O K s ≠ 0 := by
      intro h0
      apply hs
      rw [(map_eq_zero_iff _ hinj).1 h0]
      exact Ideal.zero_mem _
    have hsT : s ∈ T := (hT s).2 ⟨a, by rw [hxs, mul_div_cancel₀ _ hs0]⟩
    rw [mem_valuationCentre_adicValuationSubring_iff w] at hs
    exact hs (hTJ hsT)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle (IsNoetherian.noetherian I)
  exact ⟨N, fun a ha => (hT a).1 (hN ha)⟩

end

end Hzk
end G
end PadicSections
