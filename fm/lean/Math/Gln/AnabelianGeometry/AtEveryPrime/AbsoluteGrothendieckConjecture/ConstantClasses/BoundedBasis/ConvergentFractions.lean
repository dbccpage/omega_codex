import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.ConvergentFractions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FractionFieldEmbedding

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PBAtEveryPrime p h} {n : ℕ}

theorem exists_convergent_subring_atEveryPrime (D : PBAtEveryPrime p h) (n : ℕ) : ∃ S : Subring (IteratedPowerSeries D.K), ∀ f, f ∈ S ↔ D.IsConvergentOverSubfield n f := by
  obtain ⟨S1, h1⟩ := T2_ring (K := D.K) (D.r_pos n) (D.ρ_pos n)
  obtain ⟨S2, h2⟩ := exists_subring_coeffs_mem_subfield D.F
  exact ⟨S1 ⊓ S2, fun f => by rw [Subring.mem_inf, h1, h2]; rfl⟩

def convergentSeriesSubringAtEveryPrime (D : PBAtEveryPrime p h) (n : ℕ) : Subring (IteratedPowerSeries D.K) := Classical.choose (exists_convergent_subring_atEveryPrime D n)

theorem mem_convergentSeriesSubring_atEveryPrime {f : IteratedPowerSeries D.K} : f ∈ convergentSeriesSubringAtEveryPrime D n ↔ D.IsConvergentOverSubfield n f := Classical.choose_spec (exists_convergent_subring_atEveryPrime D n) f

theorem levelRing_of_convergent_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) : D.A n D.F f := D.A_T2 n hf.1 hf.2

theorem convergent_add_atEveryPrime {f g : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) (hg : D.IsConvergentOverSubfield n g) : D.IsConvergentOverSubfield n (f + g) :=
  mem_convergentSeriesSubring_atEveryPrime.1 ((convergentSeriesSubringAtEveryPrime D n).add_mem (mem_convergentSeriesSubring_atEveryPrime.2 hf) (mem_convergentSeriesSubring_atEveryPrime.2 hg))

theorem convergent_mul_atEveryPrime {f g : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) (hg : D.IsConvergentOverSubfield n g) : D.IsConvergentOverSubfield n (f * g) :=
  mem_convergentSeriesSubring_atEveryPrime.1 ((convergentSeriesSubringAtEveryPrime D n).mul_mem (mem_convergentSeriesSubring_atEveryPrime.2 hf) (mem_convergentSeriesSubring_atEveryPrime.2 hg))

theorem convergent_neg_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) : D.IsConvergentOverSubfield n (-f) := mem_convergentSeriesSubring_atEveryPrime.1 ((convergentSeriesSubringAtEveryPrime D n).neg_mem (mem_convergentSeriesSubring_atEveryPrime.2 hf))

theorem convergent_sub_atEveryPrime {f g : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) (hg : D.IsConvergentOverSubfield n g) : D.IsConvergentOverSubfield n (f - g) :=
  mem_convergentSeriesSubring_atEveryPrime.1 ((convergentSeriesSubringAtEveryPrime D n).sub_mem (mem_convergentSeriesSubring_atEveryPrime.2 hf) (mem_convergentSeriesSubring_atEveryPrime.2 hg))

theorem convergent_one_atEveryPrime : D.IsConvergentOverSubfield n (1 : IteratedPowerSeries D.K) := mem_convergentSeriesSubring_atEveryPrime.1 (convergentSeriesSubringAtEveryPrime D n).one_mem

theorem convergent_zero₂_atEveryPrime : D.IsConvergentOverSubfield n (0 : IteratedPowerSeries D.K) := mem_convergentSeriesSubring_atEveryPrime.1 (convergentSeriesSubringAtEveryPrime D n).zero_mem

theorem convergent_sum_atEveryPrime {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries D.K) (hf : ∀ i ∈ s, D.IsConvergentOverSubfield n (f i)) :
    D.IsConvergentOverSubfield n (∑ i ∈ s, f i) := mem_convergentSeriesSubring_atEveryPrime.1 ((convergentSeriesSubringAtEveryPrime D n).sum_mem fun i hi => mem_convergentSeriesSubring_atEveryPrime.2 (hf i hi))

theorem convergent_prod_atEveryPrime {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries D.K) (hf : ∀ i ∈ s, D.IsConvergentOverSubfield n (f i)) :
    D.IsConvergentOverSubfield n (∏ i ∈ s, f i) := mem_convergentSeriesSubring_atEveryPrime.1 ((convergentSeriesSubringAtEveryPrime D n).prod_mem fun i hi => mem_convergentSeriesSubring_atEveryPrime.2 (hf i hi))
variable (hG : spectralNormMultiplicativeAtEveryPrime D n)

def convergentFractionSubfieldAtEveryPrime : Subfield (bkΦAtEveryPrime hG) where
  carrier := {x | ∃ a b, D.IsConvergentOverSubfield n a ∧ D.IsConvergentOverSubfield n b ∧ b ≠ 0 ∧ x = toLevelFractionFieldAtEveryPrime hG a / toLevelFractionFieldAtEveryPrime hG b}
  mul_mem' := by
    rintro _ _ ⟨a, b, ha, hb, hb0, rfl⟩ ⟨c, d, hc, hd, hd0, rfl⟩
    refine ⟨a * c, b * d, convergent_mul_atEveryPrime ha hc, convergent_mul_atEveryPrime hb hd, mul_ne_zero hb0 hd0, ?_⟩
    rw [toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime ha) (levelRing_of_convergent_atEveryPrime hc), toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hb) (levelRing_of_convergent_atEveryPrime hd), div_mul_div_comm]
  one_mem' := ⟨1, 1, convergent_one_atEveryPrime, convergent_one_atEveryPrime, one_ne_zero, by rw [toFractionField_one_atEveryPrime, div_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, ha, hb, hb0, rfl⟩ ⟨c, d, hc, hd, hd0, rfl⟩
    refine ⟨a * d + b * c, b * d, convergent_add_atEveryPrime (convergent_mul_atEveryPrime ha hd) (convergent_mul_atEveryPrime hb hc), convergent_mul_atEveryPrime hb hd,
      mul_ne_zero hb0 hd0, ?_⟩
    have hb1 : toLevelFractionFieldAtEveryPrime hG b ≠ 0 := fun h0 => hb0 ((toLevelFractionField_eq_zero_iff_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hb)).1 h0)
    have hd1 : toLevelFractionFieldAtEveryPrime hG d ≠ 0 := fun h0 => hd0 ((toLevelFractionField_eq_zero_iff_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hd)).1 h0)
    rw [div_add_div _ _ hb1 hd1, toLevelFractionField_add_atEveryPrime hG (levelRing_of_convergent_atEveryPrime (convergent_mul_atEveryPrime ha hd)) (levelRing_of_convergent_atEveryPrime (convergent_mul_atEveryPrime hb hc)),
      toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime ha) (levelRing_of_convergent_atEveryPrime hd), toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hb) (levelRing_of_convergent_atEveryPrime hc), toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hb) (levelRing_of_convergent_atEveryPrime hd)]
  zero_mem' := ⟨0, 1, convergent_zero₂_atEveryPrime, convergent_one_atEveryPrime, one_ne_zero, by rw [toLevelFractionField_zero_atEveryPrime, zero_div]⟩
  neg_mem' := by
    rintro _ ⟨a, b, ha, hb, hb0, rfl⟩
    exact ⟨-a, b, convergent_neg_atEveryPrime ha, hb, hb0, by rw [toLevelFractionField_neg_atEveryPrime hG (levelRing_of_convergent_atEveryPrime ha), neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a, b, ha, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, 1, convergent_zero₂_atEveryPrime, convergent_one_atEveryPrime, one_ne_zero, by rw [ha0, toLevelFractionField_zero_atEveryPrime, zero_div, inv_zero, zero_div]⟩
    · exact ⟨b, a, hb, ha, ha0, by rw [inv_div]⟩

theorem toLevelFractionField_mem_convergentFractionSubfield_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) : toLevelFractionFieldAtEveryPrime hG f ∈ convergentFractionSubfieldAtEveryPrime hG :=
  ⟨f, 1, hf, convergent_one_atEveryPrime, one_ne_zero, by rw [toFractionField_one_atEveryPrime, div_one]⟩

end

end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
