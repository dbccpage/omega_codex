import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FractionFieldEmbedding

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PB p h} {n : ℕ}

theorem exists_convergent_subring (D : PB p h) (n : ℕ) : ∃ S : Subring (IteratedPowerSeries D.K), ∀ f, f ∈ S ↔ D.IsConvergentOverSubfield n f := by
  obtain ⟨S1, h1⟩ := T2_ring (K := D.K) (D.r_pos n) (D.ρ_pos n)
  obtain ⟨S2, h2⟩ := exists_subring_coeffs_mem_subfield D.F
  exact ⟨S1 ⊓ S2, fun f => by rw [Subring.mem_inf, h1, h2]; rfl⟩

def convergentSeriesSubring (D : PB p h) (n : ℕ) : Subring (IteratedPowerSeries D.K) := Classical.choose (exists_convergent_subring D n)
theorem mem_convergentSeriesSubring {f : IteratedPowerSeries D.K} : f ∈ convergentSeriesSubring D n ↔ D.IsConvergentOverSubfield n f := Classical.choose_spec (exists_convergent_subring D n) f

theorem levelRing_of_convergent {f : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) : D.A n D.F f := D.A_T2 n hf.1 hf.2
theorem convergent_add {f g : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) (hg : D.IsConvergentOverSubfield n g) : D.IsConvergentOverSubfield n (f + g) :=
  mem_convergentSeriesSubring.1 ((convergentSeriesSubring D n).add_mem (mem_convergentSeriesSubring.2 hf) (mem_convergentSeriesSubring.2 hg))
theorem convergent_mul {f g : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) (hg : D.IsConvergentOverSubfield n g) : D.IsConvergentOverSubfield n (f * g) :=
  mem_convergentSeriesSubring.1 ((convergentSeriesSubring D n).mul_mem (mem_convergentSeriesSubring.2 hf) (mem_convergentSeriesSubring.2 hg))
theorem convergent_neg {f : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) : D.IsConvergentOverSubfield n (-f) := mem_convergentSeriesSubring.1 ((convergentSeriesSubring D n).neg_mem (mem_convergentSeriesSubring.2 hf))
theorem convergent_sub {f g : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) (hg : D.IsConvergentOverSubfield n g) : D.IsConvergentOverSubfield n (f - g) :=
  mem_convergentSeriesSubring.1 ((convergentSeriesSubring D n).sub_mem (mem_convergentSeriesSubring.2 hf) (mem_convergentSeriesSubring.2 hg))
theorem convergent_one : D.IsConvergentOverSubfield n (1 : IteratedPowerSeries D.K) := mem_convergentSeriesSubring.1 (convergentSeriesSubring D n).one_mem
theorem convergent_zero₂ : D.IsConvergentOverSubfield n (0 : IteratedPowerSeries D.K) := mem_convergentSeriesSubring.1 (convergentSeriesSubring D n).zero_mem
theorem convergent_sum {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries D.K) (hf : ∀ i ∈ s, D.IsConvergentOverSubfield n (f i)) :
    D.IsConvergentOverSubfield n (∑ i ∈ s, f i) := mem_convergentSeriesSubring.1 ((convergentSeriesSubring D n).sum_mem fun i hi => mem_convergentSeriesSubring.2 (hf i hi))
theorem convergent_prod {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries D.K) (hf : ∀ i ∈ s, D.IsConvergentOverSubfield n (f i)) :
    D.IsConvergentOverSubfield n (∏ i ∈ s, f i) := mem_convergentSeriesSubring.1 ((convergentSeriesSubring D n).prod_mem fun i hi => mem_convergentSeriesSubring.2 (hf i hi))
theorem convergent_pow {f : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) (k : ℕ) : D.IsConvergentOverSubfield n (f ^ k) := mem_convergentSeriesSubring.1 ((convergentSeriesSubring D n).pow_mem (mem_convergentSeriesSubring.2 hf) k)

variable (hG : spectralNormMultiplicative D n)

def convergentFractionSubfield : Subfield (bkΦ hG) where
  carrier := {x | ∃ a b, D.IsConvergentOverSubfield n a ∧ D.IsConvergentOverSubfield n b ∧ b ≠ 0 ∧ x = toLevelFractionField hG a / toLevelFractionField hG b}
  mul_mem' := by
    rintro _ _ ⟨a, b, ha, hb, hb0, rfl⟩ ⟨c, d, hc, hd, hd0, rfl⟩
    refine ⟨a * c, b * d, convergent_mul ha hc, convergent_mul hb hd, mul_ne_zero hb0 hd0, ?_⟩
    rw [toLevelFractionField_mul hG (levelRing_of_convergent ha) (levelRing_of_convergent hc), toLevelFractionField_mul hG (levelRing_of_convergent hb) (levelRing_of_convergent hd), div_mul_div_comm]
  one_mem' := ⟨1, 1, convergent_one, convergent_one, one_ne_zero, by rw [toFractionField_one, div_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, ha, hb, hb0, rfl⟩ ⟨c, d, hc, hd, hd0, rfl⟩
    refine ⟨a * d + b * c, b * d, convergent_add (convergent_mul ha hd) (convergent_mul hb hc), convergent_mul hb hd,
      mul_ne_zero hb0 hd0, ?_⟩
    have hb1 : toLevelFractionField hG b ≠ 0 := fun h0 => hb0 ((toLevelFractionField_eq_zero_iff hG (levelRing_of_convergent hb)).1 h0)
    have hd1 : toLevelFractionField hG d ≠ 0 := fun h0 => hd0 ((toLevelFractionField_eq_zero_iff hG (levelRing_of_convergent hd)).1 h0)
    rw [div_add_div _ _ hb1 hd1, toLevelFractionField_add hG (levelRing_of_convergent (convergent_mul ha hd)) (levelRing_of_convergent (convergent_mul hb hc)),
      toLevelFractionField_mul hG (levelRing_of_convergent ha) (levelRing_of_convergent hd), toLevelFractionField_mul hG (levelRing_of_convergent hb) (levelRing_of_convergent hc), toLevelFractionField_mul hG (levelRing_of_convergent hb) (levelRing_of_convergent hd)]
  zero_mem' := ⟨0, 1, convergent_zero₂, convergent_one, one_ne_zero, by rw [toLevelFractionField_zero, zero_div]⟩
  neg_mem' := by
    rintro _ ⟨a, b, ha, hb, hb0, rfl⟩
    exact ⟨-a, b, convergent_neg ha, hb, hb0, by rw [toLevelFractionField_neg hG (levelRing_of_convergent ha), neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a, b, ha, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, 1, convergent_zero₂, convergent_one, one_ne_zero, by rw [ha0, toLevelFractionField_zero, zero_div, inv_zero, zero_div]⟩
    · exact ⟨b, a, hb, ha, ha0, by rw [inv_div]⟩

theorem mem_convergentFractionSubfield {x : bkΦ hG} : x ∈ convergentFractionSubfield hG ↔ ∃ a b, D.IsConvergentOverSubfield n a ∧ D.IsConvergentOverSubfield n b ∧ b ≠ 0 ∧ x = toLevelFractionField hG a / toLevelFractionField hG b :=
  Iff.rfl

theorem toLevelFractionField_mem_convergentFractionSubfield {f : IteratedPowerSeries D.K} (hf : D.IsConvergentOverSubfield n f) : toLevelFractionField hG f ∈ convergentFractionSubfield hG :=
  ⟨f, 1, hf, convergent_one, one_ne_zero, by rw [toFractionField_one, div_one]⟩

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
