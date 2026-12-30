import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FractionField

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxRing Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PB p h} {n : ℕ} (hG : spectralNormMultiplicative D n)

open Classical in
def toLevelFractionField (f : IteratedPowerSeries D.K) : bkΦ hG := if hf : f ∈ bkS D n then bkι hG ⟨f, hf⟩ else 0

theorem toLevelFractionField_eq {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : toLevelFractionField hG f = bkι hG ⟨f, (mem_levelSubring_iff D n).2 hf⟩ := by
  unfold toLevelFractionField
  rw [dif_pos ((mem_levelSubring_iff D n).2 hf)]

theorem norm_toLevelFractionField {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : ‖toLevelFractionField hG f‖ = D.sp n f := by
  rw [toLevelFractionField_eq hG hf, bkι_norm]

theorem toLevelFractionField_add {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) :
    toLevelFractionField hG (f + g) = toLevelFractionField hG f + toLevelFractionField hG g := by
  rw [toLevelFractionField_eq hG hf, toLevelFractionField_eq hG hg, toLevelFractionField_eq hG (levelRing_add hf hg), ← map_add]
  rfl

theorem toLevelFractionField_mul {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) :
    toLevelFractionField hG (f * g) = toLevelFractionField hG f * toLevelFractionField hG g := by
  rw [toLevelFractionField_eq hG hf, toLevelFractionField_eq hG hg, toLevelFractionField_eq hG (levelRing_mul hf hg), ← map_mul]
  rfl

theorem toLevelFractionField_neg {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : toLevelFractionField hG (-f) = -toLevelFractionField hG f := by
  rw [toLevelFractionField_eq hG hf, toLevelFractionField_eq hG (levelRing_neg hf), ← map_neg]
  rfl

theorem toLevelFractionField_sub {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) :
    toLevelFractionField hG (f - g) = toLevelFractionField hG f - toLevelFractionField hG g := by
  rw [toLevelFractionField_eq hG hf, toLevelFractionField_eq hG hg, toLevelFractionField_eq hG (levelRing_sub hf hg), ← map_sub]
  rfl

theorem toFractionField_one : toLevelFractionField hG (1 : IteratedPowerSeries D.K) = 1 := by
  rw [toLevelFractionField_eq hG levelRing_one, ← map_one (bkι hG)]
  rfl

theorem toLevelFractionField_zero : toLevelFractionField hG (0 : IteratedPowerSeries D.K) = 0 := by
  rw [toLevelFractionField_eq hG levelRing_zero, ← map_zero (bkι hG)]
  rfl

theorem toLevelFractionField_sum {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries D.K) (hf : ∀ i ∈ s, D.A n D.F (f i)) :
    toLevelFractionField hG (∑ i ∈ s, f i) = ∑ i ∈ s, toLevelFractionField hG (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toLevelFractionField_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      toLevelFractionField_add hG (hf a (Finset.mem_insert_self a s)) (levelRing_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem toLevelFractionField_prod {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries D.K) (hf : ∀ i ∈ s, D.A n D.F (f i)) :
    toLevelFractionField hG (∏ i ∈ s, f i) = ∏ i ∈ s, toLevelFractionField hG (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFractionField_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      toLevelFractionField_mul hG (hf a (Finset.mem_insert_self a s)) (levelRing_prod s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem toLevelFractionField_pow {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) (k : ℕ) : toLevelFractionField hG (f ^ k) = toLevelFractionField hG f ^ k := by
  induction k with
  | zero => simp [toFractionField_one]
  | succ k ih => rw [pow_succ, toLevelFractionField_mul hG (levelRing_pow hf k) hf, ih, pow_succ]

theorem toLevelFractionField_inj {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) (he : toLevelFractionField hG f = toLevelFractionField hG g) : f = g := by
  rw [toLevelFractionField_eq hG hf, toLevelFractionField_eq hG hg] at he
  have := bkι_inj hG he
  exact congrArg Subtype.val this

theorem toLevelFractionField_eq_zero_iff {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : toLevelFractionField hG f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    exact toLevelFractionField_inj hG hf levelRing_zero (h0.trans (toLevelFractionField_zero hG).symm)
  · intro h0
    rw [h0, toLevelFractionField_zero]

theorem exists_eq_toLevelFractionField_div (x : bkΦ hG) : ∃ a b : IteratedPowerSeries D.K, D.A n D.F a ∧ D.A n D.F b ∧ b ≠ 0 ∧
    x = toLevelFractionField hG a / toLevelFractionField hG b := by
  obtain ⟨a, b, hb, hx⟩ := fracAbsFun_rep x.ofAbs
  refine ⟨a, b, (mem_levelSubring_iff D n).1 a.2, (mem_levelSubring_iff D n).1 b.2, fun h0 => hb (Subtype.ext h0), ?_⟩
  rw [toLevelFractionField_eq hG ((mem_levelSubring_iff D n).1 a.2), toLevelFractionField_eq hG ((mem_levelSubring_iff D n).1 b.2)]
  have e1 : x = (WithAbs.equiv (fractionFieldAbsoluteValue hG)).symm x.ofAbs := rfl
  rw [e1, hx, map_div₀]
  rfl

theorem levelFractionField_ringHom_ext (φ ψ : bkΦ hG →+* bkΦ hG) (he : ∀ f, D.A n D.F f → φ (toLevelFractionField hG f) = ψ (toLevelFractionField hG f)) :
    φ = ψ := by
  ext x
  obtain ⟨a, b, ha, hb, -, rfl⟩ := exists_eq_toLevelFractionField_div hG x
  rw [map_div₀, map_div₀, he a ha, he b hb]

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
