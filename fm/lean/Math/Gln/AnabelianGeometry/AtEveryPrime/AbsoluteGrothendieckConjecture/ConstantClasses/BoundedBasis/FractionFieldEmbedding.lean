import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FractionFieldEmbedding
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FractionField

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxRing Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {D : PBAtEveryPrime p h} {n : ℕ} (hG : spectralNormMultiplicativeAtEveryPrime D n)

open Classical in
def toLevelFractionFieldAtEveryPrime (f : IteratedPowerSeries D.K) : bkΦAtEveryPrime hG := if hf : f ∈ bkSAtEveryPrime D n then bkιAtEveryPrime hG ⟨f, hf⟩ else 0

theorem toLevelFractionField_eq_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : toLevelFractionFieldAtEveryPrime hG f = bkιAtEveryPrime hG ⟨f, (mem_levelSubring_iff_atEveryPrime D n).2 hf⟩ := by
  unfold toLevelFractionFieldAtEveryPrime
  rw [dif_pos ((mem_levelSubring_iff_atEveryPrime D n).2 hf)]

theorem norm_toLevelFractionField_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : ‖toLevelFractionFieldAtEveryPrime hG f‖ = D.sp n f := by
  rw [toLevelFractionField_eq_atEveryPrime hG hf, bkι_norm_atEveryPrime]

theorem toLevelFractionField_add_atEveryPrime {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) :
    toLevelFractionFieldAtEveryPrime hG (f + g) = toLevelFractionFieldAtEveryPrime hG f + toLevelFractionFieldAtEveryPrime hG g := by
  rw [toLevelFractionField_eq_atEveryPrime hG hf, toLevelFractionField_eq_atEveryPrime hG hg, toLevelFractionField_eq_atEveryPrime hG (levelRing_add_atEveryPrime hf hg), ← map_add]
  rfl

theorem toLevelFractionField_mul_atEveryPrime {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) :
    toLevelFractionFieldAtEveryPrime hG (f * g) = toLevelFractionFieldAtEveryPrime hG f * toLevelFractionFieldAtEveryPrime hG g := by
  rw [toLevelFractionField_eq_atEveryPrime hG hf, toLevelFractionField_eq_atEveryPrime hG hg, toLevelFractionField_eq_atEveryPrime hG (levelRing_mul_atEveryPrime hf hg), ← map_mul]
  rfl

theorem toLevelFractionField_neg_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : toLevelFractionFieldAtEveryPrime hG (-f) = -toLevelFractionFieldAtEveryPrime hG f := by
  rw [toLevelFractionField_eq_atEveryPrime hG hf, toLevelFractionField_eq_atEveryPrime hG (levelRing_neg_atEveryPrime hf), ← map_neg]
  rfl

theorem toLevelFractionField_sub_atEveryPrime {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) :
    toLevelFractionFieldAtEveryPrime hG (f - g) = toLevelFractionFieldAtEveryPrime hG f - toLevelFractionFieldAtEveryPrime hG g := by
  rw [toLevelFractionField_eq_atEveryPrime hG hf, toLevelFractionField_eq_atEveryPrime hG hg, toLevelFractionField_eq_atEveryPrime hG (levelRing_sub_atEveryPrime hf hg), ← map_sub]
  rfl

theorem toFractionField_one_atEveryPrime : toLevelFractionFieldAtEveryPrime hG (1 : IteratedPowerSeries D.K) = 1 := by
  rw [toLevelFractionField_eq_atEveryPrime hG levelRing_one_atEveryPrime, ← map_one (bkιAtEveryPrime hG)]
  rfl

theorem toLevelFractionField_zero_atEveryPrime : toLevelFractionFieldAtEveryPrime hG (0 : IteratedPowerSeries D.K) = 0 := by
  rw [toLevelFractionField_eq_atEveryPrime hG levelRing_zero_atEveryPrime, ← map_zero (bkιAtEveryPrime hG)]
  rfl

theorem toLevelFractionField_sum_atEveryPrime {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries D.K) (hf : ∀ i ∈ s, D.A n D.F (f i)) :
    toLevelFractionFieldAtEveryPrime hG (∑ i ∈ s, f i) = ∑ i ∈ s, toLevelFractionFieldAtEveryPrime hG (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toLevelFractionField_zero_atEveryPrime]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      toLevelFractionField_add_atEveryPrime hG (hf a (Finset.mem_insert_self a s)) (levelRing_sum_atEveryPrime s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem toLevelFractionField_prod_atEveryPrime {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries D.K) (hf : ∀ i ∈ s, D.A n D.F (f i)) :
    toLevelFractionFieldAtEveryPrime hG (∏ i ∈ s, f i) = ∏ i ∈ s, toLevelFractionFieldAtEveryPrime hG (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFractionField_one_atEveryPrime]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      toLevelFractionField_mul_atEveryPrime hG (hf a (Finset.mem_insert_self a s)) (levelRing_prod_atEveryPrime s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem toLevelFractionField_pow_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) (k : ℕ) : toLevelFractionFieldAtEveryPrime hG (f ^ k) = toLevelFractionFieldAtEveryPrime hG f ^ k := by
  induction k with
  | zero => simp [toFractionField_one_atEveryPrime]
  | succ k ih => rw [pow_succ, toLevelFractionField_mul_atEveryPrime hG (levelRing_pow_atEveryPrime hf k) hf, ih, pow_succ]

theorem toLevelFractionField_inj_atEveryPrime {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) (he : toLevelFractionFieldAtEveryPrime hG f = toLevelFractionFieldAtEveryPrime hG g) : f = g := by
  rw [toLevelFractionField_eq_atEveryPrime hG hf, toLevelFractionField_eq_atEveryPrime hG hg] at he
  have := bkι_inj_atEveryPrime hG he
  exact congrArg Subtype.val this

theorem toLevelFractionField_eq_zero_iff_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : toLevelFractionFieldAtEveryPrime hG f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    exact toLevelFractionField_inj_atEveryPrime hG hf levelRing_zero_atEveryPrime (h0.trans (toLevelFractionField_zero_atEveryPrime hG).symm)
  · intro h0
    rw [h0, toLevelFractionField_zero_atEveryPrime]

theorem exists_eq_toLevelFractionField_div_atEveryPrime (x : bkΦAtEveryPrime hG) : ∃ a b : IteratedPowerSeries D.K, D.A n D.F a ∧ D.A n D.F b ∧ b ≠ 0 ∧
    x = toLevelFractionFieldAtEveryPrime hG a / toLevelFractionFieldAtEveryPrime hG b := by
  obtain ⟨a, b, hb, hx⟩ := fracAbsFun_rep x.ofAbs
  refine ⟨a, b, (mem_levelSubring_iff_atEveryPrime D n).1 a.2, (mem_levelSubring_iff_atEveryPrime D n).1 b.2, fun h0 => hb (Subtype.ext h0), ?_⟩
  rw [toLevelFractionField_eq_atEveryPrime hG ((mem_levelSubring_iff_atEveryPrime D n).1 a.2), toLevelFractionField_eq_atEveryPrime hG ((mem_levelSubring_iff_atEveryPrime D n).1 b.2)]
  have e1 : x = (WithAbs.equiv (fractionFieldAbsoluteValueAtEveryPrime hG)).symm x.ofAbs := rfl
  rw [e1, hx, map_div₀]
  rfl

end

end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
