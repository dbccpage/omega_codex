import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FractionField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.SpectralNorm

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxRing Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h) (n : ℕ)

def bkSAtEveryPrime : Subring (IteratedPowerSeries D.K) := Classical.choose (D.A_ring n (le_refl D.F))

theorem mem_levelSubring_iff_atEveryPrime {f : IteratedPowerSeries D.K} : f ∈ bkSAtEveryPrime D n ↔ D.A n D.F f :=
  Classical.choose_spec (D.A_ring n (le_refl D.F)) f

def spectralNormMultiplicativeAtEveryPrime : Prop := (∀ f g, D.A n D.F f → D.A n D.F g → D.sp n (f * g) = D.sp n f * D.sp n g) ∧
  ∀ f, D.A n D.F f → f ≠ 0 → 0 < D.sp n f
variable {D n}

theorem levelRing_top_of_levelRing_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : D.A n ⊤ f := D.levelRing_mono_subfield n le_top hf

theorem levelRing_add_atEveryPrime {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) : D.A n D.F (f + g) :=
  (mem_levelSubring_iff_atEveryPrime D n).1 ((bkSAtEveryPrime D n).add_mem ((mem_levelSubring_iff_atEveryPrime D n).2 hf) ((mem_levelSubring_iff_atEveryPrime D n).2 hg))

theorem levelRing_mul_atEveryPrime {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) : D.A n D.F (f * g) :=
  (mem_levelSubring_iff_atEveryPrime D n).1 ((bkSAtEveryPrime D n).mul_mem ((mem_levelSubring_iff_atEveryPrime D n).2 hf) ((mem_levelSubring_iff_atEveryPrime D n).2 hg))

theorem levelRing_neg_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : D.A n D.F (-f) :=
  (mem_levelSubring_iff_atEveryPrime D n).1 ((bkSAtEveryPrime D n).neg_mem ((mem_levelSubring_iff_atEveryPrime D n).2 hf))

theorem levelRing_sub_atEveryPrime {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) : D.A n D.F (f - g) :=
  (mem_levelSubring_iff_atEveryPrime D n).1 ((bkSAtEveryPrime D n).sub_mem ((mem_levelSubring_iff_atEveryPrime D n).2 hf) ((mem_levelSubring_iff_atEveryPrime D n).2 hg))

theorem levelRing_one_atEveryPrime : D.A n D.F (1 : IteratedPowerSeries D.K) := (mem_levelSubring_iff_atEveryPrime D n).1 (bkSAtEveryPrime D n).one_mem

theorem levelRing_zero_atEveryPrime : D.A n D.F (0 : IteratedPowerSeries D.K) := (mem_levelSubring_iff_atEveryPrime D n).1 (bkSAtEveryPrime D n).zero_mem

theorem levelRing_sum_atEveryPrime {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries D.K) (hf : ∀ i ∈ s, D.A n D.F (f i)) :
    D.A n D.F (∑ i ∈ s, f i) :=
  (mem_levelSubring_iff_atEveryPrime D n).1 ((bkSAtEveryPrime D n).sum_mem fun i hi => (mem_levelSubring_iff_atEveryPrime D n).2 (hf i hi))

theorem levelRing_prod_atEveryPrime {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries D.K) (hf : ∀ i ∈ s, D.A n D.F (f i)) :
    D.A n D.F (∏ i ∈ s, f i) :=
  (mem_levelSubring_iff_atEveryPrime D n).1 ((bkSAtEveryPrime D n).prod_mem fun i hi => (mem_levelSubring_iff_atEveryPrime D n).2 (hf i hi))

theorem levelRing_pow_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) (k : ℕ) : D.A n D.F (f ^ k) :=
  (mem_levelSubring_iff_atEveryPrime D n).1 ((bkSAtEveryPrime D n).pow_mem ((mem_levelSubring_iff_atEveryPrime D n).2 hf) k)

theorem levelSpectralNorm_zero_atEveryPrime : D.sp n (0 : IteratedPowerSeries D.K) = 0 := by
  have h0 : D.A n ⊤ (0 : IteratedPowerSeries D.K) := levelRing_top_of_levelRing_atEveryPrime levelRing_zero_atEveryPrime
  have h1 := D.levelSpectralNorm_le_levelNorm h0
  have h2 := (D.componentNorm_eq_zero_iff h0).2 rfl
  have h3 := (D.componentNorm_nonneg_and_spectralNorm_nonneg n 0).2
  linarith

def spectralAbsoluteValueAtEveryPrime (hG : spectralNormMultiplicativeAtEveryPrime D n) : AbsoluteValue (bkSAtEveryPrime D n) ℝ where
  toFun f := D.sp n f
  map_mul' f g := hG.1 _ _ ((mem_levelSubring_iff_atEveryPrime D n).1 f.2) ((mem_levelSubring_iff_atEveryPrime D n).1 g.2)
  nonneg' f := (D.componentNorm_nonneg_and_spectralNorm_nonneg n f).2
  eq_zero' f := by
    constructor
    · intro h0
      by_contra hne
      have h1 := hG.2 f ((mem_levelSubring_iff_atEveryPrime D n).1 f.2) (fun h2 => hne (Subtype.ext h2))
      have h3 : D.sp n (f : IteratedPowerSeries D.K) = 0 := h0
      linarith
    · intro h0
      rw [h0]
      exact levelSpectralNorm_zero_atEveryPrime
  add_le' f g := by
    have := D.levelSpectralNorm_add_le_max (levelRing_top_of_levelRing_atEveryPrime ((mem_levelSubring_iff_atEveryPrime D n).1 f.2)) (levelRing_top_of_levelRing_atEveryPrime ((mem_levelSubring_iff_atEveryPrime D n).1 g.2))
    exact this.trans (max_le_add_of_nonneg (D.componentNorm_nonneg_and_spectralNorm_nonneg n _).2 (D.componentNorm_nonneg_and_spectralNorm_nonneg n _).2)

theorem spectralAbsoluteValue_add_le_max_atEveryPrime (hG : spectralNormMultiplicativeAtEveryPrime D n) (a b : bkSAtEveryPrime D n) : spectralAbsoluteValueAtEveryPrime hG (a + b) ≤ max (spectralAbsoluteValueAtEveryPrime hG a) (spectralAbsoluteValueAtEveryPrime hG b) :=
  D.levelSpectralNorm_add_le_max (levelRing_top_of_levelRing_atEveryPrime ((mem_levelSubring_iff_atEveryPrime D n).1 a.2)) (levelRing_top_of_levelRing_atEveryPrime ((mem_levelSubring_iff_atEveryPrime D n).1 b.2))

def fractionFieldAbsoluteValueAtEveryPrime (hG : spectralNormMultiplicativeAtEveryPrime D n) : AbsoluteValue (FractionRing (bkSAtEveryPrime D n)) ℝ := fracAbsoluteValue (spectralAbsoluteValueAtEveryPrime hG) (spectralAbsoluteValue_add_le_max_atEveryPrime hG)

abbrev bkΦAtEveryPrime (hG : spectralNormMultiplicativeAtEveryPrime D n) : Type := WithAbs (fractionFieldAbsoluteValueAtEveryPrime hG)

instance fractionFieldIsUltrametricDistAtEveryPrime (hG : spectralNormMultiplicativeAtEveryPrime D n) : IsUltrametricDist (bkΦAtEveryPrime hG) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro a b
  exact fracAbsFun_max (spectralAbsoluteValueAtEveryPrime hG) (spectralAbsoluteValue_add_le_max_atEveryPrime hG) a.ofAbs b.ofAbs

def bkιAtEveryPrime (hG : spectralNormMultiplicativeAtEveryPrime D n) : bkSAtEveryPrime D n →+* bkΦAtEveryPrime hG :=
  (WithAbs.equiv (fractionFieldAbsoluteValueAtEveryPrime hG)).symm.toRingHom.comp (algebraMap (bkSAtEveryPrime D n) (FractionRing (bkSAtEveryPrime D n)))

theorem bkι_inj_atEveryPrime (hG : spectralNormMultiplicativeAtEveryPrime D n) : Function.Injective (bkιAtEveryPrime hG) :=
  (WithAbs.equiv (fractionFieldAbsoluteValueAtEveryPrime hG)).symm.injective.comp (IsFractionRing.injective (bkSAtEveryPrime D n) (FractionRing (bkSAtEveryPrime D n)))

theorem bkι_norm_atEveryPrime (hG : spectralNormMultiplicativeAtEveryPrime D n) (f : bkSAtEveryPrime D n) : ‖bkιAtEveryPrime hG f‖ = D.sp n f :=
  fracAbsoluteValue_alg (spectralAbsoluteValueAtEveryPrime hG) (spectralAbsoluteValue_add_le_max_atEveryPrime hG) f

end

end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
