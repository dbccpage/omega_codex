import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.AxLemmaCompletion

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxRing Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PB p h) (n : ℕ)

def bkS : Subring (IteratedPowerSeries D.K) := Classical.choose (D.A_ring n (le_refl D.F))

theorem mem_levelSubring_iff {f : IteratedPowerSeries D.K} : f ∈ bkS D n ↔ D.A n D.F f :=
  Classical.choose_spec (D.A_ring n (le_refl D.F)) f

def spectralNormMultiplicative : Prop := (∀ f g, D.A n D.F f → D.A n D.F g → D.sp n (f * g) = D.sp n f * D.sp n g) ∧
  ∀ f, D.A n D.F f → f ≠ 0 → 0 < D.sp n f

variable {D n}

theorem levelRing_top_of_levelRing {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : D.A n ⊤ f := D.levelRing_mono_subfield n le_top hf
theorem levelRing_add {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) : D.A n D.F (f + g) :=
  (mem_levelSubring_iff D n).1 ((bkS D n).add_mem ((mem_levelSubring_iff D n).2 hf) ((mem_levelSubring_iff D n).2 hg))
theorem levelRing_mul {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) : D.A n D.F (f * g) :=
  (mem_levelSubring_iff D n).1 ((bkS D n).mul_mem ((mem_levelSubring_iff D n).2 hf) ((mem_levelSubring_iff D n).2 hg))
theorem levelRing_neg {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : D.A n D.F (-f) :=
  (mem_levelSubring_iff D n).1 ((bkS D n).neg_mem ((mem_levelSubring_iff D n).2 hf))
theorem levelRing_sub {f g : IteratedPowerSeries D.K} (hf : D.A n D.F f) (hg : D.A n D.F g) : D.A n D.F (f - g) :=
  (mem_levelSubring_iff D n).1 ((bkS D n).sub_mem ((mem_levelSubring_iff D n).2 hf) ((mem_levelSubring_iff D n).2 hg))
theorem levelRing_one : D.A n D.F (1 : IteratedPowerSeries D.K) := (mem_levelSubring_iff D n).1 (bkS D n).one_mem
theorem levelRing_zero : D.A n D.F (0 : IteratedPowerSeries D.K) := (mem_levelSubring_iff D n).1 (bkS D n).zero_mem
theorem levelRing_sum {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries D.K) (hf : ∀ i ∈ s, D.A n D.F (f i)) :
    D.A n D.F (∑ i ∈ s, f i) :=
  (mem_levelSubring_iff D n).1 ((bkS D n).sum_mem fun i hi => (mem_levelSubring_iff D n).2 (hf i hi))
theorem levelRing_prod {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries D.K) (hf : ∀ i ∈ s, D.A n D.F (f i)) :
    D.A n D.F (∏ i ∈ s, f i) :=
  (mem_levelSubring_iff D n).1 ((bkS D n).prod_mem fun i hi => (mem_levelSubring_iff D n).2 (hf i hi))
theorem levelRing_pow {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) (k : ℕ) : D.A n D.F (f ^ k) :=
  (mem_levelSubring_iff D n).1 ((bkS D n).pow_mem ((mem_levelSubring_iff D n).2 hf) k)

theorem levelSpectralNorm_zero : D.sp n (0 : IteratedPowerSeries D.K) = 0 := by
  have h0 : D.A n ⊤ (0 : IteratedPowerSeries D.K) := levelRing_top_of_levelRing levelRing_zero
  have h1 := D.levelSpectralNorm_le_levelNorm h0
  have h2 := (D.componentNorm_eq_zero_iff h0).2 rfl
  have h3 := (D.componentNorm_nonneg_and_spectralNorm_nonneg n 0).2
  linarith

def spectralAbsoluteValue (hG : spectralNormMultiplicative D n) : AbsoluteValue (bkS D n) ℝ where
  toFun f := D.sp n f
  map_mul' f g := hG.1 _ _ ((mem_levelSubring_iff D n).1 f.2) ((mem_levelSubring_iff D n).1 g.2)
  nonneg' f := (D.componentNorm_nonneg_and_spectralNorm_nonneg n f).2
  eq_zero' f := by
    constructor
    · intro h0
      by_contra hne
      have h1 := hG.2 f ((mem_levelSubring_iff D n).1 f.2) (fun h2 => hne (Subtype.ext h2))
      have h3 : D.sp n (f : IteratedPowerSeries D.K) = 0 := h0
      linarith
    · intro h0
      rw [h0]
      exact levelSpectralNorm_zero
  add_le' f g := by
    have := D.levelSpectralNorm_add_le_max (levelRing_top_of_levelRing ((mem_levelSubring_iff D n).1 f.2)) (levelRing_top_of_levelRing ((mem_levelSubring_iff D n).1 g.2))
    exact this.trans (max_le_add_of_nonneg (D.componentNorm_nonneg_and_spectralNorm_nonneg n _).2 (D.componentNorm_nonneg_and_spectralNorm_nonneg n _).2)

theorem spectralAbsoluteValue_add_le_max (hG : spectralNormMultiplicative D n) (a b : bkS D n) : spectralAbsoluteValue hG (a + b) ≤ max (spectralAbsoluteValue hG a) (spectralAbsoluteValue hG b) :=
  D.levelSpectralNorm_add_le_max (levelRing_top_of_levelRing ((mem_levelSubring_iff D n).1 a.2)) (levelRing_top_of_levelRing ((mem_levelSubring_iff D n).1 b.2))

def fractionFieldAbsoluteValue (hG : spectralNormMultiplicative D n) : AbsoluteValue (FractionRing (bkS D n)) ℝ := fracAbsoluteValue (spectralAbsoluteValue hG) (spectralAbsoluteValue_add_le_max hG)

abbrev bkΦ (hG : spectralNormMultiplicative D n) : Type := WithAbs (fractionFieldAbsoluteValue hG)

instance fractionFieldIsUltrametricDist (hG : spectralNormMultiplicative D n) : IsUltrametricDist (bkΦ hG) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro a b
  exact fracAbsFun_max (spectralAbsoluteValue hG) (spectralAbsoluteValue_add_le_max hG) a.ofAbs b.ofAbs

def bkι (hG : spectralNormMultiplicative D n) : bkS D n →+* bkΦ hG :=
  (WithAbs.equiv (fractionFieldAbsoluteValue hG)).symm.toRingHom.comp (algebraMap (bkS D n) (FractionRing (bkS D n)))

theorem bkι_inj (hG : spectralNormMultiplicative D n) : Function.Injective (bkι hG) :=
  (WithAbs.equiv (fractionFieldAbsoluteValue hG)).symm.injective.comp (IsFractionRing.injective (bkS D n) (FractionRing (bkS D n)))

theorem bkι_norm (hG : spectralNormMultiplicative D n) (f : bkS D n) : ‖bkι hG f‖ = D.sp n f :=
  fracAbsoluteValue_alg (spectralAbsoluteValue hG) (spectralAbsoluteValue_add_le_max hG) f

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
