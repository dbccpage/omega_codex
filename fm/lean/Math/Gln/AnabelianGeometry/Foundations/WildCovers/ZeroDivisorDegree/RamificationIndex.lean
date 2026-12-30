import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.ResidueDegreeOne
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing

namespace PadicSections
namespace Y
open PadicSections.B IsDedekindDomain

section
variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [CharZero F']
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] PadicSections.H.isDedekindDomain_integralClosure_place₃ PadicSections.H.LNormE_frac

omit [CharZero F'] in
theorem place_maximalIdeal_ne_bot : IsLocalRing.maximalIdeal P.1 ≠ ⊥ := IsDiscreteValuationRing.not_a_field _

def PlaceHeightOnePrime : HeightOneSpectrum P.1 := ⟨IsLocalRing.maximalIdeal P.1, inferInstance, place_maximalIdeal_ne_bot P⟩

theorem intValuation_uniformizer_eq_exp_neg_one₂ {y : F'} (hy : IsUnif P y) :
    (PlaceHeightOnePrime P).intValuation ⟨y, PadicSections.H.LNormB_mem P hy⟩ = WithZero.exp (-1 : ℤ) := by
  have hne : (⟨y, PadicSections.H.LNormB_mem P hy⟩ : P.1) ≠ 0 := fun h =>
    PadicSections.B.Voc_unif_ne_zero P hy (by
      rw [show y = ((⟨y, PadicSections.H.LNormB_mem P hy⟩ : P.1) : F') from rfl, h]; simp)
  exact HeightOneSpectrum.intValuation_singleton _ hne (PadicSections.H.LNormB_irr P hy).maximalIdeal_eq

theorem valuation_uniformizer_eq_pow_ramificationIdx₂ {y : F'} (hy : IsUnif P y) (w : HeightOneSpectrum (integralClosure P.1 F))
    {tQ : F} (ht : IsUnif (PadicSections.H.LNormE_Q P w) tQ) :
    (PadicSections.H.LNormE_Q P w).1.valuation (algebraMap F' F y) =
      (PadicSections.H.LNormE_Q P w).1.valuation tQ ^
        (IsLocalRing.maximalIdeal P.1).ramificationIdx' w.asIdeal := by
  have := PadicSections.H.LNormF_fin P (F := F)
  have := PadicSections.H.isTorsionFree_place_integralClosure P (F := F)
  have : w.asIdeal.LiesOver (PlaceHeightOnePrime P).asIdeal := PadicSections.H.LNormC_liesOver (O := P.1) w
  have h1 := HeightOneSpectrum.intValuation_liesOver (PlaceHeightOnePrime P) w ⟨y, PadicSections.H.LNormB_mem P hy⟩
  rw [intValuation_uniformizer_eq_exp_neg_one₂ P hy, show (PlaceHeightOnePrime P).asIdeal = IsLocalRing.maximalIdeal P.1 from rfl] at h1
  set e := (IsLocalRing.maximalIdeal P.1).ramificationIdx' w.asIdeal
  have hyF : algebraMap F' F y = algebraMap (integralClosure P.1 F) F
      (algebraMap P.1 (integralClosure P.1 F) ⟨y, PadicSections.H.LNormB_mem P hy⟩) :=
    PadicSections.H.LNormE_alg P y _
  have hvr : w.valuation F (algebraMap F' F y) = WithZero.exp (-(e : ℤ)) := by
    rw [hyF, HeightOneSpectrum.valuation_of_algebraMap, ← h1, ← WithZero.exp_nsmul]
    congr 1; simp
  have eqv : (w.valuation F).IsEquiv (PadicSections.H.LNormE_Q P w).1.valuation := by
    rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]; rfl
  have ht0 : tQ ≠ 0 := fun h => PadicSections.B.Voc_unif_ne_zero _ ht (by rw [h, map_zero])
  have hvt : w.valuation F tQ = WithZero.exp (-1) := by
    obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer F
    have g1 : w.valuation F tQ < 1 := (Valuation.isEquiv_iff_val_lt_one.1 eqv).2 ht.1
    have hπ1 : w.valuation F π < 1 := by
      rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    have g2 : (PadicSections.H.LNormE_Q P w).1.valuation π ≤ (PadicSections.H.LNormE_Q P w).1.valuation tQ :=
      ht.2 _ ((Valuation.isEquiv_iff_val_lt_one.1 eqv).1 hπ1)
    have g3 : w.valuation F π ≤ w.valuation F tQ := (eqv π tQ).2 g2
    have hne : w.valuation F tQ ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
    rw [← WithZero.exp_log hne] at g1 g3 ⊢
    rw [hπ, WithZero.exp_le_exp] at g3
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at g1
    congr 1
    omega
  have key : w.valuation F (algebraMap F' F y) = w.valuation F (tQ ^ e) := by
    rw [hvr, map_pow, hvt, ← WithZero.exp_nsmul]
    congr 1
    simp
  rw [← map_pow]
  exact le_antisymm ((eqv _ _).1 key.le) ((eqv _ _).1 key.ge)

end
end Y
end PadicSections
