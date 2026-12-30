import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.Characters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.IntegralCoefficients

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De

noncomputable section

open MvPowerSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄

theorem mulTaylorMap_bin {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharZero K]
    (ι : ℤ_[p] →+* K) (a : ℤ_[p]) (I : Fin 1 →₀ ℕ) :
    coeff I (mulTaylorMap K (padicBinomialSeries₂ ι a)) = C (coeff I (padicBinomialSeries₂ ι a)) * padicBinomialSeries₂ ι a := by
  obtain ⟨n, rfl⟩ : ∃ n, I = Finsupp.single 0 n := ⟨I 0, finOne_eq_single_apply_zero I⟩
  rw [coeff_padicBinomialSeries, Finsupp.single_eq_same]
  refine mulTaylorMap_character (ι a) _ (one_add_X_mul_pderiv_padicBinomialSeries ι a) (fun n => ι (Ring.choose a n))
    (by simp) (fun m => ?_) n
  have h := congrArg ι (succ_mul_ringChoose_succ a m)
  simpa only [map_mul, map_sub, map_natCast] using h

section Int

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CharZero Cp] (T : Subring (MvPowerSeries (Fin 1) Cp))
    (hT : ∀ f, f ∈ T ↔ ∀ I, ‖coeff I f‖ ≤ 1)

theorem integralMulTaylor_bin (ι : ℤ_[p] →+* Cp) (a : ℤ_[p]) (h : padicBinomialSeries₂ ι a ∈ T) (I : Fin 1 →₀ ℕ) :
    ((coeff I (integralMulTaylor T hT ⟨padicBinomialSeries₂ ι a, h⟩) : T) : MvPowerSeries (Fin 1) Cp) =
      C (coeff I (padicBinomialSeries₂ ι a)) * padicBinomialSeries₂ ι a := by
  rw [integralMulTaylor_val, ← coeff_map, mulTaylorMap_map, map_toO]
  exact mulTaylorMap_bin ι a I

end Int

section Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem coeff_baseTaylorMap_binomial (P : discreteValuedGaloisData p Cp G) (ι : ℤ_[p] →+* Cp) (a : ℤ_[p])
    (h : padicBinomialSeries₂ ι a ∈ (rankOneBase P).integralPowerSeries) (I : Fin (rankOneBase P).g →₀ ℕ) :
    ((coeff I (baseTaylorMap P ⟨padicBinomialSeries₂ ι a, h⟩) : (rankOneBase P).integralPowerSeries) :
        MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      C (coeff I (padicBinomialSeries₂ ι a)) * padicBinomialSeries₂ ι a :=
  integralMulTaylor_bin _ _ ι a h I

end Base

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De
