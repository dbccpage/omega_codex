import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.IntegralCoefficients
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.InvariantDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De

noncomputable section

open MvPowerSeries

theorem formalGroupTaylorMap_lemma3 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (g : MvPowerSeries (Fin 1) A) :
    map φ (pderiv (R := A) 0 g) = pderiv (R := B) 0 (map φ g) := by
  ext n
  simp [coeff_map, coeff_pderiv]

section Int

variable {Cp : Type*} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    (T : Subring (MvPowerSeries (Fin 1) Cp))
    (hT : ∀ f, f ∈ T ↔ ∀ I, ‖coeff I f‖ ≤ 1)

theorem formalGroupTaylorMap_lemma1 (f : T)
    (hf : (1 + X 0) * CompatibilityTheory.MvPowerSeries.pderiv (R := Cp) 0 (f : MvPowerSeries (Fin 1) Cp) ∈ T) (I : Fin 1 →₀ ℕ) :
    ((coeff I (integralMulTaylor T hT ⟨_, hf⟩) : T) : MvPowerSeries (Fin 1) Cp) =
      (1 + X 0) * CompatibilityTheory.MvPowerSeries.pderiv (R := Cp) 0 ((coeff I (integralMulTaylor T hT f) : T) : MvPowerSeries (Fin 1) Cp) := by
  have key : toUnitBallSeries T hT ⟨_, hf⟩ =
      (1 + X 0) * CompatibilityTheory.MvPowerSeries.pderiv (unitBallSubring₂ (Cp := Cp)) 0 (toUnitBallSeries T hT f) := by
    apply map_unitBallSubring_inj
    rw [map_toO, map_mul, map_add, map_one, map_X, formalGroupTaylorMap_lemma3, map_toO]
  rw [integralMulTaylor_val, integralMulTaylor_val, key, mulTaylor_comm_invariantDerivation, map_mul, map_add, map_one, map_X,
    formalGroupTaylorMap_lemma3]

end Int

section Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem formalGroupTaylorMap_lemma2 (P : discreteValuedGaloisData p Cp G)
    (gc : Fin (rankOneBase P).g → MvPowerSeries (Fin (rankOneBase P).g) Cp)
    (hgc : ∀ f : MvPowerSeries (Fin (rankOneBase P).g) Cp,
      vectorFieldDerivation gc f = (1 + X 0) * pderiv (R := Cp) 0 f)
    (f : (rankOneBase P).integralPowerSeries)
    (hf : vectorFieldDerivation gc (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) ∈ (rankOneBase P).integralPowerSeries)
    (I : Fin (rankOneBase P).g →₀ ℕ) :
    ((coeff I (baseTaylorMap P ⟨_, hf⟩) : (rankOneBase P).integralPowerSeries) :
        MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      vectorFieldDerivation gc ((coeff I (baseTaylorMap P f) : (rankOneBase P).integralPowerSeries) :
        MvPowerSeries (Fin (rankOneBase P).g) Cp) := by
  have hf' : (1 + X 0) * pderiv (R := Cp) 0 f.1 ∈ (rankOneBase P).integralPowerSeries := hgc f.1 ▸ hf
  have e : (⟨_, hf⟩ : (rankOneBase P).integralPowerSeries) = ⟨_, hf'⟩ := Subtype.ext (hgc f.1)
  rw [e, hgc]
  exact formalGroupTaylorMap_lemma1 _ _ f hf' I

end Base

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De
