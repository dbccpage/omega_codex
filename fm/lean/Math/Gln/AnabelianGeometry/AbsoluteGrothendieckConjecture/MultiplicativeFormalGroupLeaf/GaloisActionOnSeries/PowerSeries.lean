import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnSeries.IntegralSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Properties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialComposition.Composition

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem binomialCompositionLaw_holds (P : discreteValuedGaloisData p Cp G) : binomialCompositionLaw P :=
  fun a b => subst_padicBinomialSeries (rankOneBase P).ι a b

theorem binomialOneLaw_holds (P : discreteValuedGaloisData p Cp G) : binomialOneLaw P :=
  binomialSeries_one_eq_one_add_X (rankOneBase P).ι

def formalActionOnSeries (P : discreteValuedGaloisData p Cp G) (σ : G) :
    MvPowerSeries (Fin 1) Cp →+* MvPowerSeries (Fin 1) Cp :=
  twistedBinomialSubst P σ

theorem formalActionOnSeries_apply (P : discreteValuedGaloisData p Cp G) (σ : G) (f : MvPowerSeries (Fin 1) Cp) :
    formalActionOnSeries P σ f =
      subst (fun _ : Fin 1 => padicBinomialSeries₂ (rankOneBase P).ι ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) - 1)
        (map (MulSemiringAction.toRingHom G Cp σ) f) :=
  twistedBinomialSubst_apply P σ f

theorem formalActionOnSeries_C (P : discreteValuedGaloisData p Cp G) (σ : G) (a : Cp) :
    formalActionOnSeries P σ (C a) = C (σ • a) :=
  twistedBinomialSubst_C P σ a

theorem formalActionOnSeries_one (P : discreteValuedGaloisData p Cp G) : formalActionOnSeries P 1 = RingHom.id _ := by
  ext f : 1
  exact twistedBinomialSubst_one P (binomialOneLaw_holds P) f

theorem formalActionOnSeries_mul (P : discreteValuedGaloisData p Cp G) (σ τ : G) :
    formalActionOnSeries P (σ * τ) = (formalActionOnSeries P σ).comp (formalActionOnSeries P τ) := by
  ext f : 1
  exact twistedBinomialSubst_mul P (binomialCompositionLaw_holds P) σ τ f

theorem formalActionOnSeries_int (P : discreteValuedGaloisData p Cp G) (σ : G) (f : MvPowerSeries (Fin 1) Cp)
    (hf : ∀ I, ‖coeff I f‖ ≤ 1) : ∀ I, ‖coeff I (formalActionOnSeries P σ f)‖ ≤ 1 :=
  twistedBinomialSubst_int P σ f hf

def formalActionOnIntegral (P : discreteValuedGaloisData p Cp G) : G →* ((rankOneBase P).integralPowerSeries ≃+* (rankOneBase P).integralPowerSeries) :=
  formalActionOfLaws P (binomialCompositionLaw_holds P) (binomialOneLaw_holds P)

theorem formalActionOnIntegral_coe (P : discreteValuedGaloisData p Cp G) (σ : G) (f : (rankOneBase P).integralPowerSeries) :
    ((formalActionOnIntegral P σ f).val : MvPowerSeries (Fin 1) Cp) =
      formalActionOnSeries P σ (f.val : MvPowerSeries (Fin 1) Cp) := rfl

theorem formalActionOnIntegral_semilinear (P : discreteValuedGaloisData p Cp G) (σ : G) (c : Cp) (f g : (rankOneBase P).integralPowerSeries)
    (hc : ‖c‖ ≤ 1)
    (hg : (g : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      C c * (f : MvPowerSeries (Fin (rankOneBase P).g) Cp)) :
    (formalActionOnIntegral P σ g : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      C (σ • c) * (formalActionOnIntegral P σ f : MvPowerSeries (Fin (rankOneBase P).g) Cp) :=
  formalActionOfLaws_semilinear P _ _ σ c f g hc hg

theorem constantCoeff_formalActionOnIntegral_eq_zero (P : discreteValuedGaloisData p Cp G) (σ : G) (f : (rankOneBase P).integralPowerSeries)
    (hf : constantCoeff (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) = 0) :
    constantCoeff (formalActionOnIntegral P σ f : MvPowerSeries (Fin (rankOneBase P).g) Cp) = 0 :=
  constantCoeff_formalActionOfLaws_eq_zero P _ _ σ f hf

theorem exists_formalActionOnIntegral_eq_C_mul (P : discreteValuedGaloisData p Cp G) (σ : G) (κ : Cp) (f g : (rankOneBase P).integralPowerSeries)
    (hκ : ‖κ‖ ≤ 1)
    (hf : (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      C κ * (g : MvPowerSeries (Fin (rankOneBase P).g) Cp)) :
    ∃ g' : (rankOneBase P).integralPowerSeries,
      (formalActionOnIntegral P σ f : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
        C κ * (g' : MvPowerSeries (Fin (rankOneBase P).g) Cp) :=
  formalActionOfLaws_preserves_C_mul P _ _ σ κ f g hκ hf

theorem formalActionOnIntegral_X (P : discreteValuedGaloisData p Cp G) (σ : G) :
    ((formalActionOnIntegral P σ ⟨X 0, X_mem_integralPowerSeries₄ P⟩).val : MvPowerSeries (Fin 1) Cp) =
      (padicBinomialSeries₂ (rankOneBase P).ι ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) - 1 : MvPowerSeries (Fin 1) Cp) :=
  formalActionOfLaws_X P _ _ σ

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries
