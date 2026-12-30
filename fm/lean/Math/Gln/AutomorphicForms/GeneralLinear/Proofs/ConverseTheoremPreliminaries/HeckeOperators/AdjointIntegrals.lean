import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.CosetOrbitCount
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.IwasawaDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOperatorAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition

theorem pure {H : Type} [Group H] (K : Subgroup H) (t t' z w : H) (I J : H → ℂ)
    (hI : ∀ x ∈ K, ∀ y, I (y * x) = I y ∧ I (x * y) = I y)
    (hJ : ∀ x ∈ K, ∀ y, J (y * x) = J y ∧ J (x * y) = J y)
    (hIJ : ∀ y, J y = I y⁻¹) (hz : ∀ x, z * x = x * z) (hw : w ∈ K) (e : (z * t')⁻¹ * w = w * t)
    (f : (MulAction.orbit K (t : H ⧸ K)).Finite) (f' : (MulAction.orbit K (t' : H ⧸ K)).Finite)
    (nn : (MulAction.orbit K (t : H ⧸ K)).ncard = (MulAction.orbit K (t' : H ⧸ K)).ncard) :
    ∑ᶠ y ∈ MulAction.orbit K (t : H ⧸ K), I y.out = ∑ᶠ y ∈ MulAction.orbit K (t' : H ⧸ K), J (z * y.out) := by
  have a := orbit_sum K t I (fun x hx x' hx' => by rw [(hI x' hx' _).1, (hI x hx _).2]) f
  have b := orbit_sum K t' (fun y => J (z * y)) (fun x hx x' hx' => by
    show J (z * (x * t' * x')) = J (z * t')
    rw [← mul_assoc, ← mul_assoc, hz x, (hJ x' hx' _).1, mul_assoc, (hJ x hx _).2]) f'
  refine a.trans (Eq.trans ?_ b.symm)
  show _ = _ * J (z * t')
  rw [nn, hIJ, ← (hI w hw (z * t')⁻¹).1, e, (hI w hw _).2]

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem shift (hs : ConvolutionPairingAdjoint) (hm : 0 < m) [IsFiniteMeasure (mu0 k m)] (φ ψ : AdelicBoundedContinuous k m) (h1 : IsInvariantRationalUnipotentFromRow m φ) (h2 : IsPositiveScalarInvariant φ)
    (h3 : IsInvariantRationalUnipotentFromRow m ψ) (h4 : IsPositiveScalarInvariant ψ) (y : G k m) :
    ∫ g, φ (g * y) * ψ g ∂mu0 k m = ∫ g, φ g * ψ (g * y⁻¹) ∂mu0 k m := by
  have := (hs k m φ (RightTranslationOperator₂ y⁻¹ ψ) hm φ.continuous h1 h2 (φ.integrable _)
    (fun γ g hγ => by show ψ (_ * _ * _) = ψ (_ * _); rw [mul_assoc, h3 γ _ hγ])
    (fun x g => by show ψ (_ * _ * _) = ψ (_ * _); rw [mul_assoc, h4])).1 y
  refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_)) this
  show _ = φ (g * y) * ψ (g * y * y⁻¹)
  rw [mul_inv_cancel_right]

theorem rtI (φ : AdelicBoundedContinuous k m) (h1 : IsInvariantRationalUnipotentFromRow m φ) (h2 : IsPositiveScalarInvariant φ) (y : G k m) : IsInvariantRationalUnipotentFromRow m (RightTranslationOperator₂ y φ) ∧ IsPositiveScalarInvariant (RightTranslationOperator₂ y φ) :=
  ⟨fun γ g hγ => by show φ (_ * _ * _) = φ (_ * _); rw [mul_assoc, h1 γ _ hγ],
    fun x g => by show φ (_ * _ * _) = φ (_ * _); rw [mul_assoc, h2]⟩

def TranslatedPairingIntegral (v : Pl k) (φ ψ : AdelicBoundedContinuous k m) (y : GL (Fin m) (v.adicCompletion k)) : ℂ := ∫ g, φ (g * finitePlaceEmbedding v y) * ψ g ∂mu0 k m

theorem translatedPairingIntegral_swap_inv (hs : ConvolutionPairingAdjoint) (hm : 0 < m) [IsFiniteMeasure (mu0 k m)] (v : Pl k) (φ ψ : AdelicBoundedContinuous k m) (h1 : IsInvariantRationalUnipotentFromRow m φ) (h2 : IsPositiveScalarInvariant φ)
    (h3 : IsInvariantRationalUnipotentFromRow m ψ) (h4 : IsPositiveScalarInvariant ψ) (y) : TranslatedPairingIntegral v ψ φ y = TranslatedPairingIntegral v φ ψ y⁻¹ := by
  rw [TranslatedPairingIntegral, TranslatedPairingIntegral, shift hs hm ψ φ h3 h4 h1 h2, map_inv]
  exact integral_congr_ae (.of_forall fun g => mul_comm _ _)

theorem translatedPairingIntegral_biinvariant (hs : ConvolutionPairingAdjoint) (hm : 0 < m) [IsFiniteMeasure (mu0 k m)] (v : Pl k) (φ ψ : AdelicBoundedContinuous k m) (h1 : IsInvariantRationalUnipotentFromRow m φ) (h2 : IsPositiveScalarInvariant φ)
    (h3 : IsInvariantRationalUnipotentFromRow m ψ) (h4 : IsPositiveScalarInvariant ψ) (hφ : ∀ x ∈ KO v m, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g) (hψ : ∀ x ∈ KO v m, ∀ g, ψ (g * finitePlaceEmbedding v x) = ψ g) :
    ∀ x ∈ KO v m, ∀ y, TranslatedPairingIntegral v φ ψ (y * x) = TranslatedPairingIntegral v φ ψ y ∧ TranslatedPairingIntegral v φ ψ (x * y) = TranslatedPairingIntegral v φ ψ y := fun x hx y =>
  ⟨integral_congr_ae (.of_forall fun g => by
    show φ _ * _ = φ _ * _
    rw [(finitePlaceEmbedding v).map_mul, ← mul_assoc, hφ x hx]), by
    have := shift hs hm (RightTranslationOperator₂ (finitePlaceEmbedding v y) φ) ψ (rtI φ h1 h2 _).1 (rtI φ h1 h2 _).2 h3 h4 (finitePlaceEmbedding v x)
    refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_)) (this.trans (integral_congr_ae (.of_forall fun g => ?_)))
    · show φ _ * _ = φ (g * finitePlaceEmbedding v x * finitePlaceEmbedding v y) * _
      rw [(finitePlaceEmbedding v).map_mul, ← mul_assoc]
    · show φ (g * finitePlaceEmbedding v y) * ψ _ = φ _ * _
      rw [← map_inv, hψ _ (inv_mem hx)]⟩

theorem sum_int [IsFiniteMeasure (mu0 k m)] (v : Pl k) (φ ψ : AdelicBoundedContinuous k m) (t z : GL (Fin m) (v.adicCompletion k))
    (f : (MulAction.orbit (KO v m) (t : _ ⧸ KO v m)).Finite) :
    ∫ g, hecke v t φ (g * finitePlaceEmbedding v z) * ψ g ∂mu0 k m = ∑ᶠ y ∈ MulAction.orbit (KO v m) (t : _ ⧸ KO v m), TranslatedPairingIntegral v φ ψ (z * y.out) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ f]
  simp only [TranslatedPairingIntegral]
  rw [← integral_finsetSum _ fun y _ => (RightTranslationOperator₂ (finitePlaceEmbedding v (z * y.out)) φ * ψ).integrable _]
  refine integral_congr_ae (.of_forall fun g => ?_)
  show hecke v t φ _ * _ = _
  rw [hecke, finsum_mem_eq_finite_toFinset_sum _ f, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by rw [(finitePlaceEmbedding v).map_mul, mul_assoc]
end

end GeneralLinearForms.Proofs₂.HeckeOperatorAdjoint
