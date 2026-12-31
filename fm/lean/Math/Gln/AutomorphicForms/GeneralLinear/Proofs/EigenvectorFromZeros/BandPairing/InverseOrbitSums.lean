import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.Adjoint
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.SlabLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint

theorem orb_eq {H : Type} [Group H] (K : Subgroup H) (t t' z w : H) (hz : ∀ x, z * x = x * z) (hw : w ∈ K)
    (e : (z * t')⁻¹ * w = w * t) :
    MulAction.orbit K ((t⁻¹ : H) : H ⧸ K) = (fun y : H ⧸ K => z • y) '' MulAction.orbit K (t' : H ⧸ K) := by
  have e1 : t⁻¹ = w⁻¹ * (z * t') * w := by
    have : t = w⁻¹ * ((z * t')⁻¹ * w) := by rw [e]; group
    rw [this]; group
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨_, ⟨x * ⟨w⁻¹, inv_mem hw⟩, rfl⟩, ?_⟩
    show ((z * ((x : H) * w⁻¹ * t') : H) : H ⧸ K) = (((x : H) * t⁻¹ : H) : H ⧸ K)
    rw [e1, QuotientGroup.eq]
    have : (z * ((x : H) * w⁻¹ * t'))⁻¹ * ((x : H) * (w⁻¹ * (z * t') * w)) = w := by
      rw [← mul_assoc z, ← mul_assoc z, hz, mul_assoc (x : H) z, hz w⁻¹]; group
    rw [this]; exact hw
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨x * ⟨w, hw⟩, ?_⟩
    show (((x : H) * w * t⁻¹ : H) : H ⧸ K) = ((z * ((x : H) * t') : H) : H ⧸ K)
    rw [e1, QuotientGroup.eq]
    have : ((x : H) * w * (w⁻¹ * (z * t') * w))⁻¹ * (z * ((x : H) * t')) = w⁻¹ := by
      have h : z * ((x : H) * t') = (x : H) * (z * t') := by rw [← mul_assoc, hz, mul_assoc]
      rw [h]; group
    rw [this]; exact inv_mem hw

theorem orb_fin {H : Type} [Group H] (K : Subgroup H) (t t' z w : H) (hz : ∀ x, z * x = x * z) (hw : w ∈ K)
    (e : (z * t')⁻¹ * w = w * t) (f' : (MulAction.orbit K (t' : H ⧸ K)).Finite) :
    (MulAction.orbit K ((t⁻¹ : H) : H ⧸ K)).Finite ∧
      (MulAction.orbit K ((t⁻¹ : H) : H ⧸ K)).ncard = (MulAction.orbit K (t' : H ⧸ K)).ncard := by
  rw [orb_eq K t t' z w hz hw e]
  exact ⟨f'.image _, Set.ncard_image_of_injective _ (MulAction.injective z)⟩

theorem orb_sum {H : Type} [Group H] (K : Subgroup H) (t t' z w : H) (hz : ∀ x, z * x = x * z) (hw : w ∈ K)
    (e : (z * t')⁻¹ * w = w * t) (f : H → ℂ) (hf : ∀ g, ∀ x ∈ K, f (g * x) = f g) :
    ∑ᶠ y ∈ MulAction.orbit K ((t⁻¹ : H) : H ⧸ K), f y.out = ∑ᶠ y ∈ MulAction.orbit K (t' : H ⧸ K), f (z * y.out) := by
  rw [orb_eq K t t' z w hz hw e, finsum_mem_image ((MulAction.injective z).injOn)]
  refine finsum_mem_congr rfl fun y _ => ?_
  obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul K (z * y.out)
  have : z • y = ((z * y.out : H) : H ⧸ K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' y]
    rfl
  rw [this, hx, hf _ _ x.2]

end GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint
