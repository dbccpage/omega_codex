import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.CrystallineInclusion
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinSoluble.P.Slope
open scoped TensorProduct
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem exists_period {U : Type} [AddCommGroup U] [Module (Qp p) U] (e : U ≃ₗ[Qp p] Qp p) {H : Subgroup (Γ p)}
    {ρ : Γ p → Module.End (Qp p) U} {χ : Γ p → Qp p}
    (hρ : ∀ g (u : U), ρ g u = χ g • u) (h : HasBePeriod H ρ) :
    ∃ b : Qp p ⊗[ℤ_[p]] Bcris p, b ≠ 0 ∧ algClosureTensorMap φB b = b ∧ ∀ g ∈ H, χ g • algClosureTensorMap (σB g) b = b := by
  have : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat _ (nonZeroDivisors ℤ_[p])
  have : Module.Flat ℤ_[p] (Qp p) := .trans _ ℚ_[p] _
  let J : Qp p ⊗[ℤ_[p]] Bcris p →ₗ[Qp p] P.BdRScalarExtension p ⊗[Qp p] U :=
    (e.lTensor (P.BdRScalarExtension p) ≪≫ₗ TensorProduct.rid _ _).symm.toLinearMap ∘ₗ (Algebra.TensorProduct.map (.id (Qp p) (Qp p)) (Cris.incl p)).toLinearMap
  have inj : Function.Injective J := (e.lTensor (P.BdRScalarExtension p) ≪≫ₗ TensorProduct.rid _ _).symm.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (Cris.incl p).toLinearMap Cris.incl_injective)
  have hJ : ∀ a b, J (a ⊗ₜ b) = TensorProduct.tmul (M := P.BdRScalarExtension p) (Qp p) (a ⊗ₜ[ℤ_[p]] Cris.incl p b) (e.symm 1) := fun _ _ => rfl
  clear_value J
  have le : P.per U (P.BcrisFrobeniusInvariants p) ≤ (LinearMap.eqLocus (algClosureTensorMap (p := p) (φB (p := p))).toLinearMap LinearMap.id).map J := Submodule.span_le.2 <| by
    rintro _ ⟨_, hx, u, rfl⟩
    obtain ⟨b, hb, rfl⟩ := Cris.mem_bcrisFrobeniusInvariants_iff.1 hx
    refine ⟨e u • 1 ⊗ₜ b, Submodule.smul_mem _ _ (congrArg ((1 : Qp p) ⊗ₜ[ℤ_[p]] ·) hb), ?_⟩
    rw [J.map_smul, hJ, ← TensorProduct.tmul_smul, ← e.symm.map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
  obtain ⟨_, hb, h0, h⟩ := h
  obtain ⟨b, hφ, rfl⟩ := le hb
  refine ⟨b, ne_zero_of_map h0, hφ, fun g hg => inj (.trans ?_ (h g hg))⟩
  clear hb hφ h0 h
  rw [J.map_smul]
  induction b with
  | zero => simp only [map_zero, smul_zero]
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | tmul a b => rw [algClosureTensorMap, Algebra.TensorProduct.map_tmul, hJ, hJ, P.deRhamTensorRep, TensorProduct.map_tmul, hρ, TensorProduct.tmul_smul, Cris.incl_σ]; rfl

end ArtinSoluble.P.Slope
