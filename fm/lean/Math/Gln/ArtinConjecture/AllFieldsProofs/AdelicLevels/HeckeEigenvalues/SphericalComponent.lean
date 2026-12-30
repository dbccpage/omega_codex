import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.HeckeEigenvalues.SatakeEigenvalues
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.HeckeEigenvalues.GlobalTransfer
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
noncomputable section
namespace ArtinAllFieldsProofs.SphericalHeckeFrame
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra k 𝔅] [StarRing 𝔅]
  [StarModule k 𝔅]

theorem hecke_gen (Z : Fr k n 𝔅) {w : Pl k} (hw : w ∉ Z.SB) (hc : cP w ≠ w) {M : Rp (FiniteAdelicUnitaryGroup₃ k 𝔅)}
    {N : Submodule ℂ M.Y} {σ : Rp (GLv (Fin (2 * n + 1)) w)} (hN : IsIrreducibleSubrepresentation M N) (hL : IsSplitLocalComponent₂ M N w (Z.pull hw σ))
    (h0 : ∃ y ∈ N, y ≠ 0 ∧ ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), M.π (el Z hw x) y = y) :
    σ.Sph ∧ (AutomorphicTensorProduct.sat σ).card = 2 * n + 1 ∧
      ∀ y ∈ N, (∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), M.π (el Z hw x) y = y) →
        ∀ j ≤ 2 * n + 1, ∀ J : Finset (GLv (Fin (2 * n + 1)) w),
          (DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (UnitaryTraceFormula.tk w (2 * n + 1) j) J →
            ∑ c ∈ J, M.π (el Z hw c) y = UnitaryTraceFormula.ev w (2 * n + 1) j (AutomorphicTensorProduct.sat σ) • y) ∧
          (DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (UnitaryTraceFormula.tk w (2 * n + 1) j)⁻¹ J →
            ∑ c ∈ J, M.π (el Z hw c) y = UnitaryTraceFormula.ev w (2 * n + 1) j ((AutomorphicTensorProduct.sat σ).map (·⁻¹)) • y) := by
  obtain ⟨y₀, hy₀, y₀0, hK₀⟩ := h0
  have hsph : σ.Sph := by
    obtain ⟨j, -, hm⟩ := fix_span Z hw hc hN hL hy₀ hK₀
    by_contra hns
    refine y₀0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ hm))
    rintro _ ⟨h, -, v, hv, rfl⟩
    have v0 : v = 0 := by_contra fun e => hns ⟨v, e, hv⟩
    simp [v0]
  obtain ⟨α, hα, hsat⟩ := TameTaylorWilesSystems.sat_spec (good_of_loc Z hw hc hL) hsph
  refine ⟨hsph, by rw [hsat]; simp [AutomorphicRepresentationsGL.ms], fun y hy hK j hj J => ?_⟩
  obtain ⟨φ, hφ, hm⟩ := fix_span Z hw hc hN hL hy hK
  have main : ∀ c : ℂ, (∀ v, (∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), σ.π x v = v) →
      ∑ x ∈ J, σ.π x v = c • v) → ∑ x ∈ J, M.π (el Z hw x) y = c • y := by
    intro c hc'
    clear hy hK
    induction hm using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨h, hh, v, hv, rfl⟩ := hz
      rw [← map_smul, ← map_smul, ← hc' v hv, map_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hφ, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, hh x]
    | zero => simp
    | add a b _ _ ha hb => simp [Finset.sum_add_distrib, ha, hb]
    | smul r a _ ha => simp only [map_smul, ← Finset.smul_sum, ha, smul_comm c]
  rw [hsat]
  exact ⟨fun hJ => main _ fun v hv => rep_fwd hα hj hJ v hv, fun hJ => main _ fun v hv => rep_inv hα hj hJ v hv⟩

end ArtinAllFieldsProofs.SphericalHeckeFrame
