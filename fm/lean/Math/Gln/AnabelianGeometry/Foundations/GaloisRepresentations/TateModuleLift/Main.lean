import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.SpanEquivariant
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.Data
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.RankBound
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MinimalPolynomialKernel.Main
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Main
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option synthInstance.maxHeartbeats 400000 in
theorem tateModuleLift_of_data (hC3 : C3) (hBd : Bd) (hG4 : G4) (hU4 : U4) (hK1 : K1) (hCT : DimensionCount₃) (hTM : ArtinSchreierPicard.TM)
    (hDm : MinpolyKernelDimensionBound) (hyp252 : SemilinearAutPreservesPicSubgroup) (hDa : EquivariantMapCountData) : TateModuleLiftStatement := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR
  have hA := galoisAndEndomorphismAction_mem_liftableThetaPart hTM hyp252 T M k₀ τ φ θ ζ ζ' hG hS
  have hg0v : ∀ v, (StableSubspaceRestriction₂ _ _ hA none v).1 = mq T φ v ∧
      ∀ σ, IsIsometryFixingField k₀ σ → (StableSubspaceRestriction₂ _ _ hA (some σ) v).1 = mq T (Pic.push (τ σ)) v := by
    intro v
    refine ⟨rfl, fun σ hσ => ?_⟩
    show (if IsIsometryFixingField k₀ σ then mq T (Pic.push (τ σ)) else 0) v.1 = _
    rw [if_pos hσ]
  have hk0 : ∀ σ, IsIsometryFixingField k σ → IsIsometryFixingField k₀ σ := fun σ hσ => ⟨hσ.1, fun c hc => hσ.2 c (hG.2.1.1 hc)⟩
  have hio := tateLiftLinearMap_comp_restriction_comm hTM X T k₀ φ θ hA (hK1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X hG.2.2.2.1).1 hk0
  obtain ⟨nb, u, u', NB, hBl⟩ := hG.2.2.2.2
  obtain ⟨_x, _y, _e, _J, _J', -, -, -, hLa⟩ := hU4 l f r k ρ R Ω κ F B P b a ε E Y M τ S X nb u u' NB hBl
  have hLeq := span_lattice_le_galoisIntertwiners X E _ (fun σ => StableSubspaceRestriction₂ _ _ hA (some σ)) hio (fun j hj => (hLa j hj).2.2.1)
  obtain ⟨p, gE, s, Tu, mm, nn, hdeg, hirr, haev, hT, hId, hrk, hac, hm, hn, hcm, hcomm, -⟩ :=
    hDa l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR _ (mem_liftableThetaPart_iff T M φ θ)
      (TateLiftLinearMap X T (LiftableThetaPart T M φ θ) (mem_sameDiscClasses_of_liftableThetaPart T M φ θ)) (StableSubspaceRestriction₂ _ _ hA) (tateLiftLinearMap_coverInclusionCondition X T _ _) hg0v
  have hCt := (hCT l 0 E.toSv.Z _ _ p _ (StableSubspaceRestriction₂ _ _ hA none) gE s (fun _ => 0) _ Tu mm nn
    hirr haev hT hId hrk hac hm hn hcm hcomm).1
  obtain ⟨P0, hP0m, hP0, -⟩ := hS.1.ir
  have hθ : IsIntegral ℚ_[l] θ := by
    by_contra hni
    rw [minpoly.eq_zero hni] at hP0
    exact (hP0m.map (Int.castRingHom ℚ_[l])).ne_zero hP0
  have hd : 0 < (minpoly ℚ_[l] θ).natDegree := minpoly.natDegree_pos hθ
  have hLpos : 0 < Module.finrank ℚ_[l] (Submodule.span ℚ_[l]
      (MapSubgroupAlongEmbedding X E (TateLiftLinearMap X T (LiftableThetaPart T M φ θ) (mem_sameDiscClasses_of_liftableThetaPart T M φ θ)) : Set (LiftableThetaPart T M φ θ →ₗ[ℚ_[l]] E.toSv.Z))) := by
    rw [hCt, hdeg]; omega
  obtain ⟨bv, hbv⟩ := exists_linearIndependent_of_le_finrank (R := ℚ_[l]) (M := (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E (TateLiftLinearMap X T (LiftableThetaPart T M φ θ) (mem_sameDiscClasses_of_liftableThetaPart T M φ θ)) : Set (LiftableThetaPart T M φ θ →ₗ[ℚ_[l]] E.toSv.Z)))) le_rfl
  have hRB := card_le_two_mul_finrank_of_equivariant hC3 hBd hG4 E Y (M := LiftableThetaPart T M φ θ) (fun σ => StableSubspaceRestriction₂ _ _ hA (some σ))
    (fun i => (bv i).1)
    (fun σ hσ => stableSubspaceRestriction_bijective hTM T M k₀ τ φ θ hA σ (hk0 σ hσ))
    (fun i σ hσ => hLeq (bv i).2 σ hσ)
    (hbv.map_injOn (Submodule.subtype _) (Submodule.injective_subtype _).injOn)
  rw [Fintype.card_fin, hCt, hdeg] at hRB
  have hDm' : Module.finrank ℚ_[l] (Vp T φ θ) ≤ 2 * (minpoly ℚ_[l] θ).natDegree :=
    hDm l T.w (epsilon fun N : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, φ (T.b v) = T.b (N *ᵥ v)) θ hθ hS.1.rk
  have h2 : 2 * Module.finrank ℚ_[l] (Vp T φ θ) ≤ 2 * Module.finrank ℚ_[l] (LiftableThetaPart T M φ θ) :=
    calc 2 * Module.finrank ℚ_[l] (Vp T φ θ) ≤ 2 * (2 * (minpoly ℚ_[l] θ).natDegree) := Nat.mul_le_mul_left 2 hDm'
      _ = 4 * (minpoly ℚ_[l] θ).natDegree := by ring
      _ ≤ 2 * Module.finrank ℚ_[l] (LiftableThetaPart T M φ θ) := hRB
  have hle := Nat.le_of_mul_le_mul_left h2 (by norm_num)
  have heq : LiftableThetaPart T M φ θ = Vp T φ θ := Submodule.eq_of_le_of_finrank_le (liftableThetaPart_le_thetaPart T M φ θ) hle
  have hVp : ∀ v ∈ Vp T φ θ, T.b v ∈ M.SameDiscClasses := fun v hv => mem_sameDiscClasses_of_liftableThetaPart T M φ θ v (by rw [heq]; exact hv)
  exact ⟨TateLiftLinearMap X T (Vp T φ θ) hVp, tateLiftLinearMap_coverInclusionCondition X T (Vp T φ θ) hVp⟩

theorem tateModuleLift_of_data_of_parts (hC3 : C3) (hBd : Bd) (hG4 : G4) (hU4 : U4) (hK1 : K1) (hCT : DimensionCount₃) (hTM : ArtinSchreierPicard.TM) :
    EquivariantMapCountData → TateModuleLiftStatement :=
  tateModuleLift_of_data hC3 hBd hG4 hU4 hK1 hCT hTM minpolyKernelDimensionBound_holds semilinearAutPreservesPicSubgroup_holds
end PadicSections.G.LocalCurveModels
