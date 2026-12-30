import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.DataStatements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Main
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem latticeSpanRankBound_of_parts (hC3 : C3) (hBd : Bd) (hG4 : G4) (hU4 : U4) (hK1 : K1) (hTM : ArtinSchreierPicard.TM) : EquivariantMapCountDataBound := by
  have key : ∀ (K H : Type) [Field K] [AddCommMonoid H] [Module K H] (W : Submodule K H) (n : ℕ),
      (∀ (I : Type) [Fintype I] (j : I → H), (∀ i, j i ∈ W) → LinearIndependent K j → Fintype.card I ≤ 4 * n) →
      Module.rank K W ≤ 4 * (n : Cardinal) := by
    intro K H _ _ _ W n h
    have hc : (4 : Cardinal) * (n : Cardinal) = ((4 * n : ℕ) : Cardinal) := by
      push_cast; rfl
    rw [hc]
    apply rank_le
    intro s hs
    have hs' := h s (fun i => ((i : W) : H)) (fun i => (i : W).2) (hs.map_injOn W.subtype W.injective_subtype.injOn)
    rwa [Fintype.card_coe] at hs'
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR V0 hV0 io0 g0 hio0 hg0
  have hV : V0 = LiftableThetaPart T M φ θ := SetLike.ext fun v => (hV0 v).trans (mem_liftableThetaPart_iff T M φ θ v).symm
  subst hV
  have hio : io0 = TateLiftLinearMap X T (LiftableThetaPart T M φ θ) (mem_sameDiscClasses_of_liftableThetaPart T M φ θ) :=
    lift_unique_of_Ic X T _ _ hio0 (tateLiftLinearMap_coverInclusionCondition X T _ _)
  subst hio
  have hA := galoisAndEndomorphismAction_mem_liftableThetaPart hTM semilinearAutPreservesPicSubgroup_holds T M k₀ τ φ θ ζ ζ' hG hS
  have hk0 : ∀ σ, IsIsometryFixingField k σ → IsIsometryFixingField k₀ σ := fun σ hσ => ⟨hσ.1, fun c hc => hσ.2 c (hG.2.1.1 hc)⟩
  have hiocomm := tateLiftLinearMap_comp_restriction_comm hTM X T k₀ φ θ hA (hK1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X hG.2.2.2.1).1 hk0
  refine Exists.elim hG.2.2.2.2 fun nb h1 => Exists.elim h1 fun u h2 => Exists.elim h2 fun u' h3 => Exists.elim h3 fun NB hBl => ?_
  refine Exists.elim (hU4 l f r k ρ R Ω κ F B P b a ε E Y M τ S X nb u u' NB hBl) fun _x h4 => Exists.elim h4 fun _y h5 =>
    Exists.elim h5 fun _e h6 => Exists.elim h6 fun _J h7 => Exists.elim h7 fun _J' h8 => ?_
  have hLa := h8.2.2.2
  have hLeq := span_lattice_le_galoisIntertwiners X E _ (fun σ => StableSubspaceRestriction₂ _ _ hA (some σ)) hiocomm (fun j hj => (hLa j hj).2.2.1)
  have hθ : IsIntegral ℚ_[l] θ := by
    obtain ⟨P0, hP0m, hP0, -⟩ := hS.1.ir
    by_contra hni
    rw [minpoly.eq_zero hni] at hP0
    exact (hP0m.map (Int.castRingHom ℚ_[l])).ne_zero hP0
  have hDm' : Module.finrank ℚ_[l] (Vp T φ θ) ≤ 2 * (minpoly ℚ_[l] θ).natDegree :=
    minpolyKernelDimensionBound_holds l T.w (epsilon fun N : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, φ (T.b v) = T.b (N *ᵥ v)) θ hθ hS.1.rk
  have hle : Module.finrank ℚ_[l] (LiftableThetaPart T M φ θ) ≤ Module.finrank ℚ_[l] (Vp T φ θ) :=
    Submodule.finrank_mono (liftableThetaPart_le_thetaPart T M φ θ)
  refine key _ _ _ _ fun I _ j hj hli => ?_
  have hRB := card_le_two_mul_finrank_of_equivariant hC3 hBd hG4 E Y (M := LiftableThetaPart T M φ θ) (fun σ => StableSubspaceRestriction₂ _ _ hA (some σ)) j
    (fun σ hσ => stableSubspaceRestriction_bijective hTM T M k₀ τ φ θ hA σ (hk0 σ hσ))
    (fun i σ hσ => hLeq (hj i) σ hσ) hli
  exact hRB.trans ((Nat.mul_le_mul_left 2 (hle.trans hDm')).trans (Nat.mul_assoc 2 2 _).ge)

end PadicSections.G.LocalCurveModels
