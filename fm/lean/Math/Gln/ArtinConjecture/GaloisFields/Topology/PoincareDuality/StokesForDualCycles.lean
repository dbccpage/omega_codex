import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.PairingLinearity
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.OnLists
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.PoincareDualCycleSplit
open ArtinGalois.Z ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem cycStokes_n (X : Setup K N) {n : ℕ} (z : X.SimplexChains n) (hz : X.Cycle true z) (β₁ β₂ : X.ValuedDifferentialForm n)
    (h₁ : X.Closed0 false β₁) (h₂ : X.Closed0 false β₂) (hc : ArtinGalois.StraightSimplexDeRham.AreCohomologousForms X false β₁ β₂) :
    X.simplexChainIntegral β₁ z = X.simplexChainIntegral β₂ z := by
  rcases hc with heq | ⟨m, rfl, γ, hγ, hd⟩
  · unfold Setup.simplexChainIntegral
    refine Finsupp.sum_congr fun c hc => ?_
    refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas _) fun t ht => ?_
    rw [heq c.1 _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X (hz.1 c hc) ht)]
  · let F : FiniteAdelicGeneralLinear₂ K N → (Fin (m + 1) → X.H) → X.δ → ℂ := fun a y => X.straightSimplexDeRhamMap γ a y
    have hFe : ∀ (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N), ∀ u ∈ X.U, ∀ y : Fin (m + 1) → X.H, (∀ i, y i ∈ X.cone) →
        F (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ (!true) g *ᵥ F a y := by
      intro g a u hu y hy
      show X.straightSimplexDeRhamMap γ (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ false g *ᵥ X.straightSimplexDeRhamMap γ a y
      rw [mul_assoc, ArtinGaloisProofs.StokesOnLists.dRv_act hγ g (a * u) y hy]
      congr 1
      unfold Setup.straightSimplexDeRhamMap
      refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas _) fun t ht => ?_
      rw [hγ.lev u hu _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht)]
    have hcyc := hz.2 F (Nat.succ_pos m) hFe
    have key : ∀ c ∈ z.support,
        (∫ t in Setup.simp (m + 1), β₁ (X.pt c.2 t) c.1 (fun i => c.2 i.succ - c.2 0) ⬝ᵥ z c) -
        (∫ t in Setup.simp (m + 1), β₂ (X.pt c.2 t) c.1 (fun i => c.2 i.succ - c.2 0) ⬝ᵥ z c) =
        ∑ i : Fin (m + 1 + 1), (-1) ^ i.val * (F c.1 (c.2 ∘ i.succAbove) ⬝ᵥ z c) := by
      intro c hc
      have hy : ∀ i, c.2 i ∈ X.cone := hz.1 c hc
      let L : (X.δ → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun w => w ⬝ᵥ z c
          map_add' := fun w₁ w₂ => add_dotProduct w₁ w₂ (z c)
          map_smul' := fun r w => by simp [smul_dotProduct] }
      have hL : ∀ w, L w = w ⬝ᵥ z c := fun w => rfl
      have i₁ := ArtinGaloisProofs.StokesOnLists.integ h₁.smooth c.1 c.2 hy (fun i => c.2 i.succ - c.2 0)
      have i₂ := ArtinGaloisProofs.StokesOnLists.integ h₂.smooth c.1 c.2 hy (fun i => c.2 i.succ - c.2 0)
      have e1 : (∫ t in Setup.simp (m + 1), β₁ (X.pt c.2 t) c.1 (fun i => c.2 i.succ - c.2 0) ⬝ᵥ z c) =
          L (∫ t in Setup.simp (m + 1), β₁ (X.pt c.2 t) c.1 (fun i => c.2 i.succ - c.2 0)) :=
        L.integral_comp_comm i₁
      have e2 : (∫ t in Setup.simp (m + 1), β₂ (X.pt c.2 t) c.1 (fun i => c.2 i.succ - c.2 0) ⬝ᵥ z c) =
          L (∫ t in Setup.simp (m + 1), β₂ (X.pt c.2 t) c.1 (fun i => c.2 i.succ - c.2 0)) :=
        L.integral_comp_comm i₂
      have e3 : (∫ t in Setup.simp (m + 1), β₁ (X.pt c.2 t) c.1 (fun i => c.2 i.succ - c.2 0)) -
          (∫ t in Setup.simp (m + 1), β₂ (X.pt c.2 t) c.1 (fun i => c.2 i.succ - c.2 0)) =
          ArtinGalois.StokesWedgeAlexanderWhitney.gI (extDeriv (γ · c.1)) c.2 := by
        rw [← integral_sub i₁ i₂]
        unfold ArtinGalois.StokesWedgeAlexanderWhitney.gI
        refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas _) fun t ht => ?_
        exact hd c.1 _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht) _
      have hS := ArtinGalois.StokesWedgeAlexanderWhitney.stokesStraightSimplex_holds X.H (X.δ → ℂ) X.cone m (γ · c.1) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)
        ((hγ.smooth c.1).of_le (by simp)) c.2
        (convexHull_min (Set.range_subset_iff.2 hy) (ArtinGaloisProofs.DeRhamCocycleStokes.cone_convex X))
      rw [e1, e2, ← map_sub, e3, ← hS, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e4 : ((-1 : ℝ) ^ k.val) • ArtinGalois.StokesWedgeAlexanderWhitney.gI (γ · c.1) (c.2 ∘ k.succAbove) =
          ((-1 : ℂ) ^ k.val) • F c.1 (c.2 ∘ k.succAbove) := by
        funext j
        simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast
        rfl
      rw [e4, map_smul, hL, smul_eq_mul]
    rw [← sub_eq_zero]
    unfold Setup.simplexChainIntegral
    rw [← Finsupp.sum_sub]
    exact (Finsupp.sum_congr key).trans hcyc

theorem cycStokes_holds : CycStokes := by
  intro K _ _ N X z' hz β₁ β₂ h₁ h₂ hc
  exact cycStokes_n X z' hz β₁ β₂ h₁ h₂ hc

theorem cyclePoincareDuality_of_pairingInt_pairingStokes (hF : FinDimQ) (hN : Nondeg) (hI : PairInt) (hPS : PairStokes) : ArtinGalois.PoincareDualCycles.CyclePoincareDuality :=
  cyclePoincareDuality_of_stokes_nondeg_pairingInt cycStokes_holds hF hN hI hPS

end ArtinGaloisProofs.PoincareDualCycleSplit
