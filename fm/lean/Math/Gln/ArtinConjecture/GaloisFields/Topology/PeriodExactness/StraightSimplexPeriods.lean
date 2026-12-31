import Gln.ArtinConjecture.GaloisFields.Topology.PeriodExactness.VectorChainPairing
import Gln.ArtinConjecture.GaloisFields.Topology.CupProduct.DualConeFormula
import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.PairingLinearity
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PeriodExactness
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinSoluble.Z.K (cob)

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def vt (n : ℕ) (s : List (GL (Fin N) K)) (h : s.length = n + 1) : Fin (n + 1) → X.H :=
  fun i => ptγ X (s.get ⟨i.val, by have := i.isLt; omega⟩)

def toStraightChain (w : W X) : X.SimplexChains X.q :=
  w.sum fun x v => if h : x.1.length = X.q + 1 then Finsupp.single (x.2, vt X X.q x.1 h) v else 0

theorem toChain_add (w₁ w₂ : W X) : toStraightChain X (w₁ + w₂) = toStraightChain X w₁ + toStraightChain X w₂ := by
  unfold toStraightChain
  refine Finsupp.sum_add_index' (fun x => by split_ifs <;> simp) (fun x v₁ v₂ => ?_)
  split_ifs <;> simp [Finsupp.single_add]

theorem toChain_single (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) :
    toStraightChain X (Finsupp.single x v) =
      if h : x.1.length = X.q + 1 then Finsupp.single (x.2, vt X X.q x.1 h) v else 0 := by
  unfold toStraightChain
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

theorem toChain_support_mem_cone (w : W X) : ∀ c ∈ (toStraightChain X w).support, ∀ i, c.2 i ∈ X.cone := by
  intro c hc i
  unfold toStraightChain at hc
  obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hc)
  split_ifs at hx with h
  · have := Finsupp.support_single_subset hx
    rw [Finset.mem_singleton] at this
    subst this
    exact ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _
  · simp at hx

theorem int_dot {n : ℕ} (f : (Fin n → ℝ) → X.δ → ℂ) (hf : IntegrableOn f (Setup.simp n)) (v : X.δ → ℂ) :
    (∫ t in Setup.simp n, f t) ⬝ᵥ v = ∫ t in Setup.simp n, f t ⬝ᵥ v := by
  let L : (X.δ → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun u => u ⬝ᵥ v, map_add' := fun u w => add_dotProduct _ _ _,
      map_smul' := fun c u => by simp [smul_dotProduct] }
  exact (L.integral_comp_comm hf).symm

theorem intZ_toChain_eq_pairing (β : X.ValuedDifferentialForm X.q) (hβ : X.Closed0 false β) (w : W X) :
    X.simplexChainIntegral β (toStraightChain X w) = pr X (dRγ X β) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp [toStraightChain, Setup.simplexChainIntegral]
  | add w₁ w₂ h₁ h₂ =>
    rw [toChain_add, ArtinGaloisProofs.ConeHomotopyAnyDegree.chainIntegral_add_chain X β hβ _ _ (toChain_support_mem_cone X w₁) (toChain_support_mem_cone X w₂), h₁, h₂, map_add]
  | single x v =>
    rw [toChain_single, vectorChainPairing_single]
    by_cases h : x.1.length = X.q + 1
    · rw [dif_pos h]
      unfold Setup.simplexChainIntegral dRγ
      rw [Finsupp.sum_single_index (by simp), dif_pos h]
      unfold Setup.straightSimplexDeRhamMap
      have hx : ∀ i, vt X X.q x.1 h i ∈ X.cone := fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _
      have hint : IntegrableOn (fun t => β (X.pt (vt X X.q x.1 h) t) x.2
          (fun i => vt X X.q x.1 h i.succ - vt X X.q x.1 h 0)) (Setup.simp X.q) := by
        refine ContinuousOn.integrableOn_compact (ArtinGaloisProofs.CupConeFormula.simp_compact X.q) ?_
        have hpt : Continuous (fun t : Fin X.q → ℝ => X.pt (vt X X.q x.1 h) t) := by
          unfold Setup.pt; fun_prop
        have h1 : ContinuousOn (fun t => β (X.pt (vt X X.q x.1 h) t) x.2) (Setup.simp X.q) :=
          (hβ.smooth x.2).continuousOn.comp hpt.continuousOn
            (fun t ht => ArtinGaloisProofs.CupConeFormula.pt_mem X _ hx t ht)
        exact (continuous_eval_const _).comp_continuousOn h1
      exact (int_dot X _ hint v).symm
    · rw [dif_neg h]
      unfold dRγ
      rw [dif_neg h]
      simp [Setup.simplexChainIntegral]
end
end ArtinGaloisProofs.PeriodExactness
