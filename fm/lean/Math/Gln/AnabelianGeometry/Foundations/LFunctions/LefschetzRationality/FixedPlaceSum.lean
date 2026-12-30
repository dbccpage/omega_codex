import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.FixedPlaceStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open B CurveTraceFormula GeometricTowerFields

theorem fixedPlaceTraceCount_of (hT : WeightedTraceAtFixedPlace) (hC : FixedPlacePairCount) : FixedPlaceTraceCount := by
  intro l p _ hp hlp ka K _ _ _ _ _ hF pi hpi E _ _ _ _ _ j W hG hD s hs1 hs2 hs3 f ch et hf3 hH hGal
    L' _ SL O _ ι ρ act Ψ U Γ _ _ lift σΓ ph0 hS m hm Wp gx hWg
  obtain ⟨bel, hbel, hTf, hXf, hmaps, hcnt⟩ :=
    hC l p hp hlp ka K hF pi hpi E j W hG hD s hs1 hs2 hs3 f ch et hf3 hH hGal
      L' SL O ι ρ act Ψ U Γ lift σΓ ph0 hS m hm
  have hTr := hT l p hp hlp ka K hF pi hpi E j W hG hD s hs1 hs2 hs3 f ch et hf3 hH hGal
      L' SL O ι ρ act Ψ U Γ lift σΓ ph0 hS m hm bel hbel Wp gx hWg
  set c : B.HPlace ka K → EllAdicAlgClosure l := fun v =>
    (ch (piE pi (Finsupp.single v 1)) : EllAdicAlgClosure l) ^ (m / v.deg) * y0 j W s (frX v ^ (m / v.deg)) with hc
  have hstep : ∀ γ : Γ,
      (et (lift γ * ph0 ^ m) : EllAdicAlgClosure l) *
        ι (∑ᶠ x ∈ {x : HPlace (kk p K) L' | x ∉ SL ∧ phFix (act (lift γ * ph0 ^ m)) x},
          LinearMap.trace O _ (dualRep ρ (gx γ x) ∘ₗ
            ((Ψ (lift γ * ph0 ^ m)).symm : (Fin 2 → O) →ₗ[O] (Fin 2 → O)).dualMap)) =
      ∑ v ∈ hTf.toFinset, c v *
        ({x : HPlace (kk p K) L' | x ∉ SL ∧ phFix (act (lift γ * ph0 ^ m)) x ∧ bel x = v}.ncard : EllAdicAlgClosure l) := by
    intro γ
    rw [finsum_mem_eq_finite_toFinset_sum _ (hXf γ), map_sum, Finset.mul_sum]
    have e1 : ∑ x ∈ (hXf γ).toFinset, (et (lift γ * ph0 ^ m) : EllAdicAlgClosure l) *
        ι (LinearMap.trace O _ (dualRep ρ (gx γ x) ∘ₗ
          ((Ψ (lift γ * ph0 ^ m)).symm : (Fin 2 → O) →ₗ[O] (Fin 2 → O)).dualMap)) =
        ∑ x ∈ (hXf γ).toFinset, c (bel x) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Set.Finite.mem_toFinset] at hx
      exact hTr γ x hx.1 hx.2
    rw [e1]
    have hm2 : ∀ x ∈ (hXf γ).toFinset, bel x ∈ hTf.toFinset := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      exact hmaps γ x hx.1 hx.2
    rw [← Finset.sum_fiberwise_of_maps_to hm2]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
      nsmul_eq_mul, mul_comm]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [Set.Finite.mem_toFinset, and_assoc]
  rw [Finset.sum_congr rfl (fun γ _ => hstep γ), Finset.sum_comm]
  unfold tS
  rw [show (∑ᶠ (x : B.HPlace ka K) (_ : x ∉ f ∧ x.deg ∣ m),
      (x.deg : EllAdicAlgClosure l) * (ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l) ^ (m / x.deg) *
        y0 j W s (frX x ^ (m / x.deg))) =
      ∑ᶠ x ∈ {v : B.HPlace ka K | v ∉ f ∧ v.deg ∣ m},
      (x.deg : EllAdicAlgClosure l) * (ch (piE pi (Finsupp.single x 1)) : EllAdicAlgClosure l) ^ (m / x.deg) *
        y0 j W s (frX x ^ (m / x.deg)) from rfl]
  rw [finsum_mem_eq_finite_toFinset_sum _ hTf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Set.Finite.mem_toFinset] at hv
  rw [← Finset.mul_sum]
  have h := hcnt v hv.1 hv.2
  have h' : (∑ γ : Γ, ({x : HPlace (kk p K) L' | x ∉ SL ∧ phFix (act (lift γ * ph0 ^ m)) x ∧ bel x = v}.ncard : EllAdicAlgClosure l)) =
      (v.deg : EllAdicAlgClosure l) * (Fintype.card Γ : EllAdicAlgClosure l) := by
    rw [← Nat.cast_sum, h]; push_cast; ring
  rw [h', hc]
  ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
