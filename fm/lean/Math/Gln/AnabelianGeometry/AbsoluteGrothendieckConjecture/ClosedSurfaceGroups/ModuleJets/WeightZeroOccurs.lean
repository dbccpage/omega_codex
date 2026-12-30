import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.GaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.PerfectForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.CommonKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def surfaceSystemForm₂ {X : Type} {g : ℕ} (a b : Fin g → X) : (X → ℂ_[p]) →ₗ[ℂ_[p]] (X → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  LinearMap.mk₂ ℂ_[p] (fun φ ψ => ∑ i, (φ (a i) * ψ (b i) - φ (b i) * ψ (a i)))
    (fun _ _ _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp; ring)
    (fun _ _ _ => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp; ring)
    (fun _ _ _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp; ring)
    (fun _ _ _ => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp; ring)

theorem exists_ne_zero_weight_zero (B : Base p) : ∃ (H : Subgroup (padicInertiaSubgroup p)) (ψ : (⊤ : Subgroup B.F) → ℂ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ B.H0 ∧ ψ ≠ 0 ∧ isCyclotomicEigenHom p B.ρ ⊤ H 0 ψ := by
  classical
  obtain ⟨⟨hp, -, -, -, hAct, hG1⟩, hS, h2⟩ := B.hyp
  obtain ⟨H, hHo, hH0, -, hG⟩ := hG1 ⊤ isOpen_univ
  by_contra hn
  push Not at hn
  obtain ⟨π, hπ, hπe⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.exists_dual_homs_surfaceGenerators p hS
  let y : Fin B.g ⊕ Fin B.g → (⊤ : Subgroup B.F) → ℂ_[p] := fun k v => (rankOneBaseCp p).ι (π k v)
  have hy : ∀ k, isContinuousHomToCp p ⊤ (y k) := fun k =>
    ⟨(rankOneBaseCp p).ι_cont.comp (hπ k).1.domRestrict, fun u v => by
      simp only [y, Subgroup.coe_mul, (hπ k).2 u u.2 v v.2, map_add]⟩
  have hexp : ∀ φ, isContinuousHomToCp p ⊤ φ → φ = ∑ k, φ (Sum.elim B.α B.β k) • y k := fun φ hφ => by
    have hv : ∀ j, (φ - ∑ k, φ (Sum.elim B.α B.β k) • y k) (Sum.elim B.α B.β j) = 0 := fun j => by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, y, hπe, smul_eq_mul, apply_ite, map_one, map_zero,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
    exact sub_eq_zero.1 (SurfaceSenOperatorExistence.th_zero_of_surf ⊤ isOpen_univ B.α B.β hS _
      ((cl_homs p ⊤).sub_mem hφ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hy k)))
      (fun i => hv (Sum.inl i)) fun i => hv (Sum.inr i))
  let t : B.H0 → ((⊤ : Subgroup B.F) → ℂ_[p]) →ₗ[ℂ_[p]] ((⊤ : Subgroup B.F) → ℂ_[p]) := fun σ =>
    LinearMap.funLeft _ _ fun v => ⟨B.ρ σ v, trivial⟩
  have hom : ∀ σ φ ψ, isContinuousHomToCp p ⊤ φ → isContinuousHomToCp p ⊤ ψ →
      surfaceSystemForm₂ B.α B.β (t σ φ) (t σ ψ) = (rankOneBaseCp p).ι (cyclotomicCharPadicInt₃ p σ) * surfaceSystemForm₂ B.α B.β φ ψ := fun σ φ ψ hφ hψ => by
    have hk : ∀ k l, surfaceSystemForm₂ B.α B.β (t σ (y k)) (t σ (y l)) =
        (rankOneBaseCp p).ι (cyclotomicCharPadicInt₃ p σ) * surfaceSystemForm₂ B.α B.β (y k) (y l) := fun k l => by
      have := congrArg (rankOneBaseCp p).ι (h2 σ _ _ (hπ k) (hπ l))
      simp only [om, map_sum, map_sub, map_mul] at this
      exact this
    rw [hexp φ hφ, hexp ψ hψ]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hk, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∀ k φ, isCyclotomicEigenHom p B.ρ ⊤ H k φ → isCyclotomicEigenHom p B.ρ ⊤ H 1 φ := fun k φ hφ => by
    by_cases h0 : φ = 0
    · subst h0; exact ⟨hφ.1, fun σ _ u _ => by simp [cl_smul_zero]⟩
    · rcases B.w01 ⊤ H k φ isOpen_univ hHo hH0 h0 hφ with rfl | rfl
      · exact absurd hφ (hn H φ hHo hH0 h0)
      · exact hφ
  have h3 : ∀ φ ψ, isCyclotomicEigenHom p B.ρ ⊤ H 1 φ → isCyclotomicEigenHom p B.ρ ⊤ H 1 ψ → surfaceSystemForm₂ B.α B.β φ ψ = 0 := fun φ ψ hφ hψ => by
    refine WeightOneOccurrence.tateTwistNoInvariants_holds hp H 1 _ hHo one_ne_zero fun σ hσ => ?_
    have e := hom ⟨σ, hH0 hσ⟩ φ ψ hφ.1 hψ.1
    have hc : (rankOneBaseCp p).ι (cyclotomicCharPadicInt₃ p (⟨σ, hH0 hσ⟩ : B.H0)) = cyclotomicCharPow p σ 1 := by simp [cyclotomicCharPow]
    refine mul_left_cancel₀ (chiPow_ne σ 1) ?_
    rw [← hc, ← e, hc]
    let τ := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ
    have e1 : ∀ u, t ⟨σ, hH0 hσ⟩ φ u = cyclotomicCharPow p σ 1 * τ (φ u) := fun u => hφ.2 ⟨σ, hH0 hσ⟩ hσ u trivial
    have e2 : ∀ u, t ⟨σ, hH0 hσ⟩ ψ u = cyclotomicCharPow p σ 1 * τ (ψ u) := fun u => hψ.2 ⟨σ, hH0 hσ⟩ hσ u trivial
    show _ * (_ * τ _) = _
    simp only [surfaceSystemForm₂, LinearMap.mk₂_apply, e1, e2, map_sum, map_sub, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let i0 : Fin B.g := ⟨0, by have := hS.1; omega⟩
  obtain ⟨n, c, ψ, k, hψ, e⟩ := hG _ (hy (Sum.inl i0))
  obtain ⟨n', c', ψ', k', hψ', e'⟩ := hG _ (hy (Sum.inr i0))
  have h4 : surfaceSystemForm₂ B.α B.β (y (Sum.inl i0)) (y (Sum.inr i0)) = 0 := by
    rw [e, e', show (fun u => ∑ i, c i * ψ i u) = ∑ i, c i • ψ i from funext fun u => by simp [Finset.sum_apply],
      show (fun u => ∑ i, c' i * ψ' i u) = ∑ i, c' i • ψ' i from funext fun u => by simp [Finset.sum_apply]]
    simp [h3 _ _ (h1 _ _ (hψ _)) (h1 _ _ (hψ' _))]
  have ha : ∀ j i, π j (B.α i) = if Sum.inl i = j then 1 else 0 := fun j i => hπe j (Sum.inl i)
  have hb : ∀ j i, π j (B.β i) = if Sum.inr i = j then 1 else 0 := fun j i => hπe j (Sum.inr i)
  simp [surfaceSystemForm₂, y, ha, hb, apply_ite] at h4

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
