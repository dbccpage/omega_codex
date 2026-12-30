import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.CycleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.RetractSubgroups

namespace AbsoluteGrothendieck.UniformWeights.EigenformRestriction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.UniformWeights.Jet AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_eigenform_restrict_eq (hp : p ≠ 2) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {D : Subgroup F} {H0 : Subgroup (padicInertiaSubgroup p)}
    (ρ : H0 →* MulAut F) (ρ1 : H0 →* MulAut D) (hρ : ∀ σ (d : D), ((ρ1 σ d : D) : F) = ρ σ d)
    {V : Subgroup D} {U : Subgroup F} (hle : ∀ u : V, ((u : D) : F) ∈ U) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (h2 : H ≤ H0) (h3 : actionPreservesSubgroup p ρ1 H V) {k0 : ℤ} {φ : V → ℂ_[p]}
    (hφ : isCyclotomicEigenHom p ρ1 V H k0 φ) {n : ℕ} (c : Fin n → ℂ_[p]) (ψ : Fin n → U → ℂ_[p]) (k : Fin n → ℤ)
    (hψ : ∀ i, isCyclotomicEigenHom p ρ U H (k i) (ψ i)) (he : ∀ u : V, φ u = ∑ i, c i * ψ i ⟨_, hle u⟩) :
    ∃ χ : U → ℂ_[p], isCyclotomicEigenHom p ρ U H k0 χ ∧ ∀ u : V, χ ⟨_, hle u⟩ = φ u := by
  classical
  have hcore := GenusZeroAndOpenSubgroups.EquivariantQuotient.relations_mem_span_fixed_single_weight (diffQuotientLimitZero_of_ne_two hp) H hH
    (X := V) (Fin.cons k0 k) (Fin.cons φ fun i u => ψ i ⟨_, hle u⟩)
    (fun σ hσ u => by
      have hu : ρ1 ⟨σ, h2 hσ⟩ (u : D) ∈ V := (h3 ⟨σ, h2 hσ⟩ hσ _).2 u.2
      refine ⟨⟨_, hu⟩, fun i => ?_⟩
      induction i using Fin.cases with
      | zero => exact hφ.2 ⟨σ, h2 hσ⟩ hσ u hu
      | succ i => exact (eigenHom_restrict p ρ ρ1 hρ hle (hψ i)).2 ⟨σ, h2 hσ⟩ hσ u hu)
    _ (Fin.cons 1 fun i => - c i) le_rfl (fun u => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul, Finset.sum_neg_distrib, he u]
      ring)
  by_contra hno
  have key : (Fin.cons 1 fun i => - c i : Fin (n + 1) → ℂ_[p]) 0 = 0 := by
    refine Submodule.span_induction (p := fun d _ => d 0 = 0) ?_ rfl
      (fun d d' _ _ h h' => by rw [Pi.add_apply, h, h', add_zero])
      (fun s d _ h => by rw [Pi.smul_apply, h, smul_zero]) hcore
    rintro d ⟨hd, k1, hk1, hfix⟩
    by_contra h0
    refine hno ⟨fun u => ∑ i, (-(d i.succ / d 0)) * ψ i u, ⟨⟨?_, fun u v => ?_⟩, fun σ hσ u hu => ?_⟩, fun u => ?_⟩
    · exact continuous_finset_sum _ fun i _ => continuous_const.mul (hψ i).1.1
    · simp only [(hψ _).1.2, mul_add, Finset.sum_add_distrib]
    · rw [smul_eq_inertiaRingHom, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : d i.succ = 0
      · simp [hi]
      · have h6 : k i = k0 := (hk1 _ hi).trans (hk1 0 h0).symm
        rw [(hψ i).2 σ hσ u hu, h6, map_mul, map_neg, map_div₀, ← smul_eq_inertiaRingHom, ← smul_eq_inertiaRingHom, ← smul_eq_inertiaRingHom,
          hfix σ hσ, hfix σ hσ]
        ring
    · have h5 := hd u
      rw [Fin.sum_univ_succ] at h5
      simp only [Fin.cons_zero, Fin.cons_succ] at h5
      apply mul_left_cancel₀ h0
      rw [Finset.mul_sum, eq_neg_of_add_eq_zero_left h5, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
  simp at key

end
end AbsoluteGrothendieck.UniformWeights.EigenformRestriction
