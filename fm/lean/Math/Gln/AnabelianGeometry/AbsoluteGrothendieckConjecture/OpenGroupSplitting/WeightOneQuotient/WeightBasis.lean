import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.HomomorphismExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightVectors

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def cl_homs (V : Subgroup F) : Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := {φ | isContinuousHomToCp p V φ}
  add_mem' := fun {φ ψ} hφ hψ => ⟨hφ.1.add hψ.1, fun u v => by
    simp only [Pi.add_apply, hφ.2, hψ.2]; abel⟩
  zero_mem' := ⟨continuous_const, fun _ _ => by simp⟩
  smul_mem' := fun c φ hφ => ⟨hφ.1.const_smul c, fun u v => by
    simp only [Pi.smul_apply, hφ.2, smul_add]⟩
end

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem cl_basis (hF : ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ) (hW : OnlyWeightsZeroOne p ρ) {V : Subgroup F} (hV : IsOpen (V : Set F)) {R : ℕ}
    {b : Fin R → V} (hb : IsFreeProPBasis p V R b) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (m : ℕ) (x : Fin m → V → ℂ_[p]) (w : Fin m → ℤ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V ∧
      (∀ i, (w i = 0 ∨ w i = 1) ∧ isCyclotomicEigenHom p ρ V H (w i) (x i)) ∧
      (∀ φ, isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p] (Set.range x)) ∧
      LinearIndependent ℂ_[p] x := by
  obtain ⟨H, hHo, hH0, hK, hG⟩ := hG1 V hV
  set S : Set (V → ℂ_[p]) := {φ | ∃ k : ℤ, isCyclotomicEigenHom p ρ V H k φ}
  obtain ⟨B, hBS, hBsp, hBli⟩ := exists_linearIndependent ℂ_[p] S
  let E : (V → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → ℂ_[p]) := LinearMap.pi fun r => LinearMap.proj (b r)
  have hSh : Submodule.span ℂ_[p] (Set.range ((↑) : B → V → ℂ_[p])) ≤ cl_homs p V := by
    rw [Submodule.span_le, Subtype.range_coe]
    intro φ hφ; obtain ⟨k, hk⟩ := hBS hφ; exact hk.1
  have hEli : LinearIndependent ℂ_[p] (E ∘ ((↑) : B → V → ℂ_[p])) := by
    refine hBli.map ?_
    rw [Submodule.disjoint_def]
    intro φ hφ hφk
    have hφh : isContinuousHomToCp p V φ := hSh hφ
    funext v
    rw [cl_expand p hF hV hb φ hφh v, Pi.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    have : φ (b r) = 0 := congrFun hφk r
    rw [this, zero_mul]
  have : Finite B := hEli.finite_of_isNoetherian
  have : Fintype B := Fintype.ofFinite B
  let e := Fintype.equivFin B
  let x : Fin (Fintype.card B) → V → ℂ_[p] := fun i => (e.symm i : V → ℂ_[p])
  have hxS : ∀ i, x i ∈ S := fun i => hBS (e.symm i).2
  have hxli : LinearIndependent ℂ_[p] x := hBli.comp e.symm e.symm.injective
  classical
  refine ⟨H, Fintype.card B, x, fun i => if isCyclotomicEigenHom p ρ V H 0 (x i) then 0 else 1, hHo, hH0, hK,
    fun i => ?_, fun φ hφ => ?_, hxli⟩
  · by_cases h0 : isCyclotomicEigenHom p ρ V H 0 (x i)
    · simp [h0]
    · simp only [h0, if_false]
      refine ⟨by norm_num, ?_⟩
      obtain ⟨k, hk⟩ := hxS i
      rcases hW V H k (x i) hV hHo hH0 (hxli.ne_zero i) hk with rfl | rfl
      · exact absurd hk h0
      · exact hk
  · have hr : Set.range x = B := by
      ext φ; constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hφB; exact ⟨e ⟨φ, hφB⟩, by simp [x]⟩
    rw [hr, hBsp]
    obtain ⟨n, c, ψ, k, hψ, rfl⟩ := hG φ hφ
    have : (fun u => ∑ i, c i * ψ i u) = ∑ i, c i • ψ i := by
      funext u; simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k i, hψ i⟩)

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
