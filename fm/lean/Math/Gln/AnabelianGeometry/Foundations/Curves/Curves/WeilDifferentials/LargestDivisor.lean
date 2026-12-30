import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements

universe u

namespace PadicSections
namespace K

open B

private theorem mem_repartitionSpace_of_mem_divisor_bounded {k F : Type u} [Field k] [Field F] [Algebra k F] {D : HDiv k F}
    {x : HPlace k F → F} (hx : x ∈ RrA D) : x ∈ RepartitionSpace k F :=
  Submodule.subset_span (Set.mem_iUnion.2 ⟨D, hx⟩)

private theorem repartitions_mono_of_repartitionSpaceSup (h1s : RepartitionSpaceSup.{u}) {k F : Type u} [Field k] [Field F]
    [Algebra k F] {D D' : HDiv k F} (h : D ≤ D') : RrA D ≤ RrA D' := by
  have e := h1s k F D D'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem weilDifferentialsOfDivisor_anti₂ (h1s : RepartitionSpaceSup.{u}) {k F : Type u} [Field k] [Field F]
    [Algebra k F] {D D' : HDiv k F} (h : D ≤ D') {ω : Module.Dual k (RepartitionSpace k F)}
    (hω : ω ∈ WeilDifferentialsOfDivisor D') : ω ∈ WeilDifferentialsOfDivisor D := by
  intro a ha
  apply hω a
  rcases ha with ha | ha
  · exact Or.inl (repartitions_mono_of_repartitionSpaceSup h1s h ha)
  · exact Or.inr ha

private theorem mem_weilDifferentialsOfDivisor_sup₂ (h1s : RepartitionSpaceSup.{u}) {k F : Type u} [Field k] [Field F]
    [Algebra k F] {D D' : HDiv k F} {ω : Module.Dual k (RepartitionSpace k F)} (hω : ω ∈ WeilDifferentialsOfDivisor D)
    (hω' : ω ∈ WeilDifferentialsOfDivisor D') : ω ∈ WeilDifferentialsOfDivisor (D ⊔ D') := by
  intro a ha
  rcases ha with ha | ha
  · rw [h1s k F D D'] at ha
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ha
    have e : a = ⟨x, mem_repartitionSpace_of_mem_divisor_bounded hx⟩ + ⟨y, mem_repartitionSpace_of_mem_divisor_bounded hy⟩ := Subtype.ext hxy.symm
    rw [e, map_add, hω _ (Or.inl hx), hω' _ (Or.inl hy), add_zero]
  · exact hω a (Or.inr ha)

theorem weilDifferential_has_divisor (h1s : RepartitionSpaceSup.{u}) (h5 : WeilDifferentialDegreeBound.{u}) : WeilDifferentialHasDivisor.{u} := by
  intro k F _ _ _ hB g hg ω D₁ hD₁ hω0
  obtain ⟨m, ⟨K, hK, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : HDiv k F, ω ∈ WeilDifferentialsOfDivisor D ∧ HDiv.deg D = z)
    ⟨2 * g - 2, fun z ⟨D, hD, hz⟩ => hz ▸ h5 k F hB g hg D ω hD hω0⟩ ⟨_, D₁, hD₁, rfl⟩
  refine ⟨K, fun D => ⟨fun hD => ?_, fun hle => weilDifferentialsOfDivisor_anti₂ h1s hle hK⟩⟩
  have hdeg : HDiv.deg (D ⊔ K) ≤ HDiv.deg K := hmax _ ⟨_, mem_weilDifferentialsOfDivisor_sup₂ h1s hD hK, rfl⟩
  have hEdeg : HDiv.deg (D ⊔ K - K) = HDiv.deg (D ⊔ K) - HDiv.deg K :=
    map_sub (degHom k F) (D ⊔ K) K
  have hE : ∀ W, (D ⊔ K - K) W = D W ⊔ K W - K W := fun W => by
    rw [Finsupp.sub_apply, Finsupp.sup_apply]
  rw [Finsupp.le_def]
  intro V
  by_contra hlt0
  have hlt := not_le.1 hlt0
  have hEV : 0 < (D ⊔ K - K) V := by
    rw [hE]; exact sub_pos.2 (lt_of_lt_of_le hlt le_sup_left)
  have hVs : V ∈ (D ⊔ K - K).support := Finsupp.mem_support_iff.2 hEV.ne'
  have hsum : (D ⊔ K - K) V * ((V.deg : ℕ) : ℤ) ≤ HDiv.deg (D ⊔ K - K) := by
    unfold HDiv.deg Finsupp.sum
    exact Finset.single_le_sum (f := fun W => (D ⊔ K - K) W * ((W.deg : ℕ) : ℤ))
      (fun W _ => mul_nonneg (by rw [hE]; exact sub_nonneg.2 le_sup_right)
        (Int.natCast_nonneg _)) hVs
  rw [hB.2.2.2.2 V] at hsum
  omega

end K
end PadicSections
