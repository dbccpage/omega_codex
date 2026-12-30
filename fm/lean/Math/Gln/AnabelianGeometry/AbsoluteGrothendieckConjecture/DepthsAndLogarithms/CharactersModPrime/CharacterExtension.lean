import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.EdgeCount
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.ConfigurationProductFibres.K
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem character_eq_of_inv_mul_eq_zero {G : Subgroup F} {χ : F → ZMod p} (hχ : isLocallyConstantHomZMod p G χ) {x y : F}
    (hx : x ∈ G) (hy : y ∈ G) (h : χ (x⁻¹ * y) = 0) : χ x = χ y := by
  have h1 := hχ.2 x hx (x⁻¹ * y) (G.mul_mem (G.inv_mem hx) hy)
  rw [mul_inv_cancel_left, h, add_zero] at h1
  exact h1.symm

theorem exists_open_subgroup_extend_characters {ι : Type} [Finite ι] (G : Subgroup F) (χ : ι → F → ZMod p)
    (hχ : ∀ i, isLocallyConstantHomZMod p G (χ i)) :
    ∃ U : Subgroup F, IsOpen (U : Set F) ∧ G ≤ U ∧ ∀ i,
      ∃ l' : F → ZMod p, isLocallyConstantHomOn p U l' ∧ ∀ x ∈ G, l' x = χ i x := by
  classical
  choose O hO hOe using fun i : ι => isOpen_induced_iff.1 ((hχ i).1.isOpen_fiber 0)
  have hW : IsOpen (⋂ i, O i) := isOpen_iInter_of_finite hO
  have h1W : (1 : F) ∈ (⋂ i, O i) := by
    refine Set.mem_iInter.2 fun i => ?_
    have : (1 : G) ∈ Subtype.val ⁻¹' O i := by
      rw [hOe]
      show χ i ((1 : G) : F) = 0
      have := (hχ i).2 1 G.one_mem 1 G.one_mem
      rw [mul_one] at this
      simpa using this
    exact this
  obtain ⟨N0, hN0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1W
  let N : Subgroup F := N0.toSubgroup
  have hNn : N.Normal := N0.isNormal'
  have hNo : IsOpen (N : Set F) := N0.isOpen'
  have hkey : ∀ i, ∀ x y : G,
      (QuotientGroup.mk (x : F) : F ⧸ N) = QuotientGroup.mk (y : F) → χ i x = χ i y := by
    intro i x y hxy
    refine character_eq_of_inv_mul_eq_zero p (hχ i) x.2 y.2 ?_
    have h1 : ((x⁻¹ * y : G) : F) ∈ N := QuotientGroup.eq.1 hxy
    have h2 : (x⁻¹ * y : G) ∈ Subtype.val ⁻¹' O i := Set.mem_iInter.1 (hN0 h1) i
    rw [hOe] at h2
    simpa using h2
  have hex : ∀ u ∈ G ⊔ N, ∃ x : G, (QuotientGroup.mk (x : F) : F ⧸ N) = QuotientGroup.mk u := by
    intro u hu
    have hu' : u ∈ ((G ⊔ N : Subgroup F) : Set F) := hu
    rw [Subgroup.mul_normal] at hu'
    obtain ⟨x, hx, m, hm, rfl⟩ := hu'
    exact ⟨⟨x, hx⟩, QuotientGroup.eq.2 (by simpa using hm)⟩
  let r : F → G := fun u => if h : u ∈ G ⊔ N then (hex u h).choose else 1
  have hr : ∀ u ∈ G ⊔ N, (QuotientGroup.mk (r u : F) : F ⧸ N) = QuotientGroup.mk u := by
    intro u hu
    simp only [r, dif_pos hu]
    exact (hex u hu).choose_spec
  refine ⟨G ⊔ N, Subgroup.isOpen_mono le_sup_right hNo, le_sup_left,
    fun i => ⟨fun u => χ i (r u), ⟨?_, ?_⟩, ?_⟩⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hUo : IsOpen {y : (G ⊔ N : Subgroup F) | (x : F)⁻¹ * (y : F) ∈ N} :=
      hNo.preimage (continuous_const.mul continuous_subtype_val)
    have hxU : x ∈ {y : (G ⊔ N : Subgroup F) | (x : F)⁻¹ * (y : F) ∈ N} := by
      show (x : F)⁻¹ * (x : F) ∈ N
      rw [inv_mul_cancel]
      exact N.one_mem
    filter_upwards [hUo.mem_nhds hxU] with y hy
    refine hkey i _ _ ?_
    rw [hr _ y.2, hr _ x.2]
    exact (QuotientGroup.eq.2 hy).symm
  · intro u hu v hv
    rw [← (hχ i).2 _ (r u).2 _ (r v).2]
    have := hkey i (r (u * v)) (r u * r v) (by
      rw [hr _ (Subgroup.mul_mem _ hu hv), Subgroup.coe_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_mul, hr _ hu, hr _ hv])
    simpa using this
  · intro x hx
    exact hkey i _ ⟨x, hx⟩ (hr _ (Subgroup.mem_sup_left hx))
end

end
end AbsoluteGrothendieck.ConfigurationProductFibres.K
