import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.ProcyclicGenerators
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section

theorem procyclicGeneratorLifting_statement : Lift_Cut := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ ρ ν w hρ h
  let K : OpenNormalSubgroup A → Set A := fun N =>
    (Cyc ν : Set A) ∩ ρ ⁻¹' {w} ∩ {γ : A | ∃ b : ℕ, (γ ^ b)⁻¹ * ν ∈ N.toSubgroup}
  have hcl : ∀ N, IsClosed (K N) := fun N => by
    refine ((isClosed_procyclic₂ ν).inter (isClosed_singleton.preimage hρ)).inter ?_
    have e : {γ : A | ∃ b : ℕ, (γ ^ b)⁻¹ * ν ∈ N.toSubgroup} =
        (QuotientGroup.mk : A → A ⧸ N.toSubgroup) ⁻¹' {x | ∃ b : ℕ, x ^ b = (ν : A ⧸ N.toSubgroup)} := by
      ext γ
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← QuotientGroup.mk_pow, QuotientGroup.eq]
    have : DiscreteTopology (A ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen'
    rw [e]
    exact (isClosed_discrete _).preimage QuotientGroup.continuous_mk
  have hne : ∀ N, (K N).Nonempty := fun N => by
    have : Finite (A ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
    obtain ⟨c, hc, hw⟩ := procyclicGeneratorExponent_holds B (ρ ν) w (Nat.card (A ⧸ N.toSubgroup)) Nat.card_pos h
    rw [← map_pow ρ ν (Nat.card _), grp_cyc_map ρ hρ] at hw
    obtain ⟨u, hu, hu2⟩ := hw
    have hle : Cyc (ν ^ Nat.card (A ⧸ N.toSubgroup)) ≤ N.toSubgroup := by
      apply Subgroup.topologicalClosure_minimal
      · rw [Subgroup.zpowers_le, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
        exact pow_card_eq_one'
      · exact N.toSubgroup.isClosed_of_isOpen N.isOpen'
    obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime (x := (ν : A ⧸ N.toSubgroup)) (n := c)
      (hc.coprime_dvd_right (orderOf_dvd_natCard _))
    refine ⟨u * ν ^ c, ⟨mul_mem (grp_le_of_mem (pow_mem (grp_self ν) _) hu) (pow_mem (grp_self ν) c), ?_⟩, b, ?_⟩
    · show ρ (u * ν ^ c) = w
      rw [map_mul, hu2, map_pow, inv_mul_cancel_right]
    · rw [← QuotientGroup.eq, QuotientGroup.mk_pow, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).2 (hle hu),
        one_mul, QuotientGroup.mk_pow, hb]
  have hd : Directed (· ⊇ ·) K := fun N N' =>
    ⟨N ⊓ N', fun γ ⟨h1, b, hb⟩ => ⟨h1, b, hb.1⟩, fun γ ⟨h1, b, hb⟩ => ⟨h1, b, hb.2⟩⟩
  have : Nonempty (OpenNormalSubgroup A) := ⟨⟨⊤, (inferInstance : (⊤ : Subgroup A).Normal)⟩⟩
  obtain ⟨γ, hγ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hd hne
    (fun N => (hcl N).isCompact) hcl
  rw [Set.mem_iInter] at hγ
  obtain ⟨⟨h1, h2⟩, -⟩ := hγ (Classical.arbitrary _)
  refine ⟨γ, le_antisymm (grp_le_of_mem h1) (grp_le_of_mem ?_), h2⟩
  by_contra hn
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := A)
    (U := {u : A | ν * u⁻¹ ∉ Cyc γ})
    ((isClosed_procyclic₂ γ).isOpen_compl.preimage (continuous_const.mul continuous_inv)) (by simpa using hn)
  obtain ⟨-, b, hb⟩ := hγ N
  refine hN hb ?_
  rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  exact pow_mem (grp_self γ) b

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂
