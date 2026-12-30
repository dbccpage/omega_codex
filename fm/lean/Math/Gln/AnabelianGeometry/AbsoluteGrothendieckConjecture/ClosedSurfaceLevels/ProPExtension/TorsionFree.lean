import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.ProPResidual
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems

namespace AbsoluteGrothendieck.ClosedGroupLevels.ProPExtension
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up largest_proL_quotient_holds)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain (as_cpt)
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient (proPResidual_eq_of_pow_mem)

theorem normalizerNoPTorsion_of_invariants (hNum : QuotientGenusAndHomologyAction p) : NormalizerModResidualNoPTorsion p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA N hN s m hs h
  have := as_cpt p hA.2.1
  let μ := QuotientGroup.mk' (N.subgroupOf (nz N))
  let U : Subgroup π.ker := ((Subgroup.zpowers (μ ⟨s, hs⟩)).comap μ).map (nz N).subtype
  have hle : N ≤ U := fun a ha => ⟨⟨a, Subgroup.le_normalizer ha⟩, by
    change μ _ ∈ Subgroup.zpowers _
    rw [show μ ⟨a, Subgroup.le_normalizer ha⟩ = 1 from (QuotientGroup.eq_one_iff _).2 ha]
    exact one_mem _, rfl⟩
  have e := proPResidual_eq_of_pow_mem (p := p) hN hle m (by
    rintro _ ⟨a, ⟨i, hi⟩, rfl⟩
    refine (QuotientGroup.eq_one_iff (N := N.subgroupOf (nz N)) (a ^ p ^ m)).1 ?_
    change μ _ = 1
    rw [map_pow, ← hi, ← zpow_natCast, zpow_comm, zpow_natCast, ← map_pow,
      show μ (⟨s, hs⟩ ^ p ^ m) = 1 from (QuotientGroup.eq_one_iff _).2 (proPResidual_le₂ N h), one_zpow])
  have hU := Subgroup.isOpen_mono hle hN
  obtain ⟨⟨F1, _, _, _, _, _, _, q, l2⟩, u2⟩ := largest_proL_quotient_holds p π.ker U hU
  obtain ⟨g1, α1, β1, -, l6⟩ := (hNum π.ker g n α β x U F1 q hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2.1 hU l2).1
  have hsU : s ∈ U := ⟨⟨s, hs⟩, Subgroup.mem_zpowers _, rfl⟩
  rw [← e] at h ⊢
  refine (mem_proPResidual_iff_map_eq_one l2 ⟨s, hsU⟩).2 (by_contra fun h1 => ?_)
  obtain ⟨ε, -, e1, -, e2⟩ := (NodalSurfaceGroup.nodal_malnormality p F1 _ _ _ (u2 F1 q l2).1 l6).2.2.1 (q ⟨s, hsU⟩)
  have h2 := (mem_proPResidual_iff_map_eq_one l2 (⟨s, hsU⟩ ^ p ^ m)).1 h
  rw [map_pow, ← e1, ← map_pow, ← ofAdd_nsmul, nsmul_one, map_eq_one_iff _ (e2 h1), ofAdd_eq_one] at h2
  exact pow_ne_zero m (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.1 h2)

end
end AbsoluteGrothendieck.ClosedGroupLevels.ProPExtension
