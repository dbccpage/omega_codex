import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.SurfaceGroups.ProfiniteMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CurveIsomorphisms.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.RootsOfUnityTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.GeneratorAtInfinity

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃ NuA)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfiniteInt₂ PwA ex profinitePow_conj rootsOfUnity_system_pow_unit canonicalGenerator_change_rootsOfUnity)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem unitExponents_rem_holds (p : ℕ) [Fact p.Prime] : Rem_Cut := by
  classical
  intro D _ _ _ _ _ _ g m α β z u hG
  obtain ⟨M, _, _, _, _, _, b, rfl, hb⟩ := (CurveGroupType.curveModels_holds p).2 g m
  obtain ⟨Γ, a, hΓ, ha⟩ := (CurveGroupType.curveModels_holds p).1 M m b
  let S : Finset (Place (Qb p) M) := Finset.univ.image b
  have hS : CurveGroupType.Lists b S := ⟨hb, fun V => by simp [S]⟩
  obtain ⟨B, _, _, _, _, _, _, pr, ρ, Φ, hc, -, hρ, -⟩ := CurveGroupType.arithmeticGroupExists_holds p Γ M m b S a hΓ hS ha
  have : CompactSpace pr.ker := isCompact_iff_compactSpace.1 (isClosed_eq hc continuous_const).isCompact
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ+ → Qb p, IsCompatiblePrimitiveRootSystem₃ ε := ThricePuncturedLine.exists_compatible_rootsOfUnity ℚ_[p]
  obtain ⟨a1, b1, x1, h1, -, k1⟩ := CurveGroupType.curveGroupTypeMarked_holds (Qb p) M pr.ker m b S ρ _ (CurveGroupType.SurfaceGroupStructure.as_card p) hS hρ hε
  obtain ⟨a2, b2, x2, h2, -, k2⟩ := CurveGroupType.curveGroupTypeMarked_holds (Qb p) M pr.ker m b S ρ _ (CurveGroupType.SurfaceGroupStructure.as_card p) hS hρ (rootsOfUnity_system_pow_unit hε u)
  refine exists_gens_pwA_conj h1 h2 (fun c => ?_) hG
  obtain ⟨γ1, n1, c1⟩ := k1 c
  obtain ⟨γ2, n2, c2⟩ := k2 c
  obtain ⟨s1, e1⟩ := isConj_iff.1 c1
  obtain ⟨s2, e2⟩ := isConj_iff.1 c2
  obtain ⟨f, hf⟩ := canonicalGenerator_change_rootsOfUnity hρ.1 hε (b := (u : ProfiniteInt₂)) (fun _ => rfl) n1 n2
  refine ⟨s2 * f * s1⁻¹, ?_⟩
  have := profinitePow_conj (s1 * f⁻¹) hf
  rw [← e1, ← e2]
  convert this using 1 <;> group

theorem surface_system_cusps_pow_unit : Rem_Cut := @unitExponents_rem_holds 3 ⟨Nat.prime_three⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups
