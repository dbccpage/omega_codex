import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.CircleWithSection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.NodalTheorems.InertiaSecondHomologyCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Statement

namespace AbsoluteGrothendieck.WeakMarkings.VertexStabilisers
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection
open AbsoluteGrothendieck.CharacterOnH2FromWeights (HypW)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g : ℕ}
  {a b : Fin g → (⊤ : Subgroup π.ker)}

theorem exists_continuous_character_on_H2 (H : HypW p π a b) (u : E → ℤ_[p]ˣ) (hu : ∀ e : E, ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) (u e)) :
    ∃ c : Γ →* ℤ_[p]ˣ, (Continuous fun σ : Γ => ((c σ : ℤ_[p]ˣ) : ℤ_[p])) ∧ ∀ e : E, c (π e) = u e := by
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p H.2.1
  have hM := H.2.2.2.2.1
  have hs := H.2.2.1
  have hmul : ∀ x y : E, u (x * y) = u x * u y := fun x y => Units.ext (sh_uniq hM (hu (x * y)) (by
    rw [map_mul]
    exact sh_comp (ProfiniteSurfaceGroupLocal.TowerChain.as_cont p π x) (hu x) (hu y)))
  have heq : ∀ x y : E, π x = π y → u x = u y := fun x y h =>
    Units.ext (sh_uniq hM (CharacterOnH2FromWeights.NodalTheorems.ex_inner h (hu x)) (hu y))
  obtain ⟨l, l', hl, hl', h1⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hM
  have huc : Continuous fun x : E => (u x : ℤ_[p]) := by
    have cj : ∀ z : π.ker, Continuous fun x : E => (MulAut.conjNormal x z : π.ker) := fun z =>
      continuous_induced_rng.2 ((continuous_id.mul continuous_const).mul continuous_inv)
    have cl : Continuous l := by simpa using hl.1
    have cl' : Continuous l' := by simpa using hl'.1
    refine Continuous.congr (continuous_finsetSum Finset.univ fun i _ =>
      ((cl.comp (cj (a i))).mul (cl'.comp (cj (b i)))).sub ((cl.comp (cj (b i))).mul (cl'.comp (cj (a i)))))
      fun x => ?_
    have := hu x l l' hl hl'
    rwa [h1, mul_one] at this
  choose s hs' using hs
  have hc : ∀ e : E, u (s (π e)) = u e := fun e => heq _ _ (hs' _)
  refine ⟨MonoidHom.mk' (fun σ : Γ => u (s σ)) fun σ τ => ?_, ?_, hc⟩
  · rw [← hmul]
    exact heq _ _ (by rw [map_mul, hs', hs', hs'])
  · have hq : Topology.IsQuotientMap π := H.2.1.isClosedMap.isQuotientMap H.2.1 H.2.2.1
    refine hq.continuous_iff.2 (huc.congr fun e => ?_)
    exact congrArg Units.val (hc e).symm

end
end AbsoluteGrothendieck.WeakMarkings.VertexStabilisers
