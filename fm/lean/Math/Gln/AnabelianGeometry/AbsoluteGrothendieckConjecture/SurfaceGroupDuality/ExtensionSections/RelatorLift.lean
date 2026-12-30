import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.ExtensionSections.CompactSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Duality.FormAndCone
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def characterOrbitSet {V R : Type} [Group V] [CommRing R] (ψ : V →* Rˣ) (T : Set R) : Set R :=
  (fun q : V × R => (ψ q.1 : R) * q.2) '' (Set.univ ×ˢ T)

variable {V R : Type} [Group V] [CommRing R] (ψ : V →* Rˣ) (T : Set R)

theorem isCompact_characterOrbitSet [TopologicalSpace V] [CompactSpace V] [TopologicalSpace R] [IsTopologicalRing R]
    (hψ : Continuous fun v : V => (ψ v : R)) (hT : IsCompact T) : IsCompact (characterOrbitSet ψ T) :=
  (isCompact_univ.prod hT).image ((hψ.comp continuous_fst).mul continuous_snd)

theorem S_stab (v : V) : ∀ x ∈ characterOrbitSet ψ T, (ψ v : R) * x ∈ characterOrbitSet ψ T := by
  rintro _ ⟨⟨w, r⟩, ⟨-, hr⟩, rfl⟩
  exact ⟨(v * w, r), ⟨Set.mem_univ _, hr⟩, by simp only [map_mul, Units.val_mul, mul_assoc]⟩

theorem mem_characterOrbitSet_of_mem : ∀ r ∈ T, r ∈ characterOrbitSet ψ T := fun r hr =>
  ⟨((1 : V), r), ⟨Set.mem_univ _, hr⟩, by simp⟩

theorem mul_mem_topologicalClosure_addSubgroupClosure [TopologicalSpace R] [IsTopologicalRing R] (S : Set R) (r : R)
    (hS : ∀ x ∈ S, r * x ∈ S) : ∀ a ∈ (AddSubgroup.closure S).topologicalClosure,
      r * a ∈ (AddSubgroup.closure S).topologicalClosure := by
  have h1 : AddSubgroup.closure S ≤ (AddSubgroup.closure S).comap (AddMonoidHom.mulLeft r) := by
    rw [AddSubgroup.closure_le]
    intro x hx
    exact AddSubgroup.subset_closure (hS x hx)
  have h2 : (AddSubgroup.closure S).topologicalClosure ≤
      (AddSubgroup.closure S).topologicalClosure.comap (AddMonoidHom.mulLeft r) :=
    AddSubgroup.topologicalClosure_minimal _
      (h1.trans (AddSubgroup.comap_mono (AddSubgroup.le_topologicalClosure _)))
      ((AddSubgroup.isClosed_topologicalClosure _).preimage (continuous_const_mul r))
  intro a ha
  exact h2 ha

theorem freeGroup_lift_surfaceRelator {G : Type} [Group G] {g n : ℕ} (z : Gen g n → G) :
    FreeGroup.lift z (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j) = surfaceRelator₄ z := by
  rw [map_surfaceRelator₅]
  congr 1
  funext j
  simp

theorem universalProperty_relator_of_pres [TopologicalSpace V] {g n : ℕ} (s : Gen g n → V) (hs : Pres p s) :
    AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.oneRelatorUniversal p V s (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j) := by
  intro Q _ _ hQ z hz
  rw [freeGroup_lift_surfaceRelator] at hz
  exact hs.2 Q hQ z hz

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
