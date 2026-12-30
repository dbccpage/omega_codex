import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.OverconvergenceInjectionSurjection
namespace ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {G Λ Λ₂ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G)
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  [CommRing Λ₂] [IsLocalRing Λ₂] [IsNoetherianRing Λ₂] [PComplete p Λ₂] [IsAdicComplete (IsLocalRing.maximalIdeal Λ₂) Λ₂]

theorem Edge.exists_isOver_of_finite (q : Λ →+* Λ₂) [IsLocalHom q] (fin : q.Finite) {x : E.𝔸 Λ} (h : (E.spec q x).IsOver) :
    ∃ y : E.𝔸 Λ, y.IsOver ∧ ∀ (Λ' : Type) [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ'] (f : Λ →+* Λ') [IsLocalHom f],
      RingHom.ker q ≤ RingHom.ker f → E.spec f y = E.spec f x := by
  obtain ⟨S, _, _, _, _, _, π, _, g, hπ, hg, rfl⟩ := Edge.exists_image p q
  have : IsLocalHom g := ⟨hπ.forall.2 fun a h => (IsUnit.of_map (g.comp π) a h).map π⟩
  rw [← show E.spec g (E.spec π x) = E.spec (g.comp π) x from Edge.map_map π _ _ g E.isHom_id x] at h
  obtain ⟨y, o, e⟩ := Multivectors.Germ.OverconvergenceDescent.of_surjective E π hπ (Multivectors.Germ.OverconvergenceDescent.of_injective E g fin.of_comp_finite hg h)
  refine ⟨y, o, fun _ _ _ _ _ f _ le => ?_⟩
  rw [← RingHom.sub_mem_ker_iff, E.ker_spec] at e ⊢
  exact Ideal.map_mono ((RingHom.ker_comp_of_injective π hg).ge.trans le) e

end ArtinSoluble.L
