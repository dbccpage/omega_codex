import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.FiniteLevelStatements

namespace PadicSections
namespace G
namespace CrossedHomLevelTransfer

section
variable {D P M M' : Type} [Group D] [Group P] [AddCommGroup M] [DistribMulAction D M]
  [AddCommGroup M'] [DistribMulAction D M']

theorem cross (π : P →* D) (φ : M →+ M') (hφ : ∀ (g : D) x, φ (g • x) = g • φ x)
    {f : P → M} (hf : IsCrossedHomThrough π f) : IsCrossedHomThrough π (fun g => φ (f g)) := by
  intro g h
  simp only [hf g h, map_add, hφ]

theorem principalAt_comp_equivariant (π : P →* D) (φ : M →+ M') (hφ : ∀ (g : D) x, φ (g • x) = g • φ x)
    {f : P → M} {x : P} (hf : IsPrincipalCrossedHomAt π f x) : IsPrincipalCrossedHomAt π (fun g => φ (f g)) x := by
  obtain ⟨m, hm⟩ := hf
  exact ⟨φ m, by simp only [hm, map_sub, hφ]⟩

theorem aug (φ : M →+ M') (hφ : ∀ (g : D) x, φ (g • x) = g • φ x) {x : M}
    (hx : x ∈ AddSubgroup.closure {x : M | ∃ g : D, ∃ m, x = g • m - m}) :
    φ x ∈ AddSubgroup.closure {x : M' | ∃ g : D, ∃ m, x = g • m - m} := by
  have hle : AddSubgroup.map φ (AddSubgroup.closure {x : M | ∃ g : D, ∃ m, x = g • m - m}) ≤
      AddSubgroup.closure {x : M' | ∃ g : D, ∃ m, x = g • m - m} := by
    rw [AddMonoidHom.map_closure]
    apply AddSubgroup.closure_mono
    rintro _ ⟨y, ⟨g, m, rfl⟩, rfl⟩
    exact ⟨g, φ m, by simp only [map_sub, hφ]⟩
  exact hle ⟨x, hx, rfl⟩

end

theorem inducedFiberSum_refl {G : Type} [Group G] {N : Subgroup G} (hN : N ≤ N) {B : Type} [AddCommGroup B]
    (φ : InducedCosetFunctions G N B) : inducedFiberSum hN φ = φ := by
  have hz : ∀ z : G ⧸ N, (QuotientGroup.mk (Quotient.out z) : G ⧸ N) = z :=
    fun z => QuotientGroup.out_eq' z
  funext y
  unfold inducedFiberSum
  rw [finsum_eq_single _ y]
  · simp only [hz, if_true]
  · intro z hzy
    simp only [hz, hzy, if_false]

end CrossedHomLevelTransfer

theorem levelCuspPrincipalOfInduced_holds : LevelCuspPrincipalOfInduced := by
  intro ι D A _ _ _ _ _ _ c L hPI hB a
  obtain ⟨N, hNn, e, hNo, hP⟩ := hPI a
  obtain ⟨N'', hN, hN''n, hN''o, hB'⟩ := @hB N hNn hNo e
  obtain ⟨b, h, B, iB, iF, u, w, he, hu, hw, ht⟩ := hP N'' hN hN''n hN''o
  refine ⟨b, h, fun f hf hc hp => ?_⟩
  have : DiscreteTopology (L.X b) := ⟨rfl⟩
  obtain ⟨M, hM⟩ := @hB' B iB iF he (fun g => u (f g)) (continuous_of_discreteTopology.comp hf)
    (CrossedHomLevelTransfer.cross _ u hu hc) (fun i => CrossedHomLevelTransfer.principalAt_comp_equivariant _ u hu (hp i))
  exact ⟨w M, fun g => by
    have hg := hM g
    simp only at hg ⊢
    rw [ht, hg, map_sub, hw]⟩

theorem levelAugmentationOfInduced_holds : LevelAugmentationOfInduced := by
  intro ι D P A _ _ _ _ _ _ _ _ _ π de cp L _ hPI hB
  constructor
  · intro a
    obtain ⟨N, hNn, e, hNo, hP⟩ := hPI a
    obtain ⟨b, h, B, iB, iF, u, w, -, hu, hw, ht⟩ := hP N le_rfl hNn hNo
    refine ⟨b, h, fun f hf hc hp => ?_⟩
    have : DiscreteTopology (L.X b) := ⟨rfl⟩
    have hx := (@hB N hNn hNo B iB iF (u (f de))).1
      ⟨fun g => u (f g), continuous_of_discreteTopology.comp hf, CrossedHomLevelTransfer.cross π u hu hc,
        fun i => CrossedHomLevelTransfer.principalAt_comp_equivariant π u hu (hp i), rfl⟩
    rw [ht, CrossedHomLevelTransfer.inducedFiberSum_refl]
    exact CrossedHomLevelTransfer.aug w hw hx
  · intro a
    obtain ⟨N, hNn, e, hNo, hP⟩ := hPI a
    obtain ⟨b, h, B, iB, iF, u, w, -, hu, hw, ht⟩ := hP N le_rfl hNn hNo
    refine ⟨b, h, fun x hx => ?_⟩
    obtain ⟨f, hf, hc, hp, hde⟩ := (@hB N hNn hNo B iB iF (u x)).2 (CrossedHomLevelTransfer.aug u hu hx)
    refine ⟨fun g => w (f g), continuous_of_discreteTopology.comp hf, CrossedHomLevelTransfer.cross π w hw hc,
      fun i => CrossedHomLevelTransfer.principalAt_comp_equivariant π w hw (hp i), ?_⟩
    show w (f de) = _
    rw [ht, CrossedHomLevelTransfer.inducedFiberSum_refl, hde]

theorem levelCuspRealizationOfInduced_holds : LevelCuspRealizationOfInduced := by
  intro ι D P A _ _ _ _ _ _ _ _ _ π cp L _ hPI hB a
  obtain ⟨N, hNn, e, hNo, hP⟩ := hPI a
  obtain ⟨b, h, B, iB, iF, u, w, -, hu, hw, ht⟩ := hP N le_rfl hNn hNo
  refine ⟨b, h, fun y => ?_⟩
  obtain ⟨f, hf, hc, hp⟩ := @hB N hNn hNo B iB iF (fun i => u (y i))
  refine ⟨fun g => w (f g), continuous_of_discreteTopology.comp hf, CrossedHomLevelTransfer.cross π w hw hc,
    fun i => ?_⟩
  obtain ⟨m, hm⟩ := hp i
  refine ⟨w m, ?_⟩
  show w (f (cp i)) - L.t a b h (y i) = _
  rw [ht, CrossedHomLevelTransfer.inducedFiberSum_refl, ← map_sub, hm, map_sub, hw]

end G
end PadicSections
