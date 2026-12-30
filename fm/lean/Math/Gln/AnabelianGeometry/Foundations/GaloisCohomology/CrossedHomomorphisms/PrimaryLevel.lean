import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.PrimaryLevelStatements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.FiniteLevel

namespace PadicSections
namespace G

theorem primaryLevelCuspPrincipal_holds : PrimaryLevelCuspPrincipal := by
  intro l ι D A _ _ _ _ _ _ c L hPI hB a
  obtain ⟨N, hNn, k, hNo, hP⟩ := hPI a
  obtain ⟨N'', hN, hN''n, hN''o, hB'⟩ := @hB N hNn hNo k
  obtain ⟨b, h, B, iB, iF, u, w, he, hu, hw, ht⟩ := hP N'' hN hN''n hN''o
  refine ⟨b, h, fun f hf hc hp => ?_⟩
  have : DiscreteTopology (L.X b) := ⟨rfl⟩
  obtain ⟨M, hM⟩ := @hB' B iB iF he (fun g => u (f g)) (continuous_of_discreteTopology.comp hf)
    (CrossedHomLevelTransfer.cross _ u hu hc) (fun i => CrossedHomLevelTransfer.principalAt_comp_equivariant _ u hu (hp i))
  exact ⟨w M, fun g => by
    have hg := hM g
    simp only at hg ⊢
    rw [ht, hg, map_sub, hw]⟩

theorem primaryLevelAugmentation_holds : PrimaryLevelAugmentation := by
  intro l ι D P A _ _ _ _ _ _ _ _ _ π de cp L _ hPI hB
  constructor
  · intro a
    obtain ⟨N, hNn, k, hNo, hP⟩ := hPI a
    obtain ⟨b, h, B, iB, iF, u, w, he, hu, hw, ht⟩ := hP N le_rfl hNn hNo
    refine ⟨b, h, fun f hf hc hp => ?_⟩
    have : DiscreteTopology (L.X b) := ⟨rfl⟩
    have hx := (@hB N hNn hNo k B iB iF he (u (f de))).1
      ⟨fun g => u (f g), continuous_of_discreteTopology.comp hf, CrossedHomLevelTransfer.cross π u hu hc,
        fun i => CrossedHomLevelTransfer.principalAt_comp_equivariant π u hu (hp i), rfl⟩
    rw [ht, CrossedHomLevelTransfer.inducedFiberSum_refl]
    exact CrossedHomLevelTransfer.aug w hw hx
  · intro a
    obtain ⟨N, hNn, k, hNo, hP⟩ := hPI a
    obtain ⟨b, h, B, iB, iF, u, w, he, hu, hw, ht⟩ := hP N le_rfl hNn hNo
    refine ⟨b, h, fun x hx => ?_⟩
    obtain ⟨f, hf, hc, hp, hde⟩ := (@hB N hNn hNo k B iB iF he (u x)).2 (CrossedHomLevelTransfer.aug u hu hx)
    refine ⟨fun g => w (f g), continuous_of_discreteTopology.comp hf, CrossedHomLevelTransfer.cross π w hw hc,
      fun i => CrossedHomLevelTransfer.principalAt_comp_equivariant π w hw (hp i), ?_⟩
    show w (f de) = _
    rw [ht, CrossedHomLevelTransfer.inducedFiberSum_refl, hde]

theorem primaryLevelCuspRealization_holds : PrimaryLevelCuspRealization := by
  intro l ι D P A _ _ _ _ _ _ _ _ _ π cp L _ hPI hB a
  obtain ⟨N, hNn, k, hNo, hP⟩ := hPI a
  obtain ⟨b, h, B, iB, iF, u, w, he, hu, hw, ht⟩ := hP N le_rfl hNn hNo
  refine ⟨b, h, fun y => ?_⟩
  obtain ⟨f, hf, hc, hp⟩ := @hB N hNn hNo k B iB iF he (fun i => u (y i))
  refine ⟨fun g => w (f g), continuous_of_discreteTopology.comp hf, CrossedHomLevelTransfer.cross π w hw hc,
    fun i => ?_⟩
  obtain ⟨m, hm⟩ := hp i
  refine ⟨w m, ?_⟩
  show w (f (cp i)) - L.t a b h (y i) = _
  rw [ht, CrossedHomLevelTransfer.inducedFiberSum_refl, ← map_sub, hm, map_sub, hw]

end G
end PadicSections
