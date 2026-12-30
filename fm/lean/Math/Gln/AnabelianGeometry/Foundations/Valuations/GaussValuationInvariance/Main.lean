import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuationInvariance.Lemmas

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem gaussRing_preserved_of_rankOneOverPlace (hSO : RankOneOverPlace) : GaussRingPreserved := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB _ _ _ _ S z _ _ O _ G io _ hOz R si ta hsi hta hL _ m
  obtain ⟨hk0, hfun, hAc, halg, hk, hli, hgen⟩ := hB
  obtain ⟨-, -, hsurj⟩ := hSO k L A hk0 hfun hAc halg O z hOz
  have hres : ∀ u : A, u ∈ O → ∃ c : k, O.valuation (u - algebraMap k A c) < 1 := by
    intro u hu
    obtain ⟨c, hc, hce⟩ := hsurj (IsLocalRing.residue O ⟨u, hu⟩)
    refine ⟨c, ?_⟩
    have h1 : IsLocalRing.residue O (⟨u, hu⟩ - ⟨_, hc⟩) = 0 := by rw [map_sub, hce, sub_self]
    have h2 := (O.valuation_lt_one_iff _).1 ((IsLocalRing.residue_eq_zero_iff _).1 h1)
    simpa using h2
  have key := gauss_valuation_invariance_key O G.A R.B R.comap_eq R.r R.r_ker R.r_L G.int_iff hk hres
    (fun n b hb => hli (Fin n) b hb) hgen si hsi ta hta hL
  let B' : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)) := R.B.comap ta.toRingHom
  have hB' : B'.comap (algebraMap F _) = G.A := by
    ext x
    exact key x
  have h := SetLike.ext_iff.1 (R.uniq B' hB') m
  exact h

end G
end PadicSections
