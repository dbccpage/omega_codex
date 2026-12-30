import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points
namespace ArtinSoluble.R.Cube

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d}

theorem allowed_of_plenty {H : Place p → Prop} (h : D.Plenty H) : Allowed D (pPlaces p ∪ {w | H w}) where
  stable g hg w hw := hw.imp Place.smul_mem_pPlaces.2 (h.smul g hg w)
  good w a b := h.good w (a.resolve_left b)
  plenty := by
    obtain ⟨𝒜, a, b, c⟩ := h.dense
    refine ⟨𝒜, a, fun g hg => mem_closure_iff.2 fun O hO hgO => ?_,
      fun w φ h1 _ h2 h3 => .inr (c w h1.not_mem_pPlaces φ h2.mem_D h3)⟩
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (hO.preimage (f := fun x => g * x) (by fun_prop)) (by simpa)
    obtain ⟨x, h1, -, h2⟩ := b g hg N.toOpenSubgroup
    exact ⟨g * x, hN h1, h2⟩

def harmlessSet (y : D.Pt X) : Set (Place p) := pPlaces p ∪ {w | D.Harmless y w}

theorem allowed {y : D.Pt X} (hy : D.MemOpenSet y) : Allowed D (harmlessSet y) := allowed_of_plenty hy.plenty

theorem mem_layers_bot {B L : D.Layer} {Q : Finset D.Probe} :
    L ∈ layers B Q (harmlessSet (⊥ : D.Pt X)) ↔ L ≤ B ∧ L.Splits Q :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun w hw _ hg =>
    L.unram w (fun h => hw (.inl h)) (fun h => hw (.inr (Setting.harmless_bot.2 h))) ⟨hg.1, B.le_K hg.2⟩⟩⟩

end ArtinSoluble.R.Cube
