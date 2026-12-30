import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRanks.OneSubgroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralLayerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.PicardCounts

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem layerRanks_of_limitLayerEqGermsGeneral (hL0 : LimitLayerEqGermsGeneral (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hPA : ∀ (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, Algebra (k i) (F i)] (g' : ℤ),
      UltralimitFunFieldAE (k := k) (L := F) U g')
    (hFin : LimitDatumGroupFiniteGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    InducedPreservesRankGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J nuL hnu s P hP j e he
  haveI := hFin hyp J nuL hnu s P hP j
  haveI : Finite (Subgroup (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp) :=
    Finite.of_injective (fun H : Subgroup (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp =>
      (H : Set (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp)) SetLike.coe_injective
  have hall := Filter.eventually_all.2 (fun H' : Subgroup (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp =>
    LimitSubgroupRank.rk_one S nu ze Sf iota pl As hL0 hPA hyp J hnu.1 nuL P hP j e he H')
  filter_upwards [hall, he.1] with i h hb H
  rw [h (H.map (e i)), Subgroup.comap_map_eq_self_of_injective hb.1 H]


theorem inducedPreservesRankGeneral_of (hL0 : LimitLayerEqGermsGeneral (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hFin : LimitDatumGroupFiniteGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    InducedPreservesRankGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As :=
  layerRanks_of_limitLayerEqGermsGeneral S nu ze Sf iota pl As hL0 (fun F _ _ g' => ultralimitFunFieldAE_holds U g') hFin

end UltralimitFunctionField
end G
end PadicSections
