import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FieldTowers.LayerExistence
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FieldTowers.Descent
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {G₀ : Subgroup (𝔾 p)}

theorem exists_layer (hS : S.IsDeep) (thin : IsThin S G₀ Set.univ) {H : Subgroup (𝔾 p)} (h0 : G₀ ≤ H) (h1 : H ≤ F.G)
    {V : Set (Place p)} (hV : V.Subsingleton) (hVH : ∀ v ∈ V, v.D ⊓ F.G ≤ H) (B : F.Lev) (k : ℕ) :
    ∃ F', Layer S k F' ∧ F'.G ≤ H ∧ (∀ g ∈ H, ∃ g' ∈ F'.G, g⁻¹ * g' ∈ pKer S) ∧ (∀ v ∈ V, v.Split F.G F'.G) ∧
      (∀ w ∈ B, w ∉ S → w.Unram F.G F'.G) ∧ ∀ w ∈ S, (∃ v ∈ V, ∃ g ∈ H, w = g • v) ∨ EffacesAtPlace F G₀ k F' w :=
  FieldTowers₂.exists_layer hS thin h0 h1 hV.finite hVH B k

theorem descends (hS : S.IsDeep) {γ : 𝔾 p → ℤ_[p]} (hγ : (fun g : F.G => γ g) ∈ S.homs ℤ_[p]) (onto : ∃ g ∈ F.G, γ g = 1)
    (hlive : S.set ⊆ nonvanishingPlaces γ F) (star : ∀ w ∈ S, ∀ g ∈ w.D ⊓ F.G, (p : ℤ_[p]) ∣ γ g)
    (thin : IsThin S G₀ {g | γ g = 0}) {k : ℕ} (hk : 0 < k) (exp : ∀ g ∈ F.G, g ^ p ^ k ∈ G₀) :
    Descends S γ G₀ k F :=
  FieldTowers₂.Axis.descends ⟨hS, hγ, hlive, fun w hw g hg => FieldTowers₂.toZMod_eq_zero.2 (star w hw g hg)⟩ onto thin hk exp

end ArtinAllFields.EisensteinLadder
