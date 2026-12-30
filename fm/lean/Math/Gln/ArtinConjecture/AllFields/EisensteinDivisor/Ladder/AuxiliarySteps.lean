import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TowerDefs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicSteps.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicSteps.LocalClasses
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicSteps.Torsion
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicSteps.CupProductVanishing
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicSteps.Extension
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' F'' : Fld E} {w : Place p}

structure IsLocClass (F : Fld E) (w : Place p) (η : 𝔾 p → ZMod p) : Prop where
  map_mul : ∀ g ∈ w.D ⊓ F.G, ∀ h ∈ w.D ⊓ F.G, η (g * h) = η g + η h
  torsion : ∀ g ∈ w.D ⊓ F.G, IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) → η g = 0
  witness : w ∈ pPlaces p → ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ η g = 0

theorem exists_aux (S : F.Lev) (η : F.Prime → 𝔾 p → ZMod p) (hη : ∀ v ∈ S.primes, IsLocClass F v.place (η v))
    {𝒮 : Set F.Prime} (h𝒮 : IsFrobeniusDense 𝒮) :
    ∃ u ∈ 𝒮, Fresh u S ∧ ∃ F' ψ, F.IsStep F' ψ ∧ ψ ∈ (S.add u.place).homs (ZMod p) ∧ ¬ u.place.Unram F.G F'.G ∧
      (∀ v ∈ S.primes, ∀ g ∈ Dec v, ψ g = η v g) ∧
      ∀ c ∈ S.homs (ZMod p), (∀ v ∈ S.primes, ∀ g ∈ Dec v, c g = 0) → ∀ g ∈ Dec u, c g = 0 :=
  ArtinAllFieldsProofs.CyclicStepsUnramified.exists_aux_of S η (fun v hv => (hη v hv).map_mul) (fun v hv => (hη v hv).torsion)
    (fun v hv => (hη v hv).witness) h𝒮

theorem exists_step {S : F.Lev} (hS : S.IsDeep) {ψ : F.G → ZMod p} (hψ : ψ ∈ S.homs (ZMod p)) (h0 : ψ ≠ 0)
    (h : ∀ v : F.Prime, Wild v → ∃ η, IsLocClass F v.place η ∧ ∀ g ∈ Dec v, ψ g = η g) : ∃ F', F.IsStep F' ψ :=
  ArtinAllFieldsProofs.CyclicStepsUnramified.exists_step_of hψ h0 (fun w hw => (hS w hw).imp_right Or.inl) fun v hv =>
    let ⟨η, hη, e⟩ := h v hv
    ⟨η, hη.torsion, hη.witness hv, e⟩

theorem exists_lift_of_ram {S : F.Lev} {ψ} (h : F.IsStep F' ψ) (hw : w ∉ S) (hr : ¬ w.Unram F.G F'.G) {g} (hg : g ∈ F.G) :
    ∃ g' ∈ F'.G, g⁻¹ * g' ∈ pKer S := ArtinAllFieldsProofs.CyclicStepsUnramified.lift_of_ram h hw hr hg

theorem exists_ramified_class (hw : w.IsDeep F.G) : ∃ η, IsLocClass F w η ∧ ∃ g ∈ w.I ⊓ F.G, η g ≠ 0 :=
  let ⟨η, a, b, np, c⟩ := ArtinAllFieldsProofs.CyclicStepsUnramified.ramified_class hw
  ⟨η, ⟨a, b, fun h => absurd h np⟩, c⟩

theorem exists_wild_class (hw : w ∈ pPlaces p) {g : F.G} (hg : ↑g ∈ w.D) (hσ : F.σ g ≠ 0) :
    ∃ η, IsLocClass F w η ∧ η g = 0 ∧ ∃ h ∈ w.D ⊓ F.G, η h ≠ 0 :=
  let ⟨η, a, b, z, c⟩ := ArtinAllFieldsProofs.CyclicStepsUnramified.wild_class hw hg hσ
  ⟨η, ⟨a, b, fun _ => ⟨g, hg, hσ, z⟩⟩, z, c⟩

theorem class_torsion_of_not_split {ψ} (h : F.IsStep F' ψ) (hw : w ∈ pPlaces p) (ns : ¬ w.Split F.G F'.G)
    {η : 𝔾 p → ZMod p} (mul : ∀ g ∈ w.D ⊓ F.G, ∀ h ∈ w.D ⊓ F.G, η (g * h) = η g + η h)
    (cont : ContinuousOn η (w.D ⊓ F.G : Subgroup (𝔾 p))) (le : F'' ≤ F') {g} (hg : g ∈ w.D ⊓ F''.G)
    (ht : IsOfFinOrder (cl (w.D ⊓ F''.G) Set.univ g)) : η g = 0 :=
  ArtinAllFieldsProofs.CyclicStepsUnramified.class_torsion h hw ns mul cont le hg ht

theorem exists_corner {S : F.Lev} (hF : F.F1) (hS : S.L1) {ψ c : F.G → ZMod p} (hψ : ψ ∈ S.homs (ZMod p))
    (hc : c ∈ S.homs (ZMod p))
    (h : ∀ w ∈ S, (∀ g : F.G, ↑g ∈ w.D → c g = 0) ∨ ∀ g : F.G, ↑g ∈ w.I → ψ g = 0 ∧ c g = 0) :
    ∃ l : F.G → ZMod p, Continuous l ∧ (∀ g ∈ inertiaOff F.G S.set, l g = 0) ∧
      ∀ g h, l (g * h) = l g + l h + ψ g * c h := ArtinAllFieldsProofs.CyclicStepsUnramified.corner hF hS hψ hc h

end ArtinAllFields.EisensteinLadder
