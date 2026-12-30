import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CrossingAxes
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {V : F.Lev} {γ : 𝔾 p → ℤ_[p]} {f f' : 𝔾 p → ℤ}

theorem IsTestFn.mono (h : IsTestFn S f) (le : F' ≤ F) {S' : F'.Lev} (hS : S.set ⊆ S'.set) : IsTestFn S' f := CommonAxis.isTestFn_mono h le hS
theorem IsTestFn.mul (h : IsTestFn S f) (h' : IsTestFn S f') : IsTestFn S (f * f') := CommonAxis.isTestFn_mul h h'
theorem isTestFn_of_hom {η} (hη : η ∈ S.homs ℤ_[p]) (a : ZMod p → ℤ) (h : ∀ g : F.G, f g = a (BaseChange₃.bar η g)) : IsTestFn S f := CommonAxis.isTestFn_of_hom hη a h

theorem axis_iff : Axis S γ ↔ (fun g : F.G => γ g) ∈ S.homs ℤ_[p] ∧ (∃ g ∈ F.G, γ g = 1) ∧
    S.zeta ∉ BaseChange₃.arcIdeal S fun g => γ g := CommonAxis.axis_iff

theorem exists_axis (hS : S.Large) (le : S ≤ T) (hi : S.InfOrder S T) : ∃ γ, Axis S γ ∧ Axis T γ := CommonAxis.exists_axis hS le hi

theorem Axis.subset (hS : S.Full) (h : Axis S γ) : S.set ⊆ nonvanishingPlaces γ F := CommonAxis.axis_subset hS h
theorem Axis.fresh (hS : S.Full) (h : Axis S γ) : nonvanishingPlaces γ F ∈ BaseChange₃.fresh F := by
  obtain ⟨a, b, z⟩ := axis_iff.1 h
  exact MovingPairCrossing.fresh hS a b z
theorem nonvanishingPlaces_eq_and_isStable (h : (fun g : F.G => γ g) ∈ S.homs ℤ_[p]) (le : F' ≤ F) : nonvanishingPlaces γ F' = nonvanishingPlaces γ F ∧ IsStable F.G (nonvanishingPlaces γ F) :=
  MovingPairCrossing.live_eq_and_isStable h le

theorem axis_iff_of_le (h : (fun g : F.G => γ g) ∈ S.homs ℤ_[p]) (le : S ≤ T) (hl : ∀ w ∈ T, w ∉ S → w ∈ nonvanishingPlaces γ F) :
    Axis T γ ↔ Axis S γ := by
  rw [axis_iff, axis_iff]
  constructor
  · rintro ⟨-, o, z⟩
    exact ⟨h, o, fun m => z ((MovingPairCrossing.zeta_iff h o le hl).2 m)⟩
  · rintro ⟨-, o, z⟩
    exact ⟨S.homs_mono le h, o, fun m => z ((MovingPairCrossing.zeta_iff h o le hl).1 m)⟩

theorem Axis.step (h : Axis S γ) {ψ} (s : F.IsStep F' ψ) (hψ : ψ ∈ S.homs (ZMod p)) (onto : ∃ g ∈ F'.G, γ g = 1) :
    Axis (S.above s.le) γ := by
  obtain ⟨a, -, z⟩ := axis_iff.1 h
  exact axis_iff.2 ⟨MovingPairCrossing.hom_above a s.le, onto, MovingPairCrossing.zeta_step a onto z s hψ⟩

variable {Z : F.Prime → Finset F.G} (hZ : ∀ v, Wild v → (Z v).card ≤ v.place.locDeg F.G ∧ ∀ g ∈ Z v, g ∈ Dec v)
include hZ

theorem exists_level_axis (hF : F.F1) (hd : S.IsDeep) (hS : S.Full) :
    BaseChange₃.HoldsAtLargerLevel S fun T _ => ∃ γ, Axis T γ ∧ ∀ v, Wild v → ∀ g ∈ Z v, γ g = 0 := fun 𝒬 h𝒬 =>
  let ⟨T, le, new, γ, h, kill⟩ := MovingPairCrossing.exists_axis hZ hF hd hS 𝒬 h𝒬
  ⟨T, le, new, γ, axis_iff.2 h, kill⟩

theorem exists_level_transverse_axes (hF : F.F1) (hd : S.IsDeep) (hS : S.Full) {𝔭 : Ideal S.Λ} (h𝔭 : BaseChange₃.IsSimple S 𝔭) :
    BaseChange₃.HoldsAtLargerLevel S fun T h => ∃ γ V γ', IsCross S T γ Z V γ' ∧ (T.zetaMul fun g => γ g) ∉ 𝔭.comap (BaseChange₃.down h) ∧
      T.zetaMul γ' ∉ 𝔭.comap (BaseChange₃.down h) :=
  MovingPairCrossing.exists_cross hS h𝔭 Z (fun v hv => (hZ v hv).2) (fun _ _ => axis_iff) (fun _ _ => Axis.subset)
    (exists_level_axis hZ hF hd hS)

end ArtinAllFields.EisensteinLadder
