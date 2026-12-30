import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FrattiniQuotient

noncomputable section

namespace PadicSections
namespace G
namespace LevelMapProjection

open B FrattiniFrame LabelledGroupData DatumProjection LevelPointProjections FrattiniSeriesMap FrattiniQuotient

theorem map_comp_eq {X Y Z : Type} [Group X] [Group Y] [Group Z] (f : X →* Y) (g : Y →* Z)
    (h : X →* Z) (hc : g.comp f = h) (K : Subgroup X) : K.map h = (K.map f).map g := by
  rw [Subgroup.map_map, hc]

theorem comap_comp_eq {X Y Z : Type} [Group X] [Group Y] [Group Z] (f : X →* Y) (g : Y →* Z)
    (h : X →* Z) (hc : g.comp f = h) (K : Subgroup Z) : (K.comap g).comap f = K.comap h := by
  rw [Subgroup.comap_comap, hc]

theorem dite_hom_apply {X Y : Type} [Group X] [Group Y] {p : Prop} {d : Decidable p}
    (f : p → X →* Y) (hp : p) (x : X) : (@dite _ p d f (fun _ => 1)) x = f hp x := by
  rw [dif_pos hp]

theorem dnLev_holds : LevelMapIsProjection := by
  intro k L A _ _ _ _ _ l m b j n s Q _ S nuS ze P hD hO
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hker, -⟩ := hD
  have hle : frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max (j + 1) m) ≤
      frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m) := frattiniSeries_antitone l (by omega)
  have hO1 : IsOpen (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max (j + 1) m) :
      Set (towerGaloisGroup₂ k L A l (labelledPlaces S P))) := Subgroup.isOpen_mono (frattiniSeries_antitone l (by omega)) hO
  have hcomp : ∀ g : towerGaloisGroup₂ k L A l (labelledPlaces S P),
      piLev k L A l m b j S nuS ze P
        (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max (j + 1) m)) g) =
      QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)) g := by
    intro g; unfold piLev; exact dite_hom_apply _ hle _
  have hcomp' : (piLev k L A l m b j S nuS ze P).comp
      (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max (j + 1) m))) =
      QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)) := MonoidHom.ext hcomp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
      (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)) y
    exact ⟨_, hcomp g⟩
  · ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
      (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max (j + 1) m)) x
    refine MonoidHom.mem_ker.trans ?_
    rw [hcomp]
    refine (QuotientGroup.eq_one_iff (N := frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)) g).trans ?_
    change _ ↔ QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max (j + 1) m)) g ∈
      groupFrattiniSeries (towerGaloisGroup₂ k L A l (labelledPlaces S P) ⧸ frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max (j + 1) m)) l (max j m)
    rw [← groupFrattiniSeries_map_surj l _ (QuotientGroup.mk'_surjective _), ← frattiniSeries_map_quotient_mk l _ hO1,
      mem_map_mk _ _ hle]
  · intro i _ H
    constructor
    · rintro ⟨V, hV, W, hW, rfl⟩
      exact ⟨_, ⟨V, hV, W, hW, rfl⟩, map_comp_eq _ _ _ hcomp' _⟩
    · rintro ⟨_, ⟨V, hV, W, hW, rfl⟩, rfl⟩
      exact ⟨V, hV, W, hW, (map_comp_eq _ _ _ hcomp' _).symm⟩
  · intro i hi; exact absurd (Set.mem_univ i) hi
  · intro i _ y
    constructor
    · rintro ⟨V, hV, W, hW, si, hsi, rfl⟩
      exact ⟨_, ⟨V, hV, W, hW, si, hsi, rfl⟩, (hcomp si).symm⟩
    · rintro ⟨_, ⟨V, hV, W, hW, si, hsi, rfl⟩, rfl⟩
      exact ⟨V, hV, W, hW, si, hsi, hcomp si⟩
  · intro i hi; exact absurd (Set.mem_univ i) hi
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
      (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max (j + 1) m)) x
    rw [hcomp]
    have hφ : groupFrattiniSeries (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m) ≤
        (nuS.comp (res l (Set.range S) (labelledPlaces S P))).ker := by
      intro y hy
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, hker]
      exact frattiniSeries_antitone l (le_max_right j m) (groupFrattiniSeries_le_frattiniSeries l _
        (groupFrattiniSeries_map_le l (res l (Set.range S) (labelledPlaces S P)) _ ⟨y, hy, rfl⟩))
    dsimp only [dat]
    split_ifs with h0 h1 h1
    · rfl
    · exact absurd (hle.trans h0) h1
    · exact absurd (nu_key l (max j m) _ hO1 _ hφ h1) h0
    · rfl
  · intro H
    have key : (H.comap (piLev k L A l m b j S nuS ze P)).comap
        (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max (j + 1) m))) =
        H.comap (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m))) :=
      comap_comp_eq _ _ _ hcomp' _
    exact congrArg (fun K : Subgroup (towerGaloisGroup₂ k L A l (labelledPlaces S P)) =>
      letI : Algebra k (IntermediateField.fixedField K) :=
        ((algebraMap L (IntermediateField.fixedField K)).comp (algebraMap k L)).toAlgebra
      Nat.card (Pic0Tors k (IntermediateField.fixedField K) (ringChar k))) key.symm

end LevelMapProjection
end G
end PadicSections
