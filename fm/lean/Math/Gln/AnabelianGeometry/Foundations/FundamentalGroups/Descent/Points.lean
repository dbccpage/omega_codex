import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.MarkedPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.RestrictionTransitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.QuotientMaps

noncomputable section

namespace PadicSections
namespace G
namespace PointMapSquares

open B FrattiniFrame LabelledGroupData DatumProjection LevelPointProjections TowerRestriction RestrictionUniqueTrans FrattiniSeriesMap LabelledPlacesSnoc RestrictionFrattini QuotientMapKernel

theorem map_sq {X Y Z W : Type} [Group X] [Group Y] [Group Z] [Group W] (f : X →* Y)
    (g : Y →* W) (f' : X →* Z) (g' : Z →* W) (hc : g.comp f = g'.comp f') (K : Subgroup X) :
    (K.map f).map g = (K.map f').map g' := by
  rw [Subgroup.map_map, Subgroup.map_map, hc]

theorem comap_sq {X Y Z W : Type} [Group X] [Group Y] [Group Z] [Group W] (f : X →* Y)
    (g : Y →* W) (f' : X →* Z) (g' : Z →* W) (hc : g.comp f = g'.comp f') (K : Subgroup W) :
    (K.comap g).comap f = (K.comap g').comap f' := by
  rw [Subgroup.comap_comap, Subgroup.comap_comap, hc]

theorem dnPt_of (h1 : RestrictionExistsSurjective) (h2 : RestrictionKernelDescription) (h3 : RestrictionMapsStabilizers) (h5 : CanonicalGeneratorsLift)
    (h6 : AuxiliaryRankStatement) (h7 : RestrictionUnique) (h8 : RestrictionCompose) : PointRestrictionIsProjection := by
  intro k L A _ _ _ _ _ l m b j n s Q _ S nuS ze P x hD hO
  obtain ⟨hk, hL, hA, hAlg, hl, hl0, -, hPinj, hoff, -, -, hze⟩ := hD
  have hR : TowerRestrictionHypotheses k L A l := ⟨hk, hL, hA, hAlg, hl, hl0⟩
  have hins : labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L) = insert x (labelledPlaces S P) :=
    labelledPlaces_snoc S P x
  have hsub : labelledPlaces S P ⊆ labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L) := by
    rw [hins]; exact Set.subset_insert _ _
  have hxn : x ∉ labelledPlaces S P := not_mem_labelledPlaces S P x hPinj hoff
  have hfin : (labelledPlaces S P).Finite := labelledPlaces_finite S P
  have hfR := res_isRes h1 l hR hsub
  obtain ⟨-, hfs⟩ := res_cont_surj h1 h7 l hR hsub
  have hF := frattiniSeries_map_res_eq h1 h7 l hR hsub (max j m)
  have hle := Subgroup.map_le_iff_le_comap.1 hF.le
  have hO' : IsOpen (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L))) l
      (max j m) : Set (towerGaloisGroup₂ k L A l (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)))) :=
    Subgroup.isOpen_mono (frattiniSeries_antitone l (by omega)) hO
  have hpi : piPt k L A l m b j S nuS ze P x = QuotientGroup.map _ _ _ hle := by
    unfold piPt; exact dif_pos hle
  have hcomp : ∀ g, piPt k L A l m b j S nuS ze P x
      (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)))
        l (max j m)) g) =
      QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m))
        ((res l (labelledPlaces S P) (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)) :
          towerGaloisGroup₂ k L A l (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)) →*
            towerGaloisGroup₂ k L A l (labelledPlaces S P)) g) := by
    intro g; rw [hpi]; rfl
  have hcomp' : (piPt k L A l m b j S nuS ze P x).comp
      (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)))
        l (max j m))) =
      (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m))).comp
        (res l (labelledPlaces S P) (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)) :
          towerGaloisGroup₂ k L A l (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)) →*
            towerGaloisGroup₂ k L A l (labelledPlaces S P)) := MonoidHom.ext hcomp
  obtain ⟨hup, hdown, hmap⟩ := h3 k L A l _ _ hR hsub _ hfR
  have hcan := h5 k L A l b _ _ x ze hR hfin hxn hins hze _ hfR
  have htr := res_trans (A := A) (S₀ := Set.range S) (S₁ := labelledPlaces S P) h1 h7 h8 l hR
    Set.subset_union_left hsub
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)) y
    obtain ⟨g', rfl⟩ := hfs g
    exact ⟨_, hcomp g'⟩
  · rw [hpi]
    refine (ker_quotientGroup_map_eq_ker_map_mk _ _ _ hF hle).trans ?_
    rw [h2 k L A l _ _ x hR hfin hxn hins _ hfR, map_mk_ker _ hO']
    unfold stabilizerNormalClosure
    congr 1
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨W, hW, hg⟩ := Set.mem_iUnion₂.1 hg
      exact Set.mem_iUnion₂.2 ⟨_, ⟨x, labAt_last S P x, W, hW, rfl⟩, ⟨g, hg, rfl⟩⟩
    · intro hy
      obtain ⟨_, ⟨V, hV, W, hW, rfl⟩, g, hg, rfl⟩ := Set.mem_iUnion₂.1 hy
      rw [labAt_last, Option.some_inj] at hV
      subst hV
      exact ⟨g, Set.mem_iUnion₂.2 ⟨W, hW, hg⟩, rfl⟩
  · intro i hi H
    have hlab := labAt_snoc_ne S P x i hi
    constructor
    · rintro ⟨V, hV, W₀, hW₀, rfl⟩
      obtain ⟨W₁, hab⟩ := hup W₀
      refine ⟨_, ⟨V, hlab.trans hV, W₁, (above_comap l W₁ W₀ hab).trans hW₀, rfl⟩, ?_⟩
      rw [← hmap W₁ W₀ hab]
      exact (map_sq _ _ _ _ hcomp' _).symm
    · rintro ⟨_, ⟨V, hV, W₁, hW₁, rfl⟩, rfl⟩
      obtain ⟨W₀, hab⟩ := hdown W₁
      refine ⟨V, hlab.symm.trans hV, W₀, (above_comap l W₁ W₀ hab).symm.trans hW₁, ?_⟩
      rw [← hmap W₁ W₀ hab]
      exact map_sq _ _ _ _ hcomp' _
  · intro i hi
    obtain rfl : i = n + s := by simpa using hi
    ext H
    constructor
    · rintro ⟨V, hV, -⟩
      rw [labAt_none] at hV
      cases hV
    · intro h; exact h.elim
  · intro i hi y
    have hlab := labAt_snoc_ne S P x i hi
    constructor
    · rintro ⟨V, hV, W₀, hW₀, ta, hta, rfl⟩
      obtain ⟨W₁, hab⟩ := hup W₀
      obtain ⟨si, hsi, rfl⟩ := (hcan W₁ W₀ hab).2 ta hta
      exact ⟨_, ⟨V, hlab.trans hV, W₁, (above_comap l W₁ W₀ hab).trans hW₀, si, hsi, rfl⟩,
        (hcomp si).symm⟩
    · rintro ⟨_, ⟨V, hV, W₁, hW₁, si, hsi, rfl⟩, rfl⟩
      obtain ⟨W₀, hab⟩ := hdown W₁
      exact ⟨V, hlab.symm.trans hV, W₀, (above_comap l W₁ W₀ hab).symm.trans hW₁, _,
        (hcan W₁ W₀ hab).1 si hsi, hcomp si⟩
  · intro i hi
    obtain rfl : i = n + s := by simpa using hi
    ext y
    constructor
    · rintro ⟨V, hV, -⟩
      rw [labAt_none] at hV
      cases hV
    · intro h; exact h.elim
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
      (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L))) l (max j m)) y
    rw [hcomp]
    have hnu : ∀ g, (nuS.comp (res l (Set.range S) (labelledPlaces S P))) ((res l (labelledPlaces S P)
        (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)) :
          towerGaloisGroup₂ k L A l (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)) →*
            towerGaloisGroup₂ k L A l (labelledPlaces S P)) g) =
        (nuS.comp (res l (Set.range S) (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)))) g := by
      intro g
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← htr, MonoidHom.comp_apply]
    dsimp only [dat]
    split_ifs with hA' hB' hB'
    · exact hnu g
    · exfalso
      refine hB' (fun g hg => ?_)
      rw [MonoidHom.mem_ker, ← hnu]
      exact hA' (hle hg)
    · exfalso
      refine hA' (fun y hy => ?_)
      rw [← hF] at hy
      obtain ⟨g, hg, rfl⟩ := hy
      rw [MonoidHom.mem_ker, hnu]
      exact hB' hg
    · rfl
  · intro H
    have key : (H.comap (piPt k L A l m b j S nuS ze P x)).comap
        (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)))
          l (max j m))) =
        (H.comap (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)))).comap
          (res l (labelledPlaces S P) (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)) :
            towerGaloisGroup₂ k L A l (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L)) →*
              towerGaloisGroup₂ k L A l (labelledPlaces S P)) := by
      exact comap_sq _ _ _ _ hcomp' _
    refine (h6 k L A l _ _ hR hsub _ hfR
      (H.comap (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m))))).symm.trans ?_
    exact congrArg (fun K : Subgroup (towerGaloisGroup₂ k L A l (labelledPlaces S (Fin.snoc P x : Fin (s + 1) → HPlace k L))) =>
      letI : Algebra k (IntermediateField.fixedField K) :=
        ((algebraMap L (IntermediateField.fixedField K)).comp (algebraMap k L)).toAlgebra
      Nat.card (Pic0Tors k (IntermediateField.fixedField K) (ringChar k))) key.symm

end PointMapSquares
end G
end PadicSections
