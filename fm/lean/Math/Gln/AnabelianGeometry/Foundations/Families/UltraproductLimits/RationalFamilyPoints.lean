import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.RationalFamily
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlaceOfPointInjective
import Gln.AnabelianGeometry.Foundations.Curves.SmallPoints.Existence

noncomputable section

namespace PadicSections
namespace G
namespace FamilyPointExtension

open B FrattiniFrame HR ProjectiveLineFamily PointPlaceInjectivity

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

theorem ptEx {k' : Type} [Field k'] (x : Option k') : ∃ V : HPlace k' (RatFunc k'), OverPt x V :=
  exists_place_over_point k' x

theorem memIffMemPlaces_holds (F : MarkedFamilyData p l n π) : MemIffMemPlaces F := by
  intro c _ u
  exact ⟨fun h => h.1, fun h => ⟨h, fun i => ptEx _⟩⟩

theorem cst_of {r m b : ℕ} {Fm : PlaceCalculusFamily K} {x : PlaceDegreeTuple K r} (hx : x ∈ Dat Fm p r m b) (j : Fin r) :
    x.2.2 j ∈ kF (K := K) p := by
  obtain ⟨-, ⟨g, -, hg⟩, -, hy⟩ := hx
  exact Subfield.subset_closure ⟨x.2.1, hg.1, (hy j).1⟩

theorem isObjectPoint_of (F : MarkedFamilyData p l n π) : DatumPointsAreObjects F := by
  intro c hF r m b x hx
  obtain ⟨hn, -, hu, -⟩ := hF
  have hmem : Mem F x.1 := ⟨hx.1, fun i => ptEx _⟩
  have hcst := cst_of hx
  have hpl : ∀ j, ∃ V : HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)),
      OverPt (some ⟨x.2.2 j, hcst j⟩) V := fun j => ptEx _
  refine ⟨hmem, hcst, hpl, ?_, ?_⟩
  · refine placeOverPoint_inj (a := fun j => (some ⟨x.2.2 j, hcst j⟩ : Option (kF (K := K) p))) ?_ hpl
    intro i j h
    exact hx.2.2.1 (congrArg Subtype.val (Option.some_injective _ h))
  · intro j i h
    have h2 : OverPt (F.aK x.1 i) (placeOverPoint _ (hpl j)) := by
      rw [h]; exact placeOverPoint_over _ _
    have he := overPt_unique (placeOverPoint_over _ (hpl j)) h2
    obtain ⟨ha, -⟩ := hu x.1 hx.1
    apply (hx.2.2.2 j).2
    refine ⟨Fin.cast hn.symm i, ?_⟩
    rw [ha i, ← he]
    rfl

theorem family_object_extension (F : MarkedFamilyData p l n π) (m b : ℕ) : SnocIsExtension F m b := by
  intro r x y h h'
  refine ⟨rfl, rfl, fun (a : Fin r) => ?_⟩
  show placeOverPoint _ _ = placeOverPoint _ _
  refine placeOverPoint_congr (Option.some_inj.2 (Subtype.ext ?_)) _ _
  show Fin.snoc (α := fun _ => HE.Cl K) x.2.2 y (Fin.castSucc a) = x.2.2 a
  simp

theorem extInj (F : MarkedFamilyData p l n π) : SnocObjectInjective F := by
  intro m b r x y y' h h' hob
  let g : MarkedFamilyMember (GenusZeroFamily F m b) → Option (HPlace (kF (K := K) p) (RatFunc (kF (K := K) p))) :=
    fun o => if hs : o.s = r + 1 then some (o.P (Fin.cast hs.symm (Fin.last r))) else none
  have hg := congrArg g hob
  simp only [g, ob, dif_pos, Fin.cast_eq_self] at hg
  have h2 : OverPt (some (⟨Fin.snoc (α := fun _ => HE.Cl K) x.2.2 y' (Fin.last r), (show Fin.snoc (α := fun _ => HE.Cl K) x.2.2 y' (Fin.last r) ∈ kF (K := K) p from h'.cst (Fin.last r))⟩ : kF (K := K) p))
      (placeOverPoint _ (h.pl (Fin.last r))) := by
    have h3 := placeOverPoint_over _ (h'.pl (Fin.last r))
    have hg' := Option.some_inj.1 hg
    erw [← hg'] at h3
    exact h3
  have he := overPt_unique (placeOverPoint_over _ (h.pl (Fin.last r))) h2
  simpa using he

end FamilyPointExtension
end G
end PadicSections
