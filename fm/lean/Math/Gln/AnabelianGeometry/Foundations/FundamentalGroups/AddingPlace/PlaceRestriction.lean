import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.ExtendedFrobeniusAction

noncomputable section

namespace PadicSections
namespace G

open B

theorem map_topologicalClosure_continuousMulEquiv₂ {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] (f : G ≃ₜ* G') (H : Subgroup G) :
    H.topologicalClosure.map f.toMulEquiv.toMonoidHom =
      (H.map f.toMulEquiv.toMonoidHom).topologicalClosure := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe,
    Subgroup.coe_map]
  exact f.toHomeomorph.image_closure _

theorem map_topologicalClosure_zpowers₂ {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] (f : G ≃ₜ* G') (a : G) :
    (Subgroup.zpowers a).topologicalClosure.map f.toMulEquiv.toMonoidHom =
      (Subgroup.zpowers (f a)).topologicalClosure := by
  rw [map_topologicalClosure_continuousMulEquiv₂, MonoidHom.map_zpowers]; rfl

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def restrictPlaceIntermediate {E E' : IntermediateField L A} [Algebra.IsAlgebraic L A] (hle : E ≤ E')
    (W : ValuationSubring E') (hne : W ≠ ⊤)
    (hk : ∀ c : k, algebraMap L E' (algebraMap k L c) ∈ W) :
    {V : ValuationSubring E // V ≠ ⊤ ∧ ∀ c : k, algebraMap L E (algebraMap k L c) ∈ V} :=
  ⟨W.comap (IntermediateField.inclusion hle).toRingHom, fun h => hne (by
    ext a
    refine ⟨fun _ => ValuationSubring.mem_top a, fun _ => mem_valuationSubring_of_isAlgebraic₂ (L := L) W (fun y => ?_) a⟩
    have : algebraMap L E y ∈ W.comap (IntermediateField.inclusion hle).toRingHom :=
      h ▸ ValuationSubring.mem_top _
    have e : (IntermediateField.inclusion hle).toRingHom (algebraMap L E y) = algebraMap L E' y :=
      incl_alg_gen hle y
    rw [ValuationSubring.mem_comap, e] at this
    exact this), fun c => by
    show IntermediateField.inclusion hle (algebraMap L E (algebraMap k L c)) ∈ W
    rw [incl_alg_gen]; exact hk c⟩

def restrictPlaceInsert [Algebra.IsAlgebraic L A] {S : Set (HPlace k L)} {x : HPlace k L}
    (hle : twT k L A l S ≤ twT k L A l (insert x S)) (W : towerPlace k L A l (insert x S)) :
    towerPlace k L A l S :=
  ⟨W.1.comap (IntermediateField.inclusion hle).toRingHom, (restrictPlaceIntermediate hle W.1 W.2.1 W.2.2).2⟩

theorem restrictPlaceInsert_mem [Algebra.IsAlgebraic L A] {S : Set (HPlace k L)} {x : HPlace k L}
    (hle : twT k L A l S ≤ twT k L A l (insert x S)) (W : towerPlace k L A l (insert x S))
    (y : twT k L A l S) : y ∈ (restrictPlaceInsert hle W).1 ↔ IntermediateField.inclusion hle y ∈ W.1 :=
  ValuationSubring.mem_comap

theorem restrictPlaceInsert_below [Algebra.IsAlgebraic L A] {S : Set (HPlace k L)} {x : HPlace k L}
    (hle : twT k L A l S ≤ twT k L A l (insert x S)) (W : towerPlace k L A l (insert x S)) :
    (restrictPlaceInsert hle W).1.comap (algebraMap L _) = W.1.comap (algebraMap L _) := by
  ext y
  rw [ValuationSubring.mem_comap, restrictPlaceInsert_mem, incl_alg_gen]
  rfl

end

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem generatorClosedSubgroup_map (D : SdDatum l) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (e : D.E ≃ₜ* G) (o : Option (Fin D.r)) :
    (generatorClosedSubgroup D o).map e.toMulEquiv.toMonoidHom = (Subgroup.zpowers (e (sdGen D o))).topologicalClosure :=
  map_topologicalClosure_zpowers₂ e _

theorem generatorClosedSubgroup_map_mk_eq_twStab [Algebra.IsAlgebraic L A] (hSO : InertiaRestrictionSurjective) (hB : twBase k L A l)
    {S : Set (HPlace k L)} {x : HPlace k L} (hle : twT k L A l S ≤ twT k L A l (insert x S))
    (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S)
    (hcomp : ∀ (g : D.E) (y : twT k L A l S) (y' : twT k L A l (insert x S)), (y' : A) = (y : A) →
      ((eb (g : DatumQuotientGroup D) y : twT k L A l S) : A) = ((e g y' : twT k L A l (insert x S)) : A))
    (o : Option (Fin D.r)) (P : towerPlace k L A l (insert x S))
    (hP : twStab P = (Subgroup.zpowers (e (sdGen D o))).topologicalClosure) :
    ((generatorClosedSubgroup D o).map (QuotientGroup.mk' (sdJ D))).map eb.toMulEquiv.toMonoidHom =
      twStab (restrictPlaceInsert hle P) := by
  have hZ : (generatorClosedSubgroup D o).map e.toMulEquiv.toMonoidHom = twStab P := by rw [hP]; exact generatorClosedSubgroup_map D e o
  have hei := e_incl hle (fun u => e u) (fun u => eb (u : DatumQuotientGroup D)) hcomp
  ext u
  constructor
  · rintro ⟨v, ⟨g, hg, rfl⟩, rfl⟩
    have hgP : e g ∈ twStab P := hZ ▸ Subgroup.mem_map_of_mem _ hg
    intro a
    show eb (g : DatumQuotientGroup D) a ∈ (restrictPlaceInsert hle P).1 ↔ a ∈ (restrictPlaceInsert hle P).1
    rw [restrictPlaceInsert_mem, restrictPlaceInsert_mem, ← hei g a]
    exact hgP _
  · intro hu
    obtain ⟨g', hg', hag⟩ := hSO k L A l S (insert x S) hB (Set.subset_insert x S)
      (restrictPlaceInsert hle P) P (fun y y' hy => by
        rw [show y' = IntermediateField.inclusion hle y from
          Subtype.ext (hy.trans (intermediateField_coe_inclusion hle y).symm), restrictPlaceInsert_mem]) u hu
    rw [← hZ] at hg'
    obtain ⟨g, hg, rfl⟩ := hg'
    refine ⟨(g : DatumQuotientGroup D), ⟨g, hg, rfl⟩, ?_⟩
    ext a
    show ((eb (g : DatumQuotientGroup D) a : twT k L A l S) : A) = (u a : A)
    rw [hcomp g a (IntermediateField.inclusion hle a) (intermediateField_coe_inclusion hle a)]
    exact hag a _ (intermediateField_coe_inclusion hle a)

end

end G
end PadicSections

end
