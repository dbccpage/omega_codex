import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSeparation.TrivialIntersection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.CharacterDatum
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Monotone
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces

noncomputable section

namespace PadicSections
namespace G

open B

theorem inertiaGroupsSeparated_of_character_datum (hD : TwDatumC) : InertiaGroupsSeparated := by
  intro k L A _ _ _ _ _ l S hT
  have hb := twTowHyp_twBase hT
  have hfin : S.Finite := hT.2.2.2.2.2.2.2.1
  have : IsAlgClosed k := hT.1
  have : Infinite (HPlace k L) := fontaineMazurCompatibleSystem₂_places (k := k) (F := L) hT.2.2.1
  obtain ⟨x, hx⟩ : ∃ x, x ∈ Sᶜ := hfin.infinite_compl.nonempty
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := k) hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.1
  have hSS : S ⊆ insert x S := Set.subset_insert _ _
  have hle := (towerMonotoneRestrictionOnto_holds k L A l S (insert x S) hb hSS).1
  let eS := hfin.toFinset.equivFin
  let V : Fin hfin.toFinset.card → HPlace k L := fun i => (eS.symm i).1
  have hVS : ∀ i, V i ∈ S := fun i => hfin.mem_toFinset.1 (eS.symm i).2
  choose Wc hWc using fun i => exists_towerPlace_comap_eq (A := A) (l := l) (insert x S) (V i)
  obtain ⟨W0, hW0⟩ := exists_towerPlace_comap_eq (A := A) (l := l) (insert x S) x
  have hover : ∀ i, ∃ V' ∈ S, (Wc i).1.comap (algebraMap L _) = V'.1 :=
    fun i => ⟨V i, hVS i, hWc i⟩
  have hidx : ∀ V' (hV' : V' ∈ S) i, (Wc i).1.comap (algebraMap L _) = V'.1 ↔
      i = eS ⟨V', hfin.mem_toFinset.2 hV'⟩ := by
    intro V' hV' i
    rw [hWc i, ← Equiv.symm_apply_eq]
    constructor
    · intro h; exact Subtype.ext (Subtype.ext h)
    · intro h; rw [show V i = V' from congrArg Subtype.val h]
  have huniq : ∀ V' ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V'.1 := by
    intro V' hV'
    exact ⟨_, (hidx V' hV' _).2 rfl, fun i hi => (hidx V' hV' i).1 hi⟩
  obtain ⟨D, e, hr, eb, hrest, -, -, -, hstc, -, -, -, -, hRk⟩ :=
    hD k L A l S x hT hx z hz W0 hW0 _ Wc hover huniq
  refine ptTwSep_coreC D e eb hb hSS hle hrest (fun j => Wc (Fin.cast hr j)) (fun j => ?_)
    (fun W hW => ?_) hRk
  · have := hstc (Fin.cast hr j)
    simpa using this
  · obtain ⟨V', hV', hWV⟩ := hW
    refine ⟨Fin.cast hr.symm (eS ⟨V', hfin.mem_toFinset.2 hV'⟩), ?_⟩
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    rw [hWV, (hidx V' hV' _).2 rfl]

end G
end PadicSections

end
