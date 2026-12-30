import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumTopology
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumProL
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.SeparatingCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.ProLTransport

noncomputable section

namespace PadicSections
namespace G
namespace TraceFormulaFiniteLevelParts

open B

theorem galoisGroupFreeProL_holds : GaloisGroupFreeProL := by
  intro k L A _ _ _ _ _ l hl S hk hCI hF hA hAlg hlk hS hne
  have hT : twTowHyp k L A l S := ⟨hk, hCI, hF, hA, hAlg, hl.out, hlk, hS⟩
  have hfin : S.Finite := hS.1
  have : Infinite (HPlace k L) := fontaineMazurCompatibleSystem₂_places (k := k) (F := L) hF
  obtain ⟨x, hx⟩ : ∃ x, x ∈ Sᶜ := hfin.infinite_compl.nonempty
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := k) hl.out hlk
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
  obtain ⟨D, e, hr, eb, -, -, -, -, -, -, -, -, -, hRk⟩ :=
    twDatumC_final k L A l S x hT hx z hz W0 hW0 _ Wc hover huniq
  have hr0 : D.r ≠ 0 := by
    rw [hr]
    obtain ⟨V', hV'⟩ := hne
    exact Finset.card_ne_zero.2 ⟨V', hfin.mem_toFinset.2 hV'⟩
  obtain ⟨m, hm, hH⟩ := hRk.2.1
  simp only [hr0, if_false] at hH
  have : TotallyDisconnectedSpace (DatumQuotientGroup D) := quotientTotallyDisconnected_holds l D
  have hPL : CgProL l (DatumQuotientGroup D) := cgSdProL_holds D
  have hTop : CgD l (⊤ : Subgroup (DatumQuotientGroup D)) (m + 1) := by
    have := hH ⊤ isOpen_univ
    rw [Subgroup.index_top, one_mul, add_comm] at this
    exact this
  have hHd : ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) →
      CgD l H (H.index * (m + 1 - 1) + 1) := by
    intro H hO
    have := hH H hO
    rw [Nat.add_sub_cancel, add_comm]
    exact this
  obtain ⟨y, hy⟩ := exists_elements_separating_characters (hl := hl) hTop
  have hfree := freeOfSchreierCount_holds l (DatumQuotientGroup D) (m + 1) hl.out hPL (by omega) hTop hHd y hy
  exact ⟨FreeProLTransport.proL_of_continuousMulEquiv₂ eb hPL, m + 1, _, FreeProLTransport.freeOn_transp eb hfree⟩

end TraceFormulaFiniteLevelParts
end G
end PadicSections

end
