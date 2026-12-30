import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.Defs
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.PicardTorsionCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Conjugation
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.FunctionField

noncomputable section

namespace PadicSections
namespace G

open B

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem grdOne2A0Cnt_holds : UnramifiedCharacterCount := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN gN hgen
  obtain ⟨hLf, -, -, -, hA, hLA⟩ := hC
  have hlk : (l : k₁) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff k₁ p l).1 h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 this)
  have : IsGalois L (twT k₁ L A l (Set.range S)) := twT_isGalois k₁ L A l (Set.range S)
  have hH : IsOpen (grdOneH N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) :=
    IntermediateField.fixingSubgroup_isOpen N
  have hcnt := UnramifiedCharacterCountModL.lCnt towerKummerTheory_holds l (Set.range S) inferInstance hLf hA hLA hl hlk
    (grdOneH N) hH
  have e1 : Nat.card (grdOneA0Chr l (grdOneH N)
      {x | x ∈ grdOneH N ∧ ∃ W : towerPlace k₁ L A l (Set.range S), x ∈ twStab W}) =
      Nat.card (UnramifiedCharacterCountModL.unramifiedCharactersModL (Set.range S) (grdOneH N)) :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun f => and_congr_right (fun _ =>
      ⟨fun h W x hx => h x ⟨x.2, W, hx⟩, fun h x hx => h hx.2.choose x hx.2.choose_spec⟩)))
  rw [e1, ← hcnt]
  have hEN : IntermediateField.fixedField (grdOneH N) = N := InfiniteGalois.fixedField_fixingSubgroup N
  have hfdE : FiniteDimensional L (IntermediateField.fixedField (grdOneH N)) := by rw [hEN]; exact hN
  let fk : k₁ →+* IntermediateField.fixedField (grdOneH N) :=
    (algebraMap L (IntermediateField.fixedField (grdOneH N))).comp (algebraMap k₁ L)
  let eK : k₁ ≃+* KummerCharacterVanishing.cst (IntermediateField.fixedField (grdOneH N)) :=
    RingEquiv.ofBijective fk.rangeRestrictField fk.rangeRestrictField_bijective
  have hKc : IsAlgClosed (KummerCharacterVanishing.cst (IntermediateField.fixedField (grdOneH N))) :=
    IsAlgClosed.of_ringEquiv k₁ _ eK
  have hCh : CharP (KummerCharacterVanishing.cst (IntermediateField.fixedField (grdOneH N))) p :=
    charP_of_injective_ringHom eK.injective p
  letI := (grdOneIota (k₁ := k₁) (IntermediateField.fixedField (grdOneH N))).toAlgebra
  have : IsScalarTower k₁ L (IntermediateField.fixedField (grdOneH N)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hE : IsFunField k₁ (IntermediateField.fixedField (grdOneH N)) := isFunField_of_finiteDimensional₅ hLf
  have hE' : IsFunField (KummerCharacterVanishing.cst (IntermediateField.fixedField (grdOneH N)))
      (IntermediateField.fixedField (grdOneH N)) :=
    UnivA.isFunField_transfer eK (RingEquiv.refl _) (fun c => rfl) hE
  have hgE : IsGenus (KummerCharacterVanishing.cst (IntermediateField.fixedField (grdOneH N)))
      (IntermediateField.fixedField (grdOneH N)) gN := by
    letI := (grdOneIota (k₁ := k₁) N).toAlgebra
    have hg0 : IsGenus k₁ N gN := hgen
    exact grdOne2Conj_genus eK (IntermediateField.equivOfEq hEN.symm).toRingEquiv
      (fun c => rfl) hg0
  exact (hP _ _ p l gN hKc hp hCh hl (Ne.symm hpl) hE' hgE).2

end G
end PadicSections
