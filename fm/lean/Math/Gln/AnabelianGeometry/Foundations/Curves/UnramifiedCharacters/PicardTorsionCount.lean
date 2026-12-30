import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.UnramifiedKummer
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummer.PicardTorsion
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummer.CharacterUniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedCharacterCountModL

open B PicardTorsionCardinality KummerCharacterUniqueness₂

def unramifiedCharactersModL {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    (S : Set (HPlace k L)) (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Type :=
  {ch : H →* Multiplicative (ZMod l) // IsOpen (ch.ker : Set H) ∧
    ∀ (W : towerPlace k L A l S) (x : H), (x : towerGaloisGroup₂ k L A l S) ∈ twStab W → ch x = 1}

theorem lCnt (hT : TowerKummerTheory) {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) (hk : IsAlgClosed k) (hL : IsFunField k L) (hA : IsAlgClosed A)
    (hLA : Algebra.IsAlgebraic L A) (hl : l.Prime) (hlk : (l : k) ≠ 0)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    Nat.card (Pic0Tors (KummerCharacterVanishing.cst (IntermediateField.fixedField H)) (IntermediateField.fixedField H) l) =
      Nat.card (unramifiedCharactersModL S H) := by
  haveI : IsAlgClosed k := hk
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ l hl hlk
  haveI : IsGalois L (twT k L A l S) := twT_isGalois k L A l S
  have hcl : IsClosed (H : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen H hH
  have hfix : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hcl⟩
  haveI hfd : FiniteDimensional L (IntermediateField.fixedField H) := by
    refine (InfiniteGalois.isOpen_iff_finite _).1 ?_
    rw [hfix]; exact hH
  letI := layerConstantAlgebra H
  haveI : IsScalarTower k L (IntermediateField.fixedField H) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hE : IsFunField k (IntermediateField.fixedField H) := isFunField_of_finiteDimensional₅ hL
  let fk : k →+* IntermediateField.fixedField H :=
    (algebraMap L (IntermediateField.fixedField H)).comp (algebraMap k L)
  let eK : k ≃+* KummerCharacterVanishing.cst (IntermediateField.fixedField H) :=
    RingEquiv.ofBijective fk.rangeRestrictField fk.rangeRestrictField_bijective
  have hE' : IsFunField (KummerCharacterVanishing.cst (IntermediateField.fixedField H)) (IntermediateField.fixedField H) :=
    UnivA.isFunField_transfer eK (RingEquiv.refl _) (fun c => rfl) hE
  haveI hKc : IsAlgClosed (KummerCharacterVanishing.cst (IntermediateField.fixedField H)) :=
    IsAlgClosed.of_ringEquiv k _ eK
  obtain ⟨-, hu, hdv, hr, -⟩ := PadicSections.V.CBaseT_base _ _ hE'
  have hdeg := fun D hD => principalDivisorDegreeZeroAlgClosed_holds _ _ hE' D hD
  rw [pic_card hu hdeg hdv hr hKc hl.pos]

  set E := IntermediateField.fixedField H with hEdef
  obtain ⟨hi, hii, hiii, hiv, hv, -⟩ := hT k L A l S ⟨hk, hL, hA, hLA, hl, hlk⟩ z hz H hH 1
  have hKr : ∀ x, x ∈ KummerCharacterVanishing.cst E ↔ ∃ c : k, algebraMap k E c = x := fun x => RingHom.mem_fieldRange
  have memU : ∀ f : uS (KummerCharacterVanishing.cst E) E l, (f : Eˣ) ∈ twUSet k E (layerPlaces₂ H) (l ^ 1) := fun f =>
    mem_kummerUnitSet_of_dvd_divisor (KummerCharacterVanishing.cst E) hKr _ _ _ (dv _ _ f) (isDivOf_and_dvd_chosenDivisor f).1 (fun V => by rw [pow_one]; exact (isDivOf_and_dvd_chosenDivisor f).2 V)
  have hpw : twPow E (l ^ 1) = twPow E l := by rw [pow_one]
  have hch : ∀ f : uS (KummerCharacterVanishing.cst E) E l, ∃ ch : H →* Multiplicative (ZMod (l ^ 1)),
      IsOpen (ch.ker : Set H) ∧ IsLayerKummerCharacter z 1 H (((f : Eˣ) : E)) ch := fun f => hiv _ (memU f)
  choose chOf hchO hchR using hch
  let eM : Multiplicative (ZMod (l ^ 1)) ≃* Multiplicative (ZMod l) :=
    (ZMod.ringEquivCongr (pow_one l)).toAddEquiv.toMultiplicative
  have hker : ∀ ch : H →* Multiplicative (ZMod (l ^ 1)),
      ((eM.toMonoidHom.comp ch).ker : Set H) = (ch.ker : Set H) := by
    intro ch; ext x; simp [MonoidHom.mem_ker]
  have hker' : ∀ ch : H →* Multiplicative (ZMod l),
      ((eM.symm.toMonoidHom.comp ch).ker : Set H) = (ch.ker : Set H) := by
    intro ch; ext x; simp [MonoidHom.mem_ker]
  have hunr : ∀ f : uS (KummerCharacterVanishing.cst E) E l, ∀ (W : towerPlace k L A l S) (x : H),
      (x : towerGaloisGroup₂ k L A l S) ∈ twStab W → chOf f x = 1 := fun f =>
    (UnramifiedKummerCharacter.unramified_kummer_character l S hk hL hA hLA hl hlk z hz H hH _ (f : Eˣ).ne_zero
      (by rw [Units.mk0_val]; exact memU f) (chOf f) (hchR f)).2
      (fun D hD V => by rw [div_uniq hu hD (isDivOf_and_dvd_chosenDivisor f).1]; exact (isDivOf_and_dvd_chosenDivisor f).2 V)
  let Phi0 : uS (KummerCharacterVanishing.cst E) E l → unramifiedCharactersModL S H := fun f =>
    ⟨eM.toMonoidHom.comp (chOf f), by rw [hker]; exact hchO f, fun W x hx => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [hunr f W x hx, map_one]⟩
  have relu : ∀ (f : uS (KummerCharacterVanishing.cst E) E l) (ch : H →* Multiplicative (ZMod (l ^ 1))),
      IsLayerKummerCharacter z 1 H (((f : Eˣ) : E)) ch → chOf f = ch := by
    intro f ch h
    obtain ⟨y, hy⟩ := hi _ (memU f)
    exact rel_uniq z hz hl H _ (f : Eˣ).ne_zero y hy _ _ (hchR f) h
  have hmul : ∀ f g : uS (KummerCharacterVanishing.cst E) E l, chOf (f * g) = chOf f * chOf g := by
    intro f g
    apply relu
    have := hv _ (memU f) _ (memU g) _ _ (hchR f) (hchR g)
    simpa using this
  have hone : chOf 1 = 1 := relu 1 1 ((hiii _ (memU 1)).2 (by simpa using (twPow E (l ^ 1)).one_mem))
  have hpow : ∀ f : uS (KummerCharacterVanishing.cst E) E l, (f : Eˣ) ∈ twPow E l ↔ chOf f = 1 := by
    intro f
    rw [← hpw, ← hiii _ (memU f)]
    exact ⟨fun h => relu f 1 h, fun h => h ▸ hchR f⟩

  have hwd : ∀ f g : uS (KummerCharacterVanishing.cst E) E l, f⁻¹ * g ∈ (twPow E l).subgroupOf (uS (KummerCharacterVanishing.cst E) E l) →
      Phi0 f = Phi0 g := by
    intro f g h
    rw [Subgroup.mem_subgroupOf, hpow] at h
    have hg : chOf g = chOf f := by
      have e : g = f * (f⁻¹ * g) := by group
      rw [e, hmul, h, mul_one]
    exact Subtype.ext (by simp only [Phi0, hg])
  let Phi : uS (KummerCharacterVanishing.cst E) E l ⧸ (twPow E l).subgroupOf (uS (KummerCharacterVanishing.cst E) E l) → unramifiedCharactersModL S H :=
    Quotient.lift Phi0 (fun a b h => hwd a b (QuotientGroup.leftRel_apply.1 h))
  have hinj : Function.Injective Phi := by
    intro a b
    induction a using QuotientGroup.induction_on with | H f => ?_
    induction b using QuotientGroup.induction_on with | H g => ?_
    intro h
    have h1 : eM.toMonoidHom.comp (chOf f) = eM.toMonoidHom.comp (chOf g) :=
      congrArg Subtype.val h
    have h2 : chOf f = chOf g := by
      ext x
      have := DFunLike.congr_fun h1 x
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom] at this
      exact congrArg Multiplicative.toAdd (eM.injective this)
    apply QuotientGroup.eq.2
    rw [Subgroup.mem_subgroupOf, hpow]
    have hi1 : chOf f⁻¹ * chOf f = 1 := by rw [← hmul, inv_mul_cancel, hone]
    rw [hmul, ← h2, hi1]
  have hsurj : Function.Surjective Phi := by
    intro c
    obtain ⟨f, hfU, hf⟩ := hii (eM.symm.toMonoidHom.comp c.1) (by rw [hker']; exact c.2.1)
    have hdvs := (UnramifiedKummerCharacter.unramified_kummer_character l S hk hL hA hLA hl hlk z hz H hH _ f.ne_zero
      (by rw [Units.mk0_val]; exact hfU) _ hf).1 (fun W x hx => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [c.2.2 W x hx, map_one])
    obtain ⟨D, hD⟩ := hdv _ f.ne_zero
    have hmem : f ∈ uS (KummerCharacterVanishing.cst E) E l := ⟨D, hD, hdvs D hD⟩
    refine ⟨QuotientGroup.mk ⟨f, hmem⟩, ?_⟩
    have hc : chOf ⟨f, hmem⟩ = eM.symm.toMonoidHom.comp c.1 := relu ⟨f, hmem⟩ _ hf
    apply Subtype.ext
    show eM.toMonoidHom.comp (chOf ⟨f, hmem⟩) = c.1
    rw [hc]
    ext x
    simp
  exact Nat.card_congr (Equiv.ofBijective Phi ⟨hinj, hsurj⟩)

end UnramifiedCharacterCountModL
end G
end PadicSections

end
