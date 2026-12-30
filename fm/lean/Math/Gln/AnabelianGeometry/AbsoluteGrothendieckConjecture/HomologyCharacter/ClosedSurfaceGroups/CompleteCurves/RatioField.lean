import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.RatioField.FixedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.ClassExtension

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F g hyp x)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers (gV)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters (fxI le_of_independent_combinations le_of_index_le additiveOn_pow)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
export _root_.AbsoluteGrothendieck.CrossedProductTowers.GA (ratFunc_map_mem_subfield_of_const_of_X)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerFormsPoints.ClassExtensionAuxiliary
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerFormsPoints.ClassExtensionAuxiliary


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

theorem mem_of_fixes_ratioField₂ (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (hI : DifferentialInjective p) (hD : DimensionStatement p) (T : Pre A)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hN : V.Normal) (hVD : V ≤ T.D) {m : X.F} (hm : m ∈ T.D)
    (hfix : ∀ z ∈ T.SplitFormRatioField V, T.a m z = z) : m ∈ V := by
  classical
  have hle : V ≤ Subgroup.zpowers m ⊔ V := le_sup_right
  have hmW : m ∈ Subgroup.zpowers m ⊔ V := Subgroup.mem_sup_left (Subgroup.mem_zpowers m)
  have hWD : Subgroup.zpowers m ⊔ V ≤ T.D := sup_le (Subgroup.zpowers_le.mpr hm) hVD
  have hW : IsOpen ((Subgroup.zpowers m ⊔ V : Subgroup X.F) : Set X.F) := Subgroup.isOpen_mono hle hV
  haveI : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have hn : V.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hn' : (V.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨w, hs, hi⟩ := hD X A V hV
  obtain ⟨w', hs', hi'⟩ := hD X A _ hW
  let i0 : Fin (gV X (Subgroup.zpowers m ⊔ V)) := ⟨0, Nat.succ_pos _⟩
  obtain ⟨g0, hg0⟩ := exists_differential_of_weightOne hG hO T hW (hs'.1 i0)
  have hne : g0 ≠ 0 := fun h0 => by
    have h1 := hI X A T _ hW _ (hs'.1 i0) (h0 ▸ hg0)
    have h2 := hi' (Pi.single i0 1) fun v hv => by
      rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), h1 v ⟨hWD hv, hv⟩, mul_zero]
    have h3 := congrFun h2 i0
    rw [Pi.single_eq_same] at h3
    exact one_ne_zero h3
  have hg1 : T.a m g0 = g0 := differential_mem_fixedField hG hO T hW (hs'.1 i0) hg0 m ⟨hm, hmW⟩
  have hg2 : g0 ∈ T.Frm V := forms_subset_of_le hG hO T hW hV hle ⟨_, hs'.1 i0, hg0⟩
  have hinv : ∀ j, m ∈ fxI V hN (w j) := fun j => by
    obtain ⟨g, hg⟩ := exists_differential_of_weightOne hG hO T hV (hs.1 j)
    refine mem_classStabiliser_of_fixes_differential hG hO hI T hV hN hVD hm (hs.1 j) hg ?_
    have h1 := hfix (g / g0) (IntermediateField.subset_adjoin _ _ ⟨g, ⟨_, hs.1 j, hg⟩, g0, hg2, rfl⟩)
    rw [← splitGeometricRingAut_apply T.toPre0 hm, map_div₀, splitGeometricRingAut_apply, splitGeometricRingAut_apply, hg1] at h1
    exact (div_left_inj' hne).mp h1
  choose c hc using fun j => hs'.2 _ (invariant_class_extends_to_zpowers_sup hN (hs.1 j) (hinv j) (hs'.1 i0))
  have hcnt := le_of_independent_combinations (V := V) w w' c (fun j v hv => by
    rw [← hc j v (hle hv), additiveOn_pow (hs.1 j).2.1 hv, inv_mul_cancel_left₀ hn']) hi
  have hg : 0 < X.g - 1 := by have := X.hyp.2.1.1; omega
  exact le_of_index_le hle hn (Nat.le_of_mul_le_mul_right (Nat.le_of_succ_le_succ hcnt) hg) hmW

theorem exists_open_finset_subset_ratioField (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) (B : Finset T.KK) :
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ b ∈ B, b ∈ T.SplitFormRatioField N := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨⊤, isOpen_univ, fun b hb => absurd hb (Finset.notMem_empty b)⟩
  | insert a B _ ih =>
    obtain ⟨N, hN, h⟩ := ih
    obtain ⟨N', hN', h'⟩ := hT a
    have ho : IsOpen ((N ⊓ N' : Subgroup X.F) : Set X.F) := hN.inter hN'
    refine ⟨N ⊓ N', ho, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ratioField_le_of_le hG hO T hN' ho inf_le_right h'
    · exact ratioField_le_of_le hG hO T hN ho inf_le_left (h b hb)

theorem exists_open_fixedField_top_subset_ratioField (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (T : Pre A) (hT : T.Tower) :
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ z ∈ T.M ⊤, z ∈ T.SplitFormRatioField N := by
  classical
  obtain ⟨B, hB⟩ := T.fin
  obtain ⟨N, hN, h⟩ := exists_open_finset_subset_ratioField hG hO T hT (insert T.x B)
  refine ⟨N, hN, fun z hz => ?_⟩
  have hr : ∀ r, algebraMap (RatFunc (Qb p)) T.KK r ∈ T.SplitFormRatioField N := fun r =>
    ratFunc_map_mem_subfield_of_const_of_X (algebraMap (RatFunc (Qb p)) T.KK) (T.SplitFormRatioField N).toSubfield
      (fun c => by rw [← IsScalarTower.algebraMap_apply]; exact (T.SplitFormRatioField N).algebraMap_mem c)
      (h _ (Finset.mem_insert_self _ _)) r
  have hsp := hB z fun e he => by
    have e1 : (e : GaloisSemidirectProduct A) = SemidirectProduct.inl (e : GaloisSemidirectProduct A).left := by
      ext
      · rfl
      · rw [he]; rfl
    have hd : SemidirectProduct.inl (e : GaloisSemidirectProduct A).left ∈ T.E := e1 ▸ e.2
    have h1 := hz (e : GaloisSemidirectProduct A).left ⟨hd, Subgroup.mem_top _⟩
    rwa [towerAction_eq_act_of_inl_mem₂ T.toPre0 hd, ← show e = ⟨_, hd⟩ from Subtype.ext e1] at h1
  clear hz
  induction hsp using Submodule.span_induction with
  | mem b hb => exact h b (Finset.mem_insert_of_mem hb)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => rw [Algebra.smul_def]; exact mul_mem (hr r) ha

theorem fixedFieldIsRatioField_of_formSpaceDimEqGenus (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (hI : DifferentialInjective p) (hD : DimensionStatement p) : FixedElementsStatement p := by
  intro X A T hT hOp
  obtain ⟨N, hN, hB⟩ := exists_open_fixedField_top_subset_ratioField hG hO T hT
  refine ⟨T.D ⊓ N, IsOpen.inter hOp hN, inf_le_left, fun V hV hn hle z => ⟨fun hz => ?_, mem_fixedField_of_mem_ratioField hG hO T hV z⟩⟩
  have hg := hG X A T.toPre0 ⊤ isOpen_univ
  haveI := hg.2.1
  let L : IntermediateField (T.M ⊤) T.KK := (T.SplitFormRatioField V).toSubfield.toIntermediateField fun a =>
    ratioField_le_of_le hG hO T hN hV (hle.trans inf_le_right) (hB a a.2)
  have h1 : z ∈ IntermediateField.fixedField L.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro γ hγ
    obtain ⟨d, ⟨hd, hγd⟩, -⟩ := hg.2.2.1 γ
    rw [hγd]
    refine hz d ⟨hd.1, mem_of_fixes_ratioField₂ hG hO hI hD T hV hn (hle.trans inf_le_left) hd.1 fun y hy => ?_⟩
    rw [← hγd]
    exact (IntermediateField.mem_fixingSubgroup_iff L γ).mp hγ y hy
  rw [InfiniteGalois.fixedField_fixingSubgroup] at h1
  exact h1

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
