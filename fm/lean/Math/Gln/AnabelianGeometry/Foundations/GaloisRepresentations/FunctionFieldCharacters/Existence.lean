import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.Multiplicative
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.ExtendByZero
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterDifference.Statement

noncomputable section

namespace PadicSections
namespace G

open HE Polynomial

theorem exists_isMultiplicativeKummerCharacter (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (ka K : Type) [Field ka]
    [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (D : HE.Datum K)
    (hR : HE.DensityEvaluationRootConditions p l D) (hK1 : UnimodularCharacterDifference) :
    ∀ io, IsEquivariantConstantEmbedding p D io → ∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 →
      ∃ f : GK K → Cl K, IsFiniteOrderGaloisCharacter p l D io m b be f := by
  classical
  intro io hio m b hb be hbe h0
  have : Fact p.Prime := ⟨hp⟩
  have hC : CharP (Cl K) p := ExtendPartialHom.clChar ka
  have hCO : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  have hFfin := rootsField_finite p l hp hl hpl b (F := D.Om)
  have hFin : Finite (rootsField D.Om l b) := hFfin.to_subtype
  have hE := hR.2.2.1
  have hFk := rootsField_mem_constants p D l hp hl hpl b
  obtain ⟨i, -, hiS⟩ := exists_level_ring_containing_finite hE ((hFfin.insert be).insert be⁻¹) 0
  have hbi : be ∈ D.R i := hiS be (by simp)
  have hbi' : be⁻¹ ∈ D.R i := hiS be⁻¹ (by simp)
  have hFb : ∀ z ∈ rootsField D.Om l b, z ∈ D.R i := fun z hz => hiS z (by simp [hz])
  obtain ⟨om, hom⟩ := DifferenceCharacterOnCosets.inj_char (rootsField D.Om l b)
  obtain ⟨N, hN, Th, hD, hRF⟩ := hR.2.2.2.2 m b hb (X - C be) X (LinearPolyEvaluation.good _ hbe)
    (LinearPolyEvaluation.cop _ hbe h0) i (fun n => LinearPolyEvaluation.coeff_mem (D.R i) hbi n) hFb om
  have hZ : AA D (CharacterMultiplicative.CharacterEvaluationClause p l D m b i be) :=
    existsUnique_powerResidue_mem_rootsField p l hp hl hpl ka K hK D hR m b be hbe i hbi hFb
  have hAA : AA D fun u => CharacterMultiplicative.SecondRootConditionForLinearPoly p l D m b i be Th om u ∧ CharacterMultiplicative.CharacterEvaluationClause p l D m b i be u :=
    almostAll_and hRF hZ
  have hdens := fun g (hg : g ∈ GLa l D m b) =>
    CharacterMultiplicative.dens hp hR hbe h0 hbi hbi' hFb hN hD hAA hg
  let zf : GK K → (rootsField D.Om l b)ˣ := fun g =>
    if hg : g ∈ GLa l D m b then (hdens g hg).choose else 1
  have hspec : ∀ g ∈ GLa l D m b, Th g = ((om (zf g) : ℂˣ) : ℂ) := by
    intro g hg
    simp only [zf, dif_pos hg]
    exact (hdens g hg).choose_spec
  have hkey : ∀ g ∈ GLa l D m b, ∀ zu : (rootsField D.Om l b)ˣ,
      Th g = ((om zu : ℂˣ) : ℂ) → zf g = zu := by
    intro g hg zu h
    apply hom
    apply Units.ext
    rw [← hspec g hg, h]
  have hmul := CharacterMultiplicative.mult hp hR hbe h0 hbi hbi' hFb hN hD hAA
  have hone := CharacterMultiplicative.one hp hR hbe h0 hbi hbi' hFb hN hD hAA
  have iomul : ∀ x ∈ rootsField D.Om l b, ∀ y ∈ rootsField D.Om l b,
      io (x * y) = io x * io y := fun x hx y hy => (hio.2.2.2.1 x (hFk x hx) y (hFk y hy)).2
  have iopow : ∀ x ∈ rootsField D.Om l b, ∀ k : ℕ, io (x ^ k) = io x ^ k := by
    intro x hx k
    induction k with
    | zero => simpa using hio.2.2.1
    | succ k ih =>
      rw [pow_succ, iomul _ ((rootsField D.Om l b).pow_mem hx k) x hx, ih, pow_succ]
  refine ⟨fun g => io (((zf g : rootsField D.Om l b)) : D.Om), ?_, ?_, ?_, ?_⟩
  · intro g hg h hh
    have e : zf (g * h) = zf g * zf h := by
      apply hkey _ ((GLa l D m b).mul_mem hg hh)
      rw [hmul g hg h hh, hspec g hg, hspec h hh, map_mul, Units.val_mul]
    show io _ = io _ * io _
    rw [e, Units.val_mul, MulMemClass.coe_mul]
    exact iomul _ (SetLike.coe_mem _) _ (SetLike.coe_mem _)
  · refine ⟨N, hN, fun g hg => ?_⟩
    have hgH := hN.1 hg
    have e : zf g = 1 := by
      apply hkey g hgH
      have := DifferenceCharacterOnCosets.diff_coset hN.1 hD (GLa l D m b).one_mem hg
      rw [one_mul] at this
      rw [this, hone]; simp
    show io _ = 1
    rw [e, Units.val_one, OneMemClass.coe_one]
    exact hio.2.2.1
  · intro g hg
    have : Fintype (rootsField D.Om l b) := Fintype.ofFinite _
    have hq : ((zf g : rootsField D.Om l b)) ^ (Qb l D b - 1) = 1 := by
      rw [Qb, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one _ (Units.ne_zero _)
    show io _ ^ _ = 1
    rw [← iopow _ (SetLike.coe_mem _), ← SubmonoidClass.coe_pow, hq, OneMemClass.coe_one]
    exact hio.2.2.1
  · intro i' hbi2 hFb2
    obtain ⟨S1, hS1, h1⟩ := hAA
    obtain ⟨S2, hS2, h2⟩ := almostAll_evaluationClauseAt p D hE i'
    refine ⟨S1 ∪ S2, hS1.union hS2, fun u hu hbu => ?_⟩
    have hA1 := h1 u hu (fun hm => hbu (Or.inl hm))
    have hG2 := h2 u hu (fun hm => hbu (Or.inr hm))
    intro ph hph n hF z hzF hz
    have e1 : D.ev (max i' i) u z = D.ev i' u z := hG2.2.2.2.1 _ (le_max_left _ _) z (hFb2 z hzF)
    have e2 : D.ev (max i' i) u be = D.ev i' u be := hG2.2.2.2.1 _ (le_max_left _ _) be hbi2
    have e3 : D.ev (max i' i) u z = D.ev i u z :=
      hA1.2.1.2.2.2.1 _ (le_max_right _ _) z (hFb z hzF)
    have e4 : D.ev (max i' i) u be = D.ev i u be := hA1.2.1.2.2.2.1 _ (le_max_right _ _) be hbi
    have hz' : D.ev i u z = D.ev i u be ^ ((p ^ n - 1) / (Qb l D b - 1)) := by
      rw [← e3, ← e4, e1, e2, hz]
    have hne : D.ev i u be ≠ 0 := evaluationClauseAt_ev_ne_zero hA1.2.1 hbi hbi' h0
    have hz0 : (⟨z, hzF⟩ : rootsField D.Om l b) ≠ 0 := by
      intro h
      have : z = 0 := congrArg Subtype.val h
      rw [this, evaluationClauseAt_ev_zero hA1.2.1] at hz'
      exact pow_ne_zero _ hne hz'.symm
    have hv := ValueAtFrobenius.value_at_frobenius_X_sub_C hp hR.2.1 hbe hbi hFb hA1.2.1 hA1.1 hph hF (Units.mk0 _ hz0) hz'
    have e := hkey ph hph _ hv
    show io _ = io z
    rw [e]
    rfl

end G
end PadicSections
