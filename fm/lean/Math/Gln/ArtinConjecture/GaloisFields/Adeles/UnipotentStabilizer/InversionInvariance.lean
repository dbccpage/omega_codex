import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentStabilizer.UnitMultiplication
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.StabiliserUnipotent
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem bar_val (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) (x : RamanujanSelberg.G k N) : (g.bar x).val = cm g.c x.val := by
  ext i j; exact Matrix.GeneralLinearGroup.map_apply _ i j x

theorem act_iff (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) (s x : RamanujanSelberg.G k N) :
    g.act s x = s ↔ s.val * cm g.c x.val = x.val * s.val := by
  have e : g.act s x = s ↔ s * g.bar x = x * s := by
    unfold ArtinGalois.SliceCentralCharacter.GlobalChoices.act
    constructor
    · intro h
      calc s * g.bar x = x * (x⁻¹ * s * g.bar x) := by group
        _ = x * s := by rw [h]
    · intro h; rw [mul_assoc, h]; group
  rw [e, Units.ext_iff, Units.val_mul, Units.val_mul, bar_val]

section main
variable (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) (s : RamanujanSelberg.G k N) (H : Subgroup (ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent k N))
  (hH : ∀ h : ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent k N, h ∈ H ↔ g.act s h.1 = s)
include hH

theorem e_mem (h : H) : h.1.1.val - 1 ∈ Lie g.c s.val := by
  refine ⟨SU_sub_one_of_mem_UA h.1.2, ?_⟩
  have := (act_iff g s h.1.1).1 ((hH h.1).1 h.2)
  rw [cm_sub, cm_one, mul_sub, this, sub_mul, mul_one, one_mul]

theorem eInv_mem (X : Lie g.c s.val) : (⟨uni X.1 X.2.1, unipotent_mem_adelicUnipotent X.1 X.2.1⟩ : ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent k N) ∈ H := by
  refine (hH _).2 ((act_iff g s _).2 ?_)
  show s.val * cm g.c (1 + X.1) = (1 + X.1) * s.val
  rw [cm_add, cm_one, mul_add, X.2.2, mul_one, add_mul, one_mul]

def eH : H ≃ₜ Lie g.c s.val where
  toFun h := ⟨h.1.1.val - 1, e_mem g s H hH h⟩
  invFun X := ⟨⟨uni X.1 X.2.1, unipotent_mem_adelicUnipotent X.1 X.2.1⟩, eInv_mem g s H hH X⟩
  left_inv h := Subtype.ext (Subtype.ext (Units.ext (show 1 + (h.1.1.val - 1) = h.1.1.val by abel)))
  right_inv X := Subtype.ext (show 1 + X.1 - 1 = X.1 by abel)
  continuous_toFun := ((Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)).sub
    continuous_const).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _) _
    · exact continuous_const.add continuous_subtype_val
    · show Continuous fun X : Lie g.c s.val => ∑ i ∈ Finset.range N, (-X.1) ^ i
      exact continuous_finsetSum _ fun i _ => (continuous_subtype_val.neg).pow i

theorem coe_stabilizerEquivLie_eq_sub_one (h : H) : ((eH g s H hH h : Lie g.c s.val) : AdelicMatrix₄ k N) = h.1.1.val - 1 := rfl

end main

theorem stab_inv (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) (s : RamanujanSelberg.G k N) (H : Subgroup (ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent k N))
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H)
    (hH : ∀ h : ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent k N, h ∈ H ↔ g.act s h.1 = s) (hν : ν.IsHaarMeasure) : ν.IsInvInvariant := by
  have hc := g.hc
  have : Fact (Continuous (g.c : RamanujanSelberg.Ad k → RamanujanSelberg.Ad k)) := ⟨hc.1⟩
  let e := eH g s H hH
  have : LocallyCompactSpace H := e.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology H := e.secondCountableTopology
  let μ : Measure (Lie g.c s.val) := Measure.addHaar
  let ν' : Measure H := μ.map e.symm
  have me : Measurable e.symm := e.symm.continuous.measurable
  have PQ : ∀ x : H, x.1.1.val * (x⁻¹).1.1.val = 1 := fun x => x.1.1.mul_inv
  have QP : ∀ x : H, (x⁻¹).1.1.val * x.1.1.val = 1 := fun x => x.1.1.inv_mul
  have key : ∀ (b : Bool) (x : H), (fun y => if b then x * y else y * x) ∘ e.symm =
      e.symm ∘ (fun X => lm b x.1.1.val (x⁻¹).1.1.val (PQ x) (QP x) (e_mem g s H hH x) (e_mem g s H hH x⁻¹) X + e x) := by
    intro b x
    funext X
    apply e.injective
    rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply]
    apply Subtype.ext
    have hX : ((e (e.symm X)) : AdelicMatrix₄ k N) = X.1 := by rw [e.apply_symm_apply]
    cases b
    · show ((e (e.symm X * x)) : AdelicMatrix₄ k N) = X.1 * x.1.1.val + (x.1.1.val - 1)
      change (e.symm X * x).1.1.val - 1 = _
      rw [show (e.symm X * x).1.1.val = (e.symm X).1.1.val * x.1.1.val from rfl]
      have : (e.symm X).1.1.val = 1 + X.1 := by rw [← hX]; show _ = 1 + ((e.symm X).1.1.val - 1); abel
      rw [this]; noncomm_ring
    · show ((e (x * e.symm X)) : AdelicMatrix₄ k N) = x.1.1.val * X.1 + (x.1.1.val - 1)
      change (x * e.symm X).1.1.val - 1 = _
      rw [show (x * e.symm X).1.1.val = x.1.1.val * (e.symm X).1.1.val from rfl]
      have : (e.symm X).1.1.val = 1 + X.1 := by rw [← hX]; show _ = 1 + ((e.symm X).1.1.val - 1); abel
      rw [this]; noncomm_ring
  have inv : ∀ (b : Bool) (x : H), ν'.map (fun y => if b then x * y else y * x) = ν' := by
    intro b x
    have mf : Measurable (fun y : H => if b then x * y else y * x) := by
      cases b
      · exact (continuous_mul_const x).measurable
      · exact (continuous_const_mul x).measurable
    have mg : Measurable (lm b x.1.1.val (x⁻¹).1.1.val (PQ x) (QP x) (e_mem g s H hH x) (e_mem g s H hH x⁻¹)) :=
      (map_continuous _).measurable
    rw [Measure.map_map mf me, key]
    set lmx := lm b x.1.1.val (x⁻¹).1.1.val (PQ x) (QP x) (e_mem g s H hH x) (e_mem g s H hH x⁻¹) with hlmx
    rw [show (⇑e.symm ∘ fun X => lmx X + e x) = ⇑e.symm ∘ ((· + e x) ∘ lmx) from rfl,
      ← Measure.map_map me ((measurable_add_const _).comp mg),
      ← Measure.map_map (measurable_add_const _) mg, hlmx, map_lm hcs hc, map_add_right_eq_self]
  have : ν'.IsMulLeftInvariant := ⟨fun x => inv true x⟩
  have : IsFiniteMeasureOnCompacts ν' := ⟨fun K hK => by
    rw [e.symm.measurableEmbedding.map_apply]
    exact (e.symm.isCompact_preimage.2 hK).measure_lt_top⟩
  have : ν'.IsOpenPosMeasure := e.symm.continuous.isOpenPosMeasure_map e.symm.surjective
  have : ν'.IsHaarMeasure := ⟨⟩
  obtain ⟨c0, _, hc0⟩ := SymplecticTransfer.haar_eq_smul ν ν'
  have : ν.IsMulRightInvariant := ⟨fun x => by
    have h := inv false x
    simp only [Bool.false_eq_true, if_false] at h
    rw [hc0, Measure.map_smul, h]
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim | (apply MeasureTheory.MemLp.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim))⟩
  exact SymplecticTransfer.haar_inv_of_right ν
end ArtinGaloisProofs.StabiliserUnipotent
