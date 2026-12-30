import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSum.DyadicConvergence
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardSystems
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SliceSumConvergence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.Sv

section
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem cont_fin (w : RamanujanSelberg.Pl k) (i j : Fin r) : Continuous fun a : RamanujanSelberg.G k r => (cpt w a).val i j := by
  exact (RestrictedProduct.continuous_eval w).comp (continuous_snd.comp
    ((Units.continuous_val (M := Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))).matrix_elem i j))

theorem cont_inf (w : InfinitePlace k) (i j : Fin r) : Continuous fun a : RamanujanSelberg.G k r => cI w a i j := by
  have h1 : Continuous fun x : w.Completion =>
      InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) x :=
    (InfinitePlace.Completion.isometry_extensionEmbedding (v := w)).continuous
  exact h1.comp ((continuous_apply w).comp (continuous_fst.comp
    ((Units.continuous_val (M := Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))).matrix_elem i j)))

theorem meas_W (K : ℝ) : Measurable fun a : RamanujanSelberg.G k r => SliceArchWeight K a := by
  have hb : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  unfold SliceArchWeight
  refine Finset.measurable_prod _ fun w _ => Measurable.pow_const ?_ _
  have hm : ∀ (f : RamanujanSelberg.G k r → RamanujanSelberg.G k r), Continuous f → Measurable fun a => ArtinGalois.KA.entrywiseNorm (cI w (f a)) := fun f hf => by
    unfold ArtinGalois.KA.entrywiseNorm
    exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((cont_inf w i j).comp hf).norm).measurable
  exact (hm id continuous_id).add (hm _ continuous_inv)

theorem meas_E (R : ℕ) : MeasurableSet (SliceBoundedDenominatorSet (k := k) (r := r) R) := by
  have hb : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have hc : ∀ (f : RamanujanSelberg.G k r → RamanujanSelberg.G k r), Continuous f → ∀ (w : RamanujanSelberg.Pl k) (i j : Fin r),
      MeasurableSet {a : RamanujanSelberg.G k r | Valued.v ((R : w.adicCompletion k) * (cpt w (f a)).val i j) ≤ 1} := by
    intro f hf w i j
    have : {a : RamanujanSelberg.G k r | Valued.v ((R : w.adicCompletion k) * (cpt w (f a)).val i j) ≤ 1} =
        (fun a => (R : w.adicCompletion k) * (cpt w (f a)).val i j) ⁻¹' {y | ‖y‖ ≤ 1} := by
      ext a; simp only [Set.mem_setOf_eq, Set.mem_preimage, Valued.toNormedField.norm_le_one_iff]
    rw [this]
    exact (isClosed_le continuous_norm continuous_const).measurableSet.preimage
      (continuous_const.mul ((cont_fin w i j).comp hf)).measurable
  have e : SliceBoundedDenominatorSet (k := k) (r := r) R = ⋂ (w : RamanujanSelberg.Pl k) (i : Fin r) (j : Fin r),
      ({a | Valued.v ((R : w.adicCompletion k) * (cpt w (id a)).val i j) ≤ 1} ∩
       {a | Valued.v ((R : w.adicCompletion k) * (cpt w (a⁻¹)).val i j) ≤ 1}) := by
    ext a; simp only [SliceBoundedDenominatorSet, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff, id]
  rw [e]
  exact MeasurableSet.iInter fun w => MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (hc id continuous_id w i j).inter (hc _ continuous_inv w i j)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem meas_trans (a : RationalGeneralLinear k r) : Measurable fun p : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r => p.2.1⁻¹ * a.1 * p.1.1 := by
  have hb : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have hbu : BorelSpace (AdelicUpperUnipotent k r) := ⟨rfl⟩
  exact (((continuous_subtype_val.comp continuous_snd).inv.mul continuous_const).mul
    (continuous_subtype_val.comp continuous_fst)).measurable
end
end ArtinGaloisProofs.SliceSumConvergence
