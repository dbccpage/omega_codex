import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.HybridSupNorm
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.LocalComponentsAction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Os
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem norm_pw_c_eq_norm_pw_conjOf (hC : ConjStd) (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) : ‖pw w (g.c x)‖ = ‖pw (conjOf w) x‖ :=
  (hC k g.c g.hc).2 x w

theorem pw_c_eq_of_pw_conjOf_eq (hC : ConjStd) {x y : RamanujanSelberg.Ad k} (w : RamanujanSelberg.Pl k) (h : pw (conjOf w) x = pw (conjOf w) y) :
    pw w (g.c x) = pw w (g.c y) := by
  have := norm_pw_c_eq_norm_pw_conjOf g hC (x - y) w
  rw [map_sub, map_sub, map_sub, h, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at this
  exact this

theorem cpt_bar_entry {N : ℕ} (w : RamanujanSelberg.Pl k) (u : RamanujanSelberg.G k N) (a b : Fin N) :
    (cpt w (g.bar u)).val a b = pw w (g.c (u.val a b)) := rfl

theorem cpt_entry {N : ℕ} (w : RamanujanSelberg.Pl k) (u : RamanujanSelberg.G k N) (a b : Fin N) :
    (cpt w u).val a b = pw w (u.val a b) := rfl

theorem cpt_bar_norm (hC : ConjStd) {N : ℕ} (w : RamanujanSelberg.Pl k) (u : RamanujanSelberg.G k N) (a b : Fin N) :
    ‖(cpt w (g.bar u)).val a b‖ = ‖(cpt (conjOf w) u).val a b‖ := norm_pw_c_eq_norm_pw_conjOf g hC _ w

theorem bar_inv {N : ℕ} (u : RamanujanSelberg.G k N) : (g.bar u)⁻¹ = g.bar u⁻¹ := by
  unfold GlobalChoices.bar; rw [map_inv]

theorem bar_mul {N : ℕ} (u u' : RamanujanSelberg.G k N) : g.bar (u * u') = g.bar u * g.bar u' := by
  unfold GlobalChoices.bar; rw [map_mul]

theorem component_bar_mem_integralGL (hC : ConjStd) {N : ℕ} (w : RamanujanSelberg.Pl k) (u : RamanujanSelberg.G k N) (h : cpt (conjOf w) u ∈ RamanujanSelberg.KO (conjOf w) N) :
    cpt w (g.bar u) ∈ RamanujanSelberg.KO w N := by
  apply mem_KO_of_norm_entries_le_one
  · intro a b; rw [cpt_bar_norm g hC]; exact norm_entry_le_one_of_mem_integralGL _ h a b
  · intro a b
    rw [← map_inv, bar_inv, cpt_bar_norm g hC, map_inv]
    exact norm_entry_le_one_of_mem_integralGL _ ((RamanujanSelberg.KO (conjOf w) N).inv_mem h) a b

theorem one_apply_eq_localComponent {N : ℕ} (w : RamanujanSelberg.Pl k) (a b : Fin N) :
    (1 : Matrix (Fin N) (Fin N) (w.adicCompletion k)) a b = pw w ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) a b) := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem cpt_bar_sub_norm (hC : ConjStd) {N : ℕ} (w : RamanujanSelberg.Pl k) (u : RamanujanSelberg.G k N) (a b : Fin N) :
    ‖((cpt w (g.bar u)).val - 1) a b‖ = ‖((cpt (conjOf w) u).val - 1) a b‖ := by
  rw [Matrix.sub_apply, Matrix.sub_apply, cpt_bar_entry, cpt_entry, one_apply_eq_localComponent w, one_apply_eq_localComponent (conjOf w)]
  have h1 : (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) a b = g.c ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) a b) := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [h1, ← map_sub, ← map_sub, norm_pw_c_eq_norm_pw_conjOf g hC, ← h1, map_sub]

theorem act_mul {N : ℕ} (s x u : RamanujanSelberg.G k N) : g.act s (x * u) = g.act (g.act s x) u := by
  unfold GlobalChoices.act; rw [bar_mul]; group

theorem conj_inert (v : (places k).V) (h : ¬ (places k).split v) : conjOf v.1 = v.1 := by
  by_contra h'; exact h h'

theorem v_le_iff_norm (w : RamanujanSelberg.Pl k) (x y : w.adicCompletion k) : Valued.v x ≤ Valued.v y ↔ ‖x‖ ≤ ‖y‖ :=
  Valued.toNormedField.norm_le_iff.symm

end Os
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
