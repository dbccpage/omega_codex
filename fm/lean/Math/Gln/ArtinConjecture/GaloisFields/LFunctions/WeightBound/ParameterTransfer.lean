import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.AbstractArchimedeanBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers

theorem wd_iso_trans {x : LocalCorrespondence.LF} {n : ℕ} {V U W : LocalCorrespondence.WD x n} (h1 : V.Iso U) (h2 : U.Iso W) : V.Iso W := by
  obtain ⟨X, hX1, hX2⟩ := h1
  obtain ⟨Y, hY1, hY2⟩ := h2
  refine ⟨Y * X, ?_, fun w => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hY1, Matrix.mul_assoc, hX1, Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, hY2 w, Matrix.mul_assoc, hX2 w, Matrix.mul_assoc]

theorem ofForm_transfer (hL : LocalCorrespondence.LLC) {a a' : LocalCorrespondence.ArtinMapFamily} {ε ε' : LocalCorrespondence.EpsilonFactorFunction} {r r' : LocalCorrespondence.Rec} (h : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (h' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') {F : Type} [Field F] [NumberField F] {f : RamanujanSelberg.Form F} {φ : ArtinGalois.Par.Fam F}
    (hf : ArtinGalois.Par.OfForm r' f φ) : ArtinGalois.Par.OfForm r f φ := by
  obtain ⟨hn, π, ψ, hrep, ⟨hfin, hinf⟩, hfam⟩ := hf
  refine ⟨hn, π, ψ, hrep, ⟨fun v => ?_, hinf⟩, hfam⟩
  obtain ⟨σ, hloc, hiso⟩ := hfin v
  exact ⟨σ, hloc, wd_iso_trans (hL.2.2.2.2.2.1 a ε r a' ε' r' h h' _ _ σ) hiso⟩

theorem ofSum_single {r : LocalCorrespondence.Rec} {F : Type} [Field F] [NumberField F] {f : RamanujanSelberg.Form F} {φ : ArtinGalois.Par.Fam F}
    (hf : ArtinGalois.Par.OfForm r f φ) : ArtinGalois.Par.OfSum r (ArtinGalois.Par.single f) φ := by
  refine ⟨fun _ => φ, fun _ => hf, fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · refine ⟨by show φ.n = ∑ _i : Fin 1, φ.n; rw [Fin.sum_univ_one], fun _ => 1, ?_, fun _ => ⟨by simp, fun w => ?_⟩⟩
    · apply eq_top_iff.mpr
      intro y _
      apply Submodule.mem_iSup_of_mem (0 : Fin 1)
      exact ⟨y, by simp⟩
    · simp [ArtinGalois.Par.single, LocalCorrespondence.LF.nrm]
  · show φ.re w hw = ∑ _i : Fin 1, (φ.re w hw).map fun c => (c.1, c.2 + ((0 : ℝ)))
    simp
  · show φ.co w hw = ∑ _i : Fin 1, (φ.co w hw).map fun c => (c.1, c.2 + (((0 : ℝ) : ℂ)))
    simp
end ArtinGaloisProofs.a12_wt
