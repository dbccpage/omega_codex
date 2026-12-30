import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.HybridLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.LocalEmbedding
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section Us
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

def locU (w : RamanujanSelberg.Pl k) (a : (w.adicCompletion k)ˣ) : (RamanujanSelberg.Ad k)ˣ :=
  Matrix.GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal 1 a) : RamanujanSelberg.G k 1)

theorem localComponent_det₃ {N : ℕ} (w' : RamanujanSelberg.Pl k) (M : RamanujanSelberg.G k N) :
    pw w' (Matrix.GeneralLinearGroup.det M).val = (cpt w' M).val.det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]
  rfl

theorem det_dia_one₂ {K : Type} [CommRing K] (a : Kˣ) : (RamanujanSelberg.blockScalarDiagonal 1 a : GL (Fin 1) K).val.det = a := by
  have hd : (RamanujanSelberg.blockScalarDiagonal 1 a : GL (Fin 1) K).val = Matrix.diagonal fun _ => (a : K) := by
    show Matrix.diagonal _ = _
    congr 1
    funext c
    rw [if_pos c.2]
  rw [hd, Matrix.det_diagonal, Fin.prod_univ_one]

theorem pw_locU_self (w : RamanujanSelberg.Pl k) (a : (w.adicCompletion k)ˣ) : pw w (locU w a).val = a := by
  rw [locU, localComponent_det₃, ArtinGaloisProofs.SpectralMeasureRelations.cpt_jFin_same, det_dia_one₂]

theorem pw_locU_of_ne {w w' : RamanujanSelberg.Pl k} (h : w' ≠ w) (a : (w.adicCompletion k)ˣ) : pw w' (locU w a).val = 1 := by
  rw [locU, localComponent_det₃, ArtinGaloisProofs.SpectralMeasureRelations.cpt_jFin_ne h, Units.val_one, Matrix.det_one]

def cU : (RamanujanSelberg.Ad k)ˣ →* (RamanujanSelberg.Ad k)ˣ := Units.map g.c.toRingHom.toMonoidHom

theorem val_conjUnit (y : (RamanujanSelberg.Ad k)ˣ) : (cU g y).val = g.c y.val := rfl

theorem cU_cU_eq_self (hC : ConjStd) (y : (RamanujanSelberg.Ad k)ˣ) : cU g (cU g y) = y :=
  Units.ext ((hC k g.c g.hc).1 y.val)

theorem conj_of_mul (z : (RamanujanSelberg.Ad k)ˣ) (h : z * cU g z = 1) : z.val * g.c z.val = 1 := by
  rw [← val_conjUnit, ← Units.val_mul, h, Units.val_one]

theorem mul_of_conj (z : (RamanujanSelberg.Ad k)ˣ) (h : z.val * g.c z.val = 1) : z * cU g z = 1 :=
  Units.ext (by rw [Units.val_mul, val_conjUnit, h, Units.val_one])

def localIdeleDivConj (w : RamanujanSelberg.Pl k) (a : (w.adicCompletion k)ˣ) : (RamanujanSelberg.Ad k)ˣ := locU w a * (cU g (locU w a))⁻¹

theorem normOneIdele_mul_conj (hC : ConjStd) (w : RamanujanSelberg.Pl k) (a : (w.adicCompletion k)ˣ) : localIdeleDivConj g w a * cU g (localIdeleDivConj g w a) = 1 := by
  unfold localIdeleDivConj
  rw [map_mul, map_inv, cU_cU_eq_self g hC]
  group

theorem localComponent_inv (w : RamanujanSelberg.Pl k) (u : (RamanujanSelberg.Ad k)ˣ) : pw w (u⁻¹).val = (pw w u.val)⁻¹ :=
  map_units_inv (pw w).toMonoidHom u

theorem norm_localComponent_normOneIdele (hC : ConjStd) (w : RamanujanSelberg.Pl k) (a : (w.adicCompletion k)ˣ) (w' : RamanujanSelberg.Pl k) :
    ‖pw w' (localIdeleDivConj g w a).val‖ = ‖pw w' (locU w a).val‖ / ‖pw (conjOf w') (locU w a).val‖ := by
  unfold localIdeleDivConj
  rw [Units.val_mul, map_mul, localComponent_inv, val_conjUnit, norm_mul, norm_inv, norm_pw_c_eq_norm_pw_conjOf g hC, div_eq_mul_inv]

theorem conjOf_ne_chosen (v v' : (places k).V) (h : v ≠ v') : conjOf v'.1 ≠ v.1 := by
  intro he
  have h2 : conjOf v.1 = v'.1 := by rw [← he, ArtinGaloisProofs.g1true.conjOf_conjOf]
  have c1 := v.2
  have c2 := v'.2
  unfold Chosen at c1 c2
  rw [h2] at c1
  rw [he] at c2
  exact h (Subtype.ext ((WellOrderingRel.isWellOrder (α := RamanujanSelberg.Pl k)).trichotomous v'.1 v.1 c1 c2).symm)

theorem cover (w : RamanujanSelberg.Pl k) : ∃ v : (places k).V, w = v.1 ∨ w = conjOf v.1 := by
  by_cases hc : Chosen w
  · exact ⟨⟨w, hc⟩, Or.inl rfl⟩
  · have hc' : Chosen (conjOf w) := by
      unfold Chosen at hc ⊢
      rw [ArtinGaloisProofs.g1true.conjOf_conjOf]
      exact asymm (not_not.1 hc)
    exact ⟨⟨conjOf w, hc'⟩, Or.inr (ArtinGaloisProofs.g1true.conjOf_conjOf w).symm⟩

end Us
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
