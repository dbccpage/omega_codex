import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.FiniteStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.AdelicConjugation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

variable {k : Fld} [NumberField k] [IsCMField k]

theorem bar_dia_eq_dia_map (g : GlobalChoices k) (N : ℕ) (z : (RamanujanSelberg.Ad k)ˣ) :
    g.bar (RamanujanSelberg.blockScalarDiagonal N z : GL (Fin N) (RamanujanSelberg.Ad k)) = RamanujanSelberg.blockScalarDiagonal N (Units.map g.c.toRingHom.toMonoidHom z) := by
  ext i j
  simp [GlobalChoices.bar, scalar_val_eq_matrix_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem act_scalarGL (g : GlobalChoices k) {N : ℕ} (s : RamanujanSelberg.G k N) (z : (RamanujanSelberg.Ad k)ˣ) :
    g.act s (RamanujanSelberg.blockScalarDiagonal N z) = (RamanujanSelberg.blockScalarDiagonal N (z⁻¹ * Units.map g.c.toRingHom.toMonoidHom z) : GL (Fin N) (RamanujanSelberg.Ad k)) * s := by
  unfold GlobalChoices.act
  rw [bar_dia_eq_dia_map, scalarGL_inv, mul_assoc, ← scalar_comm_generalLinear, ← mul_assoc, ← scalarGL_mul₄]

theorem ideleComponent_val (w : RamanujanSelberg.Pl k) (z : (RamanujanSelberg.Ad k)ˣ) : (zc w z : w.adicCompletion k) = (z.val).2 w := rfl

theorem cpt_dia_mul_val_eq_smul (w : RamanujanSelberg.Pl k) {N : ℕ} (u : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N) :
    (cpt w (RamanujanSelberg.blockScalarDiagonal N u * s)).val = (zc w u : w.adicCompletion k) • (cpt w s).val := by
  rw [map_mul, Units.val_mul, Matrix.smul_eq_diagonal_mul]
  congr 1
  ext i j
  simp [cpt, scalar_val_eq_matrix_scalar, Matrix.scalar_apply, Matrix.diagonal_apply, ideleComponent_val]
  split_ifs <;> rfl

theorem apply_finiteIdele_component_congr (ω : (RamanujanSelberg.Ad k)ˣ → ℂ) (u : (RamanujanSelberg.Ad k)ˣ) {w w' : RamanujanSelberg.Pl k} (h : w = w') :
    ω (finitePlaceIdele w (zc w u)) = ω (finitePlaceIdele w' (zc w' u)) := by subst h; rfl

theorem eventually_component_mem_integralGL₂ {N : ℕ} (x : RamanujanSelberg.G k N) : ∀ᶠ w in cofinite, cpt w x ∈ RamanujanSelberg.KO w N := by
  have h1 : ∀ᶠ w in cofinite, ∀ i j, (x.val i j).2 w ∈ w.adicCompletionIntegers k :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (x.val i j).2.2
  have h2 : ∀ᶠ w in cofinite, ∀ i j, (x⁻¹.val i j).2 w ∈ w.adicCompletionIntegers k :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (x⁻¹.val i j).2.2
  filter_upwards [h1, h2] with w hw hw'
  let M : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) := Matrix.of fun i j => ⟨(x.val i j).2 w, hw i j⟩
  let M' : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) := Matrix.of fun i j => ⟨(x⁻¹.val i j).2 w, hw' i j⟩
  have hM : M.map (w.adicCompletionIntegers k).subtype = (cpt w x).val := rfl
  have hM' : M'.map (w.adicCompletionIntegers k).subtype = (cpt w x⁻¹).val := rfl
  have inj : Function.Injective (fun A : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) =>
      A.map (w.adicCompletionIntegers k).subtype) := fun A B hAB =>
    Matrix.ext fun i j => Subtype.val_injective (congrFun (congrFun hAB i) j)
  have e1 : M * M' = 1 := inj (by
    show (M * M').map (w.adicCompletionIntegers k).subtype = (1 : Matrix _ _ _).map (w.adicCompletionIntegers k).subtype
    rw [Matrix.map_mul, hM, hM', ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)])
  have e2 : M' * M = 1 := inj (by
    show (M' * M).map (w.adicCompletionIntegers k).subtype = (1 : Matrix _ _ _).map (w.adicCompletionIntegers k).subtype
    rw [Matrix.map_mul, hM, hM', ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)])
  exact ⟨⟨M, M', e1, e2⟩, Units.ext hM⟩

end ArtinGaloisProofs.SystemCentralCharacter
