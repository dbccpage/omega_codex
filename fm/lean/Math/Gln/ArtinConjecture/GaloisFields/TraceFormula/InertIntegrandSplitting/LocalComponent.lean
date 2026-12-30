import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertIntegrandSplitting.LocalEmbedding
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

section E
variable {k : Fld} [NumberField k] [IsCMField k]

abbrev S0 (N r : ℕ) : RamanujanSelberg.G k N := GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)))

abbrev IntegrandEvaluationPoint (g : GlobalChoices k) (N r : ℕ) (a : RamanujanSelberg.G k r) (b : KernelCoordinateDomain g N r) : RamanujanSelberg.G k N :=
  g.act (S0 N r) (aH N r a * uH g N r b)

def finiteComponentAddHom (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+ w.adicCompletion k :=
  { toFun := fun x => x.2 w, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem evalFinitePlace_apply (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.Ad k) : finiteComponentAddHom w x = x.2 w := rfl

section loc
variable (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {N r : ℕ}

theorem cpt_S0 (hr : 2 * r ≤ N) : (cpt (g.Qi v h).w (S0 (k := k) N r)).val = (g.Qi v h).s0 N r := by
  rw [component_unit_val (isUnit_map_blockSwapMatrix hr)]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, blockSwapMatrix, QL.s0, Matrix.of_apply]
  split_ifs <;> simp <;> rfl

theorem inertComponent_adelicCorner (hr : r ≤ N) (a : RamanujanSelberg.G k r) :
    (cpt (g.Qi v h).w (aH N r a)).val = (g.Qi v h).ul N (cpt (g.Qi v h).w a).val := by
  rw [adelicCorner_eq_unit_cornerEmbed, component_unit_val (isUnit_cornerEmbed hr a), cornerEmbed_map _ rfl rfl]
  rfl

theorem inertComponent_adelicUnipotent (b : KernelCoordinateDomain g N r) :
    (cpt (g.Qi v h).w (uH g N r b)).val = inertLocalYElement (g.Qi v h) N r (prI g v h b).1 (prI g v h b).2 := by
  rw [adelicUnipotent_eq_unit, component_unit_val (uMat_unit g N r b)]
  refine Matrix.ext fun i j => ?_
  simp only [uMat, inertLocalYElement, prI, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> rfl

theorem cpt_bar_val {M : ℕ} (y : RamanujanSelberg.G k M) :
    (cpt (g.Qi v h).w (g.bar y)).val = (g.Qi v h).entrywiseConjugate (cpt (g.Qi v h).w y).val := by
  refine Matrix.ext fun i j => ?_
  exact c_inert g v h (y.val i j)

theorem inertComponent_orbitPoint (hr : 2 * r ≤ N) (a : RamanujanSelberg.G k r) (b : KernelCoordinateDomain g N r) :
    (cpt (g.Qi v h).w (IntegrandEvaluationPoint g N r a b)).val =
      (g.Qi v h).act ((g.Qi v h).s0 N r) ((g.Qi v h).ul N (cpt (g.Qi v h).w a).val * inertLocalYElement (g.Qi v h) N r (prI g v h b).1 (prI g v h b).2) := by
  have hr' : r ≤ N := by omega
  have e1 : (cpt (g.Qi v h).w (aH N r a * uH g N r b)).val =
      (g.Qi v h).ul N (cpt (g.Qi v h).w a).val * inertLocalYElement (g.Qi v h) N r (prI g v h b).1 (prI g v h b).2 := by
    rw [map_mul, Units.val_mul, inertComponent_adelicCorner g v h hr' a, inertComponent_adelicUnipotent g v h b]
  simp only [IntegrandEvaluationPoint, GlobalChoices.act]
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, cpt_bar_val, e1, cpt_S0 g v h hr]
  rfl

end loc
end E
end ArtinGaloisProofs.InertIntegrandFactorisation
