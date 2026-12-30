import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitIntegrandSplitting.AgreementOffPlace
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.BasePoint
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Matrix IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

section
variable {k : Fld} [NumberField k] [IsCMField k]

theorem am_neg (g : GlobalChoices k) (m : AntiInvariantAdeles g.c) : g.c m.1 = - m.1 := by
  obtain ⟨m, hm⟩ := m
  induction hm using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
  | neg x _ hx => rw [map_neg, hx]

theorem map_projection_jFin_eq_one {r : ℕ} (w0 : RamanujanSelberg.Pl k) (y : GL (Fin r) (w0.adicCompletion k)) :
    GeneralLinearGroup.map pf (RamanujanSelberg.finitePlaceEmbedding w0 y) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  funext u
  have e := RamanujanSelberg.HeckeSumCosetOrbit.adeleProjInfinitePlace_finitePlaceEmbedding w0 u y i j
  show ((RamanujanSelberg.finitePlaceEmbedding w0 y).val i j).1 u = ((1 : Matrix (Fin r) (Fin r) (InfiniteAdeleRing k)) i j) u
  rw [Matrix.one_apply] at e ⊢
  split_ifs at e ⊢ <;> exact e

theorem component_finiteEmbedding_of_ne {r : ℕ} (w0 : RamanujanSelberg.Pl k) (y : GL (Fin r) (w0.adicCompletion k)) {w : RamanujanSelberg.Pl k} (hw : w ≠ w0) :
    cpt w (RamanujanSelberg.finitePlaceEmbedding w0 y) = 1 :=
  Units.ext (Matrix.ext fun i j => RamanujanSelberg.HeckeSumCosetOrbit.adeleProjFinitePlace_finitePlaceEmbedding_eq_one w0 hw y i j)

theorem Ag_aH_of_Ag {g : GlobalChoices k} {v : (places k).V} {N r : ℕ} (hr : r ≤ N) {a a' : RamanujanSelberg.G k r} (h : AgreeOffPlacesAbove g v a a') :
    AgreeOffPlacesAbove g v (aH N r a) (aH N r a') := by
  refine ⟨Units.ext ?_, fun w hw => Units.ext ?_⟩
  · rw [adelicCorner_eq_unit_blockEmbed, adelicCorner_eq_unit_blockEmbed, map_unit_val_of_isUnit _ _ (isUnit_bM hr a), map_unit_val_of_isUnit _ _ (isUnit_bM hr a'), map_bM_eq_bM_map, map_bM_eq_bM_map]
    exact congrArg (fun X => bM N r X) (congrArg Units.val h.1)
  · have e := h.2 w hw
    rw [cpt_eq, cpt_eq] at e ⊢
    rw [adelicCorner_eq_unit_blockEmbed, adelicCorner_eq_unit_blockEmbed, map_unit_val_of_isUnit _ _ (isUnit_bM hr a), map_unit_val_of_isUnit _ _ (isUnit_bM hr a'), map_bM_eq_bM_map, map_bM_eq_bM_map]
    exact congrArg (fun X => bM N r X) (congrArg Units.val e)

theorem Ag_mul_jFin {g : GlobalChoices k} {v : (places k).V} {r : ℕ} (a : RamanujanSelberg.G k r) {w0 : RamanujanSelberg.Pl k}
    (hw0 : w0 ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (y : GL (Fin r) (w0.adicCompletion k)) : AgreeOffPlacesAbove g v (a * RamanujanSelberg.finitePlaceEmbedding w0 y) a := by
  refine ⟨by rw [map_mul, map_projection_jFin_eq_one, mul_one], fun w hw => ?_⟩
  have hne : w ≠ w0 := fun e => hw (e ▸ hw0)
  rw [map_mul, component_finiteEmbedding_of_ne w0 y hne, mul_one]

theorem Ag_uH_of_agreeAwayFromPlace {g : GlobalChoices k} {v : (places k).V} {N r : ℕ} {b b' : KernelCoordinateDomain g N r}
    (h1 : ∀ p, AgreeAwayFromPlace g v (b.1 p).1 (b'.1 p).1) (h2 : ∀ p, AgreeAwayFromPlace g v (b.2 p) (b'.2 p)) :
    AgreeOffPlacesAbove g v (uH g N r b) (uH g N r b') := by
  refine ⟨Units.ext ?_, fun w hw => Units.ext ?_⟩
  · rw [adelicUnipotent_eq_unit_matrix, adelicUnipotent_eq_unit_matrix, map_unit_val_of_isUnit _ _ (isUnit_unipotentMatrix₂ g N r b), map_unit_val_of_isUnit _ _ (isUnit_unipotentMatrix₂ g N r b')]
    refine Matrix.ext fun i j => ?_
    simp only [uM, Matrix.map_apply, Matrix.of_apply]
    split_ifs
    · rfl
    · exact (h1 _).1
    · exact (h2 _).1
    · rfl
  · rw [cpt_eq, cpt_eq, adelicUnipotent_eq_unit_matrix, adelicUnipotent_eq_unit_matrix, map_unit_val_of_isUnit _ _ (isUnit_unipotentMatrix₂ g N r b), map_unit_val_of_isUnit _ _ (isUnit_unipotentMatrix₂ g N r b')]
    refine Matrix.ext fun i j => ?_
    simp only [uM, Matrix.map_apply, Matrix.of_apply]
    split_ifs
    · rfl
    · exact (h1 _).2 w hw
    · exact (h2 _).2 w hw
    · rfl

end
end ArtinGaloisProofs.SplitIntegrandFactorisation
