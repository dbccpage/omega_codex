import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentGroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.EntireFunctions.AffineSubstitution
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.CharacterNorm
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.DiagonalUnitaryInverse
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.EnumerationOfPlaces

open Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentInvariantMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {m : ℕ}

variable (𝕜 ι m) in
def UnipotentProductSubgroup : Subgroup (ι → GL (Fin m) 𝕜) where
  carrier := {g | ∀ i, Uni (g i)}
  mul_mem' := fun ha hb i => GeneralLinearForms.Proofs₂.ModulusPowerProductNorm.uni_mul (ha i) (hb i)
  one_mem' := fun i a b _ => by simp [Matrix.one_apply]
  inv_mem' := fun h i => GeneralLinearForms.Proofs₂.ParameterTestIntegral.uni_inv (h i)

def ps (g : ι → GL (Fin m) 𝕜) : ι → {p : Fin m × Fin m // p.1 < p.2} → 𝕜 := fun i => cN (g i)

def ph (u : ι → {p : Fin m × Fin m // p.1 < p.2} → 𝕜) : UnipotentProductSubgroup 𝕜 ι m := ⟨fun i => nN (u i), fun _ => nN_uni _⟩

lemma coords_unipotent_parametrisation (u : ι → {p : Fin m × Fin m // p.1 < p.2} → 𝕜) : ps (ph u).val = u := funext fun i => cN_nN_cancel (u i)

lemma unipotent_parametrisation_coords (h : UnipotentProductSubgroup 𝕜 ι m) : ph (ps h.val) = h := Subtype.ext (funext fun i => unipotentOfCoords_coords _ (h.2 i))

lemma ph_ps_val_of_Uni (g : ι → GL (Fin m) 𝕜) (h : ∀ i, Uni (g i)) : (ph (ps g)).val = g := funext fun i => unipotentOfCoords_coords _ (h i)

lemma ps_cont : Continuous (ps : (ι → GL (Fin m) 𝕜) → _) :=
  continuous_pi fun i => continuous_pi fun p => (Units.continuous_val.comp (continuous_apply i)).matrix_elem p.1.1 p.1.2

lemma closedU : IsClosed {g : ι → GL (Fin m) 𝕜 | ∀ i, Uni (g i)} := by
  unfold Uni
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq ((Units.continuous_val.comp (continuous_apply i)).matrix_elem a b) continuous_const

instance : MeasurableMul₂ (UnipotentProductSubgroup 𝕜 ι m) :=
  ⟨Measurable.subtype_mk ((measurable_subtype_coe.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd))⟩
instance : MeasurableInv (UnipotentProductSubgroup 𝕜 ι m) := ⟨Measurable.subtype_mk measurable_subtype_coe.inv⟩

lemma measurableSet_forall_unipotent : MeasurableSet {g : ι → GL (Fin m) 𝕜 | ∀ i, Uni (g i)} := closedU.measurableSet

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma ps_meas : Measurable (ps : (ι → GL (Fin m) 𝕜) → _) := ps_cont.measurable

lemma measurable_unipotent_parametrisation : Measurable (ph : _ → UnipotentProductSubgroup 𝕜 ι m) :=
  Measurable.subtype_mk (measurable_pi_lambda fun i => nN_cont.measurable.comp (measurable_pi_apply i))

def eH : (ι → {p : Fin m × Fin m // p.1 < p.2} → 𝕜) ≃ᵐ UnipotentProductSubgroup 𝕜 ι m where
  toFun := ph
  invFun := fun h => ps h.val
  left_inv := coords_unipotent_parametrisation
  right_inv := unipotent_parametrisation_coords
  measurable_toFun := measurable_unipotent_parametrisation
  measurable_invFun := ps_meas.comp measurable_subtype_coe

end GeneralLinearForms.Proofs₂.UnipotentInvariantMeasure
