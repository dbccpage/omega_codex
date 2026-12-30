import Gln.ArtinConjecture.GaloisFields.Families.SignComparison.LocalEndomorphisms
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.SignPositivity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.GaloisOperatorSign
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGaloisProofs.GenEigenspaceTensorSums

variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N} {S : Set (RamanujanSelberg.Pl D.K)} {F : RamanujanSelberg.Form D.K} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}

def ActBy (i : ℕ) (hSf : S.Finite) {Y : Type} [AddCommGroup Y] [Module ℂ Y] (G : Y →ₗ[ℂ] HcV D U σ i)
    (ρ : ∀ w : hSf.toFinset, Module.End ℂ (Fix (σw w) (Uw w)) →ₐ[ℂ] Module.End ℂ Y) : Prop :=
  ∀ (w : hSf.toFinset) (g : GL (Fin D.N) (w.1.adicCompletion D.K))
    (φ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (Tw : Fix (σw w.1) (Uw w.1) →ₗ[ℂ] Fix (σw w.1) (Uw w.1)),
    IsDoubleCosetHeckeOperator₃ D U σ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N g) φ' →
    ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σw w.1) (Uw w.1) g Tw → ∀ y, CohomologyEndomorphism₂ D U σ φ' i (G y) = G (ρ w Tw y)

def tensorFactorAction (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    {s : Finset (RamanujanSelberg.Pl D.K)} (w : s) :
    Module.End ℂ (Fix (σw w) (Uw w)) →ₐ[ℂ] Module.End ℂ (⨂[ℂ] w : s, Fix (σw w) (Uw w)) :=
  updateFactorAlgHom (V := fun w : s => Fix (σw w) (Uw w)) w

theorem tensorFactorAction_commute {s : Finset (RamanujanSelberg.Pl D.K)} {w w' : s} (h : w ≠ w') (X : Module.End ℂ (Fix (σw w) (Uw w)))
    (X' : Module.End ℂ (Fix (σw w') (Uw w'))) : Commute (tensorFactorAction σw Uw w X) (tensorFactorAction σw Uw w' X') :=
  updateFactorAlgHom_comm (V := fun w : s => Fix (σw w) (Uw w)) h X X'

theorem ex_G0 (hP2 : ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) (hσ : ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ) (hn : F.n = D.N) (hSf : S.Finite)
    (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S) (hF : ArtinGalois.Aut.Sph F.φ) (hsat : ∀ w ∉ S, RamanujanSelberg.Sat w F.φ (A w))
    (hl : ∀ w, ArtinGalois.Aut.Loc w (hn ▸ F.φ) (σw w)) (hw : HasWt (basic D) (hn ▸ F.φ)) :
    ∃ G0 : (⨂[ℂ] w : hSf.toFinset, Fix (σw w) (Uw w)) →ₗ[ℂ] HcV D U σ D.β,
      Function.Injective G0 ∧ (∀ v, v ∈ GeneralisedHeckeEigenspace₂ D U σ S A D.β ↔ ∃ y, G0 y = v) ∧
      ActBy D.β hSf G0 (tensorFactorAction σw Uw) := by
  obtain ⟨e2, he2⟩ := (hP2 (basic D) σ hσ U Uw S F A hn hSf hL hF hsat).2.2 σw hl hw
  refine ⟨(GeneralisedHeckeEigenspace₂ D U σ S A D.β).subtype ∘ₗ e2.symm.toLinearMap, Subtype.val_injective.comp e2.symm.injective,
    fun v => ⟨fun h => ⟨e2 ⟨v, h⟩, by simp⟩, fun ⟨y, hy⟩ => hy ▸ (e2.symm y).2⟩, fun w g φ' Tw hφ hT y => ?_⟩
  have := he2 w _ g φ' Tw (fun w' h => (comp_one_iff _ w').2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h _))
    (by rw [comp_val, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]) hφ hT y
  simp only [tensorFactorAction, updateFactorAlgHom_apply, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype]
  convert this using 8 <;> rfl

theorem exists_module_map_onto_generalised_eigenspace (hDeg : DegDec) (hσ : ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ) (hn : F.n = D.N) (hSf : S.Finite)
    (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S) (hF : ArtinGalois.Aut.Sph F.φ) (hsat : ∀ w ∉ S, RamanujanSelberg.Sat w F.φ (A w))
    (hl : ∀ w, ArtinGalois.Aut.Loc w (hn ▸ F.φ) (σw w)) (i : ℕ) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (G : Y →ₗ[ℂ] HcV D U σ i)
      (ρ : ∀ w : hSf.toFinset, Module.End ℂ (Fix (σw w) (Uw w)) →ₐ[ℂ] Module.End ℂ Y),
      (GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥ → Function.Injective G) ∧ (∀ v, v ∈ GeneralisedHeckeEigenspace₂ D U σ S A i ↔ ∃ y, G y = v) ∧
      ActBy i hSf G ρ := by
  by_cases hne : GeneralisedHeckeEigenspace₂ D U σ S A i = ⊥
  · exact ⟨_, inferInstance, inferInstance, 0, tensorFactorAction σw Uw, fun h => absurd hne h, fun v => by simp [hne, eq_comm],
      fun w g φ' Tw _ _ y => by simp⟩
  · obtain ⟨M', _, _, e, he⟩ := hDeg D (basic D) σ hσ U Uw S F A hn hSf hL hF hsat i hne σw hl
    refine ⟨_, inferInstance, inferInstance, (GeneralisedHeckeEigenspace₂ D U σ S A i).subtype ∘ₗ e.symm.toLinearMap,
      fun w => (tensorSecondFactorAlgHom M' _).comp (tensorFactorAction σw Uw w), fun _ => Subtype.val_injective.comp e.symm.injective,
      fun v => ⟨fun h => ⟨e ⟨v, h⟩, by simp⟩, fun ⟨y, hy⟩ => hy ▸ (e.symm y).2⟩, fun w g φ' Tw hφ hT y => ?_⟩
    have := he w _ g φ' Tw (fun w' h => (comp_one_iff _ w').2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h _))
      (by rw [comp_val, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]) hφ hT y
    have e1 : ∀ X : Module.End ℂ (⨂[ℂ] w : hSf.toFinset, Fix (σw w) (Uw w)),
        tensorSecondFactorAlgHom M' _ X = TensorProduct.map LinearMap.id X := fun _ => rfl
    simp only [tensorFactorAction, AlgHom.coe_comp, Function.comp_apply, e1, updateFactorAlgHom_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Submodule.coe_subtype]
    convert this using 10 <;> rfl

end ArtinGaloisProofs.GaloisOperatorSign
