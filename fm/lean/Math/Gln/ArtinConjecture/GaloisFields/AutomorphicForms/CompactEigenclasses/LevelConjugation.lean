import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.LevelConjugation
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Irreducibility
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.core2b
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel

variable {B : Base} (D : Datum B)

theorem comp_val (g : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) : comp D g w = (atW D w g).val := rfl

theorem comp_conj (g t : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) :
    comp D (g * t * g⁻¹) w = comp D g w * comp D t w * ((atW D w g)⁻¹).val := by
  simp only [comp_val, map_mul, map_inv, Units.val_mul]

theorem map_update {ι : Type} [DecidableEq ι] {M N : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)] (e : ∀ i, M i ≃ₗ[ℂ] N i) (w : ι) (T : M w →ₗ[ℂ] M w)
    (T' : N w →ₗ[ℂ] N w) (h : ∀ v, e w (T v) = T' (e w v)) (y : ⨂[ℂ] i, M i) :
    PiTensorProduct.congr e (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w T) y) =
      PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w T') (PiTensorProduct.congr e y) := by
  change PiTensorProduct.map (fun i => (e i).toLinearMap) _ =
    PiTensorProduct.map _ (PiTensorProduct.map (fun i => (e i).toLinearMap) y)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 2
  funext i
  rcases eq_or_ne i w with rfl | hi
  · ext v
    simp [h]
  · simp [Function.update_of_ne hi]

theorem map_bot_iff {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (e : M ≃ₗ[ℂ] N)
    {p : Submodule ℂ M} {q : Submodule ℂ N} (h : p.map (e : M →ₗ[ℂ] N) = q) : p = ⊥ ↔ q = ⊥ := by
  constructor
  · rintro rfl
    rw [← h, Submodule.map_bot]
  · rintro rfl
    refine (Submodule.eq_bot_iff _).2 fun x hx => e.injective ?_
    have hm : (e : M →ₗ[ℂ] N) x ∈ p.map (e : M →ₗ[ℂ] N) := Submodule.mem_map_of_mem hx
    rw [h, Submodule.mem_bot] at hm
    rw [e.map_zero]
    exact hm

theorem transport {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (U U' : Subgroup (FiniteAdelicGL₁₁ D)) (Uw Uw' : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (S : Set (RamanujanSelberg.Pl D.K)) (hS : S.Finite) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
    (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (g : FiniteAdelicGL₁₁ D) (hLev' : Lev D U' Uw' S)
    (e : ∀ i, HcV D U σ i ≃ₗ[ℂ] HcV D U' σ i)
    (hGE : (GeneralisedHeckeEigenspace₂ D U σ S A D.β).map (e D.β : HcV D U σ D.β →ₗ[ℂ] HcV D U' σ D.β) = GeneralisedHeckeEigenspace₂ D U' σ S A D.β)
    (hHk : ∀ i t (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (φ' : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
      IsDoubleCosetHeckeOperator₃ D U σ t φ → IsDoubleCosetHeckeOperator₃ D U' σ (g * t * g⁻¹) φ' → ∀ x, e i (CohomologyEndomorphism₂ D U σ φ i x) = CohomologyEndomorphism₂ D U' σ φ' i (e i x))
    (hloc : ∀ w : RamanujanSelberg.Pl D.K, ∃ ew : Fix (σw w) (Uw w) ≃ₗ[ℂ] Fix (σw w) (Uw' w),
      ∀ (tw : GL (Fin D.N) (w.adicCompletion D.K))
        (Tw : Fix (σw w) (Uw w) →ₗ[ℂ] Fix (σw w) (Uw w)) (Tw' : Fix (σw w) (Uw' w) →ₗ[ℂ] Fix (σw w) (Uw' w)),
        IsLocalHeckeOperator (σw w) (Uw w) tw Tw → IsLocalHeckeOperator (σw w) (Uw' w) (atW D w g * tw * (atW D w g)⁻¹) Tw' →
          ∀ v, ew (Tw v) = Tw' (ew v))
    (e' : GeneralisedHeckeEigenspace₂ D U' σ S A D.β ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw' w)))
    (he' : ArtinGalois.CuspidalOccurrence.IsHeckeCompatibleFactorisation D σ U' Uw' S hS A σw e') :
    ∃ e0 : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w)),
      ArtinGalois.CuspidalOccurrence.IsHeckeCompatibleFactorisation D σ U Uw S hS A σw e0 := by
  choose ew hew using hloc
  let eG : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] GeneralisedHeckeEigenspace₂ D U' σ S A D.β := (e D.β).ofSubmodules _ _ hGE
  let eT : (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w)) ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw' w)) :=
    PiTensorProduct.congr fun w : hS.toFinset => ew w.1
  refine ⟨eG.trans (e'.trans eT.symm), fun w t tw φ Tw hone hcomp hφ hTw y => ?_⟩
  have hsy : ∀ z, e D.β (((eG.trans (e'.trans eT.symm)).symm z : GeneralisedHeckeEigenspace₂ D U σ S A D.β) : HcV D U σ D.β) =
      (e'.symm (eT z) : HcV D U' σ D.β) := fun z => (e D.β).apply_symm_apply _
  obtain ⟨φ', hφ'⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U' Uw' S hLev' (g * t * g⁻¹)
  obtain ⟨Tw', hTw'⟩ := ArtinGaloisProofs.LocalIrreducibility.exists_isLocalHeckeOperator (σw w.1) (Uw' w.1) (hLev'.2.2.2.1 w.1).1 (hLev'.2.2.2.1 w.1).2
    (atW D w.1 g * tw * (atW D w.1 g)⁻¹)
  have hone' : ∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D (g * t * g⁻¹) w' = 1 := fun w' hw' => by
    rw [comp_conj, hone w' hw', mul_one, comp_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hcomp' : comp D (g * t * g⁻¹) w.1 = (atW D w.1 g * tw * (atW D w.1 g)⁻¹).val := by
    rw [comp_conj, hcomp, comp_val, Units.val_mul, Units.val_mul]
  apply (e D.β).injective
  rw [hHk D.β t φ φ' hφ hφ', hsy, hsy,
    he' w _ _ φ' Tw' hone' hcomp' hφ' hTw' (eT y)]
  exact congrArg (fun z => (e'.symm z : HcV D U' σ D.β))
    (map_update (fun w : hS.toFinset => ew w.1) w Tw Tw' (hew w.1 tw Tw Tw' hTw hTw') y).symm

end ArtinGaloisProofs.core2b
