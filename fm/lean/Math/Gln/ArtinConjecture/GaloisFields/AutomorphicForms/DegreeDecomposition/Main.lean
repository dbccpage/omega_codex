import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DegreeDecomposition.IntegralLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CuspSystemEveryDegree
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel ArtinGalois.CuspidalOccurrence

theorem comp_conj {B : Base} (D : Datum B) (g t : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) :
    comp D (g * t * g⁻¹) w = (ArithmeticGroupCohomology.localComponentGL w g * ArithmeticGroupCohomology.localComponentGL w t * (ArithmeticGroupCohomology.localComponentGL w g)⁻¹).val := by
  show (ArithmeticGroupCohomology.localComponentGL w (g * t * g⁻¹)).val = _
  rw [map_mul, map_mul, map_inv]

theorem transfer {B : Base} (D : Datum B) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (hL : LevConjH) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K)) (hS : S.Finite)
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hLev : Lev D U Uw S) (i : ℕ) (hne : GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥)
    (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N)
    (hint : ∀ U' Uw', Lev D U' Uw' S → (∀ w, Uw' w ≤ RamanujanSelberg.KO w D.N) → GeneralisedHeckeEigenspace₂ D U' σ S A i ≠ ⊥ →
      Concl D σ U' Uw' S hS A i σw) : Concl D σ U Uw S hS A i σw := by
  obtain ⟨g, U', Uw', -, hLev', hKO, -, ⟨e, hGE, heq⟩, hloc⟩ := hL D σ U Uw S A hLev
  have hne' : GeneralisedHeckeEigenspace₂ D U' σ S A i ≠ ⊥ := fun h => hne ((Submodule.eq_bot_iff _).2 fun x hx => by
    have hm : (e i : HcV D U σ i →ₗ[ℂ] HcV D U' σ i) x ∈ GeneralisedHeckeEigenspace₂ D U' σ S A i := hGE i ▸ ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at hm
    exact (e i).map_eq_zero_iff.1 hm)
  obtain ⟨M, _, _, e', he'⟩ := hint U' Uw' hLev' hKO hne'
  choose ew hew using fun w : hS.toFinset => hloc w.1 (σw w) (ArithmeticGroupCohomology.localComponentGL w.1 g) rfl
  let ee : GeneralisedHeckeEigenspace₂ D U σ S A i ≃ₗ[ℂ] GeneralisedHeckeEigenspace₂ D U' σ S A i := (e i).ofSubmodules _ _ (hGE i)
  let c := TensorProduct.congr (LinearEquiv.refl ℂ M)
    (PiTensorProduct.congr (R := ℂ) ew)
  refine ⟨M, inferInstance, inferInstance, (ee.trans e').trans c.symm, ?_⟩
  intro w t tw φ Tw hone hcomp hHk hTw y
  obtain ⟨φ', hφ'⟩ := globalHeckeOperatorExists_holds D σ U' Uw' S hLev' (g * t * g⁻¹)
  obtain ⟨Tw', hTw'⟩ := ArtinGaloisProofs.LocalIrreducibility.exists_isLocalHeckeOperator (σw w) (Uw' w) (hLev'.2.2.2.1 w).1 (hLev'.2.2.2.1 w).2
    (ArithmeticGroupCohomology.localComponentGL w.1 g * tw * (ArithmeticGroupCohomology.localComponentGL w.1 g)⁻¹)
  have htw : ArithmeticGroupCohomology.localComponentGL w.1 t = tw := Units.ext hcomp
  have hone' : ∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D (g * t * g⁻¹) w' = 1 := fun w' h => by
    have h1 : ArithmeticGroupCohomology.localComponentGL w' t = 1 := Units.ext (hone w' h)
    rw [comp_conj, h1, mul_one, mul_inv_cancel, Units.val_one]
  have hcomp' : comp D (g * t * g⁻¹) w.1 = (ArithmeticGroupCohomology.localComponentGL w.1 g * tw * (ArithmeticGroupCohomology.localComponentGL w.1 g)⁻¹).val := by
    rw [comp_conj, htw]
  have hc : c (TensorProduct.map LinearMap.id (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw)) y) =
      TensorProduct.map LinearMap.id (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw')) (c y) := by
    have hp : ∀ z, PiTensorProduct.congr (R := ℂ) ew (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw) z) =
        PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw') (PiTensorProduct.congr (R := ℂ) ew z) := by
      intro z
      induction z using PiTensorProduct.induction_on with
      | smul_tprod r v =>
        simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.congr_tprod]
        congr 2
        funext j
        rcases eq_or_ne j w with rfl | hj
        · simp [hew j tw Tw Tw' hTw hTw' (v j)]
        · simp [Function.update_of_ne hj]
      | add a b ha hb => simp only [map_add, ha, hb]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul m z => simp [c, hp z]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hcoe : ∀ z, e i ((((ee.trans e').trans c.symm).symm z) : HcV D U σ i) = (e'.symm (c z) : HcV D U' σ i) := fun z => by
    have h := congrArg Subtype.val (ee.apply_symm_apply (e'.symm (c z)))
    exact h
  apply (e i).injective
  rw [heq i t φ φ' hHk hφ', hcoe, hcoe, he' w _ _ φ' Tw' hone' hcomp' hφ' hTw', hc]

end ArtinGaloisProofs.CuspSystemEveryDegree

theorem ArtinGalois.Fam.degDecN_holds : ArtinGalois.Fam.DegDecN := by
  unfold ArtinGalois.Fam.DegDecN ArtinGalois.Fam.DegDec
  intro hP h1 h2a h2b h4 h3 hL hBS B D lam V _ _ σ hsig U Uw S f A hn hS hLev hSph hSat i hne σw hloc
  obtain ⟨wt, hσ⟩ := hBS D lam σ hsig
  exact ArtinGaloisProofs.CuspSystemEveryDegree.transfer D σ hL U Uw S hS A hLev i hne σw fun U' Uw' hLev' hKO hne' =>
    ArtinGaloisProofs.CuspSystemEveryDegree.concl_int h1 h2a h2b h4 h3 hP D wt σ hσ U' Uw' S f A hn hS hLev' hKO hSph hSat i hne' σw hloc
