import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DegreeDecomposition.LinearAlgebra
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CompactEigenclasses.EigensystemAssemblyLemmas
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.Burnside.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Irreducibility
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.CuspSystemEveryDegree
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel ArtinGalois.CuspidalOccurrence
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

def Concl {B : Base} (D : Datum B) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K)) (hS : S.Finite)
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (i : ℕ) (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (e : GeneralisedHeckeEigenspace₂ D U σ S A i ≃ₗ[ℂ] M ⊗[ℂ] (⨂[ℂ] w : hS.toFinset, ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w))),
      ∀ (w : hS.toFinset) (t : FiniteAdelicGL₁₁ D) (tw : GL (Fin D.N) (w.1.adicCompletion D.K))
        (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ))
        (Tw : ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w) →ₗ[ℂ] ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w)),
        (∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D t w' = 1) → comp D t w.1 = tw.val → IsDoubleCosetHeckeOperator₃ D U σ t φ →
        IsLocalHeckeOperator (σw w) (Uw w) tw Tw → ∀ y,
          CohomologyEndomorphism₂ D U σ φ i (e.symm y : HcV D U σ i) =
            (e.symm (TensorProduct.map LinearMap.id (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw)) y) :
              HcV D U σ i)

theorem emb_int (h1 : ModelExistsIntegralLevel) (h2a : C2a) (h2b : C2b) (h4 : C4z) (h3 : C3d) (hP : CuspidalCohomologyHypothesesFlath)
    {B : Base} (D : Datum B) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (hσ : ArtinGalois.RCt.IsWt wt σ) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
    (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N) (hS : S.Finite) (hLev : Lev D U Uw S)
    (hKO : ∀ w, Uw w ≤ RamanujanSelberg.KO w D.N) (hSph : Sph f.φ) (hSat : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) (i : ℕ)
    (hne : GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N)
    (hloc : ∀ w, Loc w (hn ▸ f.φ) (σw w)) :
    ∃ (M' : Type) (_ : AddCommGroup M') (_ : Module ℂ M')
      (G : GeneralisedHeckeEigenspace₂ D U σ S A i →ₗ[ℂ] M' ⊗[ℂ] (⨂[ℂ] w : hS.toFinset, ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w))),
      Function.Injective G ∧
      ∀ (w : hS.toFinset) t tw φ Tw, (∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D t w' = 1) →
        comp D t w.1 = tw.val → IsDoubleCosetHeckeOperator₃ D U σ t φ → IsLocalHeckeOperator (σw w) (Uw w) tw Tw → ∀ x : GeneralisedHeckeEigenspace₂ D U σ S A i,
        ∃ hmem : CohomologyEndomorphism₂ D U σ φ i x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i, G ⟨_, hmem⟩ = op1 M' w Tw (G x) := by
  obtain ⟨M, hex, hE⟩ := h1 hP D wt σ hσ U Uw S f A hn hLev hKO hSph hSat ⟨i, hne⟩
  obtain ⟨hstab, hiso⟩ := h3 hP D U Uw S A M f hn hS hex hLev hSph hSat i
  obtain ⟨E, Einj, Esm, Eiff, -, Ehk⟩ := hE i
  obtain ⟨infl, iinj, imap, -, ihk⟩ := h4 hP D Uw S A M hex i
  obtain ⟨cl, hr, hcl, hhr, hlin, hinj3, hmap3, hhk3⟩ := h2a hP D Uw S A M i
  have hsurj3 := h2b hP D Uw S A M i cl hr hcl hhr
  obtain ⟨M', _, _, e3, he3⟩ := hiso σw hloc
  have h0 : cl (hr 0) = 0 := by
    have h := hlin 0 (zero_mem _) 0 (zero_mem _) 1
    rw [smul_zero, add_zero, map_one, one_smul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have ex : ∀ x : GeneralisedHeckeEigenspace₂ D U σ S A i, ∃ y : X3 M i, cl (hr y) = infl (E x) := fun x => by
    obtain ⟨y, hy, h⟩ := hsurj3 _ (imap _ ((Eiff x).1 x.2))
    exact ⟨⟨y, hy⟩, h⟩
  let Φ0 : GeneralisedHeckeEigenspace₂ D U σ S A i → X3 M i := fun x => Classical.choose (ex x)
  have hΦ : ∀ x, cl (hr (Φ0 x)) = infl (E x) := fun x => Classical.choose_spec (ex x)
  have uniq : ∀ y y' : X3 M i, cl (hr y) = cl (hr y') → y = y' := fun y y' h =>
    Subtype.ext (hinj3 y.2 y'.2 h)
  let Φ : GeneralisedHeckeEigenspace₂ D U σ S A i →ₗ[ℂ] X3 M i :=
    { toFun := Φ0
      map_add' := fun x x' => uniq _ _ (by
        have h := hlin _ (Φ0 x).2 _ (Φ0 x').2 1
        rw [one_smul, map_one, one_smul] at h
        rw [hΦ]
        simp only [Submodule.coe_add]
        rw [h, hΦ, hΦ, map_add, map_add])
      map_smul' := fun c x => uniq _ _ (by
        have h := hlin _ (Φ0 x).2 0 (zero_mem _) c
        rw [add_zero, h0, add_zero] at h
        rw [hΦ, RingHom.id_apply]
        simp only [Submodule.coe_smul]
        rw [h, hΦ, Esm, map_smul]) }
  have inj : Function.Injective Φ := fun x x' h => by
    have h' : infl (E x) = infl (E x') := by rw [← hΦ, ← hΦ]; exact congrArg (fun y : X3 M i => cl (hr y)) h
    exact Subtype.ext (Einj (iinj ((Eiff x).1 x.2) ((Eiff x').1 x'.2) h'))
  let G := e3.toLinearMap ∘ₗ Φ
  have key : ∀ (w : hS.toFinset) t tw φ Tw, (∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D t w' = 1) →
      comp D t w.1 = tw.val → IsDoubleCosetHeckeOperator₃ D U σ t φ → IsLocalHeckeOperator (σw w) (Uw w) tw Tw → ∀ x : GeneralisedHeckeEigenspace₂ D U σ S A i,
      ∃ hmem : CohomologyEndomorphism₂ D U σ φ i x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i, G ⟨_, hmem⟩ = op1 M' w Tw (G x) := by
    intro w t tw φ Tw hone hcomp hHk hTw x
    have hwS : w.1 ∈ S := (Set.Finite.mem_toFinset hS).1 w.2
    obtain ⟨ψ, hψ, hEψ⟩ := Ehk w.1 hwS t tw φ hone hcomp hHk
    obtain ⟨ψ', hψ', hiψ⟩ := ihk w.1 hwS tw ψ hψ
    have hEx : E x ∈ X1 M i := (Eiff _).1 x.2
    have hmem : CohomologyEndomorphism₂ D U σ φ i x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i := by
      rw [Eiff, hEψ]; exact ArtinGaloisProofs.core2.map_mem_generalisedEigenspace _ _ hEx
    refine ⟨hmem, ?_⟩
    obtain ⟨y1, hy1v⟩ : ∃ y1 : X3 M i, (y1 : M.u.M.Y) = M.u.M.π.asAlgebraHom (hkG M w.1 tw) (Φ0 x) :=
      ⟨⟨_, hstab w.1 hwS tw _ (Φ0 x).2⟩, rfl⟩
    have a1 : cl (hr (M.u.M.π.asAlgebraHom (hkG M w.1 tw) (Φ0 x))) = opG M ψ' i (cl (hr (Φ0 x))) :=
      hhk3 w.1 hwS tw ψ' hψ' _ (Φ0 x).2
    have a2 : cl (hr (Φ0 x)) = infl (E x) := hΦ _
    have a4 : infl (opW M ψ i (E x)) = opG M ψ' i (infl (E x)) := hiψ _ hEx
    have a5 : cl (hr (Φ0 ⟨_, hmem⟩)) = infl (E (CohomologyEndomorphism₂ D U σ φ i x)) := hΦ _
    have hΦ1 : Φ0 ⟨_, hmem⟩ = y1 := uniq _ _
      (a5.trans ((congrArg infl (hEψ _)).trans (a4.trans ((congrArg (opG M ψ' i) a2.symm).trans
        (a1.symm.trans (congrArg (fun z => cl (hr z)) hy1v.symm))))))
    show e3 (Φ0 ⟨_, hmem⟩) = op1 M' w Tw (e3 (Φ0 x))
    rw [hΦ1]
    exact he3 w tw Tw hTw (Φ0 x) y1 hy1v
  exact ⟨M', inferInstance, inferInstance, G, e3.injective.comp inj, key⟩

theorem concl_int (h1 : ModelExistsIntegralLevel) (h2a : C2a) (h2b : C2b) (h4 : C4z) (h3 : C3d) (hP : CuspidalCohomologyHypothesesFlath)
    {B : Base} (D : Datum B) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (hσ : ArtinGalois.RCt.IsWt wt σ) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
    (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N) (hS : S.Finite) (hLev : Lev D U Uw S)
    (hKO : ∀ w, Uw w ≤ RamanujanSelberg.KO w D.N) (hSph : Sph f.φ) (hSat : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) (i : ℕ)
    (hne : GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N)
    (hloc : ∀ w, Loc w (hn ▸ f.φ) (σw w)) : Concl D σ U Uw S hS A i σw := by
  obtain ⟨M', _, _, G, Ginj, key⟩ := emb_int h1 h2a h2b h4 h3 hP D wt σ hσ U Uw S f A hn hS hLev hKO hSph hSat i hne σw hloc
  have := fun w => ArtinGaloisProofs.p2.fix_fd hP D U Uw S f hn σw hLev hSph hloc w
  obtain ⟨M'', _, _, e, he⟩ := decomp (fun w B => burnsideSubalgebraEqTop_holds _ B) (GeneralisedHeckeEigenspace₂ D U σ S A i) G Ginj
    (fun w F Tw => ∃ t tw φ, (∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D t w' = 1) ∧ comp D t w.1 = tw.val ∧
      IsDoubleCosetHeckeOperator₃ D U σ t φ ∧ IsLocalHeckeOperator (σw w) (Uw w) tw Tw ∧ F = fun x => CohomologyEndomorphism₂ D U σ φ i x)
    (fun w F Tw ⟨t, tw, φ, h1, h2, h3, h4, hF⟩ x => by subst hF; exact key w t tw φ Tw h1 h2 h3 h4 x)
    (fun w W hW => locIrr_holds _ _ (σw w) (Uw w) (hLev.2.2.2.1 w).1 (hLev.2.2.2.1 w).2 W fun tw Tw hT =>
      have ⟨t, ht1, ht2⟩ := ArtinGaloisProofs.p2.loc_emb D w.1 tw
      have ⟨φ, hφ⟩ := globalHeckeOperatorExists_holds D σ U Uw S hLev t
      hW _ Tw ⟨t, tw, φ, ht2, ht1, hφ, hT, rfl⟩)
  exact ⟨M'', inferInstance, inferInstance, e,
    fun w t tw φ Tw h1 h2 h3 h4 y => he w _ Tw ⟨t, tw, φ, h1, h2, h3, h4, rfl⟩ y⟩

end ArtinGaloisProofs.CuspSystemEveryDegree
