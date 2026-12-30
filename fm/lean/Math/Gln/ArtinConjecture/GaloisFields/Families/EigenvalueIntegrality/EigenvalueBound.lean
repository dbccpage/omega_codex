import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.LowestWeightLattice
import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.CohomologyLattice
import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.LocalChoices
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.Integrality
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalEmbedding
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.EigenvalueIntegrality
open ArtinGalois.Fam.Intg
open ArtinGalois.Fam ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs
open DworkFamily.St (Ql)

lemma tprod_ne {ι : Type} [Fintype ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (x : ∀ i, M i) (hx : ∀ i, x i ≠ 0) : PiTensorProduct.tprod ℂ x ≠ 0 := by
  choose f hf using fun i => Module.Projective.exists_dual_ne_zero ℂ (hx i)
  intro h
  have := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap f)) h
  rw [PiTensorProduct.lift.tprod, map_zero] at this
  exact Finset.prod_ne_zero_iff.2 (fun i _ => hf i) (by simpa using this)

variable {B : Base} {D : Datum B}

lemma isMonotoneExponent_blockExponent {n j i : ℕ} : ArtinGaloisProofs.f43.IsBlockPositivePredicate (n := n) i (ArtinGaloisProofs.f43.pz j) := fun a b ha hb h => by
  simp only [ArtinGaloisProofs.f43.pz] at h ⊢; omega

set_option maxHeartbeats 800000 in
theorem core (h2 : ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) (hlat : LatFin) (W0 : BasicWeightData D) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N)
    (hsph : ArtinGalois.Aut.Sph f.φ) (hwt : HasWt (basic D) (hn ▸ f.φ)) (w : RamanujanSelberg.Pl D.K) (hp : D.LiesAbovePlaceSet₂ D.P w)
    (σs : ∀ w' : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w') D.N) (hl : ∀ w', ArtinGalois.Aut.Loc w' (hn ▸ f.φ) (σs w'))
    (S : Set (RamanujanSelberg.Pl D.K)) (hS : S.Finite) (hwS : w ∈ S) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
    (hA : ∀ w' ∉ S, RamanujanSelberg.Sat w' f.φ (A w'))
    (Uw : ∀ w' : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w'.adicCompletion D.K))) (hout : ∀ w' ∉ S, Uw w' = RamanujanSelberg.KO w' D.N)
    (hle : ∀ w', Uw w' ≤ RamanujanSelberg.KO w' D.N) (hop : ∀ w', IsOpen (Uw w' : Set (GL (Fin D.N) (w'.adicCompletion D.K))))
    (htf : ∃ w', ∀ k ∈ Uw w', ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1)
    (hvec : ∀ w' ∈ S, ∃ z : ArtinGalois.CohomologicalHeckeSystems.Fix (σs w') (Uw w'), z ≠ 0)
    (cc : ℕ) (ϖ : (LocalCorrespondence.lf w).Kˣ) (χw : (LocalCorrespondence.lf w).K →*₀ ℂ) (hcc : 1 ≤ cc) (hχ : IsChi cc ϖ χw)
    (i : ℕ) (v : (σs w).V) (e : ℂ) (hi : i < D.N) (hv : v ≠ 0) (hvE : v ∈ InvertiblePartEigenspace (σs w) (D.N - 1) cc ϖ χw)
    (hU : Uw w = VectorStabiliserInLevel (σs w) (D.N - 1) cc ϖ v) (he : e ≠ 0)
    (hG : GEv (hkJ (σs w) (D.N - 1) χw (lp i ϖ)) e v) :
    ArtinGalois.ParahoricJacquetModule.val B.iC (B.iC (lowestWeightEigenvalueDiag ⟨w, above_p hp⟩ (ϖ : w.adicCompletion D.K) i)) ≤ ArtinGalois.ParahoricJacquetModule.val B.iC e := by
  let U : Subgroup (FiniteAdelicGL₁₁ D) := ⨅ w', (Uw w').comap (atW D w')
  have hmem : ∀ g, g ∈ U ↔ ∀ w', atW D w' g ∈ Uw w' := fun g => by simp [U, Subgroup.mem_iInf]
  have hoc : ∀ w', IsOpen (Uw w' : Set (GL (Fin D.N) (w'.adicCompletion D.K))) ∧
      IsCompact (Uw w' : Set (GL (Fin D.N) (w'.adicCompletion D.K))) := fun w' => ⟨hop w', sub_compact D w' (hle w') (hop w')⟩
  have hP : ArtinGalois.CohomologicalHeckeSystems.IsProd D U Uw := by
    refine ⟨fun g => ?_, Filter.eventually_cofinite.2 (hS.subset fun w' hw' => ?_)⟩
    · rw [hmem]
      refine forall_congr' fun w' => ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
      rintro ⟨h, hh, e'⟩
      rwa [show atW D w' g = h from Units.ext e'.symm]
    · by_contra hc
      exact hw' (hout w' hc)
  have hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S := ⟨hP, hS, hout, hoc, htf⟩
  have hint : ∀ u ∈ U, IsIntegralAboveP (pPart D u) := fun u hu w' => (ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂ w'.1 _).1 (hle _ ((hmem u).1 hu w'.1))
  obtain ⟨hfg, hspan⟩ := hlat D W0 U Uw S hL hint
  let tw : GL (Fin D.N) (w.adicCompletion D.K) := lp i ϖ
  let t : FiniteAdelicGL₁₁ D := ArtinGaloisProofs.LocalElementExistence.locU w tw
  obtain ⟨φ, hφ⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D (complexWeightRep W0) U Uw S hL t
  have hfin : (MulAction.orbit (Uw w) (tw : GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w)).Finite :=
    ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite_loc _ (hoc w).1 (hoc w).2 _
  let Tw := tLoc (σ := σs w) (Uw w) tw hfin
  have hfix : ∀ z ∈ InvertiblePartEigenspace (σs w) (D.N - 1) cc ϖ χw, z ∈ ArtinGalois.CohomologicalHeckeSystems.Fix (σs w) (Uw w) := fun z hz => by
    rw [mem_Fix, hU]; exact apply_eq_self_of_mem_Ufix_of_mem_EJ hvE.1 hv hz.1
  have hN : D.N - 1 < D.N := by omega
  have hTw : ∀ z (hz : z ∈ InvertiblePartEigenspace (σs w) (D.N - 1) cc ϖ χw),
      (Tw ⟨z, hfix z hz⟩ : (σs w).V) = hkJ (σs w) (D.N - 1) χw (lp i ϖ) z := fun z hz => by
    rw [ArtinGaloisProofs.f43.lp_eq, heckeOperator_eq_stabiliser_sum hχ hcc hN isMonotoneExponent_blockExponent (fun a ha h => by simp only [ArtinGaloisProofs.f43.pz] at h; omega) hvE.1 hv hz.1]
    show (∑ᶠ h ∈ MulAction.orbit (Uw w) (tw : GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w), (σs w).π (Quotient.out h) z) = _
    rw [show tw = ArtinGaloisProofs.f43.dg ϖ (ArtinGaloisProofs.f43.pz i) from ArtinGaloisProofs.f43.lp_eq i ϖ, hU]
  obtain ⟨ε, hε⟩ := (h2 (basic D) (complexWeightRep W0) (sigOfV W0) U Uw S f A hn hS hL hsph hA).2.2 σs hl hwt
  choose x0 hx0 using fun w' : hS.toFinset => hvec w'.1 (hS.mem_toFinset.1 w'.2)
  let wS : hS.toFinset := ⟨w, hS.mem_toFinset.2 hwS⟩
  let Ψ : ArtinGalois.CohomologicalHeckeSystems.Fix (σs w) (Uw w) →ₗ[ℂ] HcV D U (complexWeightRep W0) D.β :=
    (Submodule.subtype _).comp (ε.symm.toLinearMap.comp ((PiTensorProduct.tprod ℂ).toLinearMap x0 wS))
  let T : Module.End ℂ (HcV D U (complexWeightRep W0) D.β) := ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂ D U (complexWeightRep W0) φ D.β
  have hT : ∀ z, T (Ψ z) = Ψ (Tw z) := fun z => by
    refine (hε wS t tw φ Tw (fun w' hw' => ArtinGaloisProofs.LocalElementExistence.map_localMatrixEmbedding_of_ne w w' hw' tw.val) (ArtinGaloisProofs.LocalElementExistence.map_localMatrixEmbedding_self w tw.val)
      hφ (tLoc_isLocalHeckeOperator _ _ _) (PiTensorProduct.tprod ℂ (Function.update x0 wS z))).trans ?_
    rw [PiTensorProduct.map_tprod]
    refine congrArg (fun y => ((ε.symm (PiTensorProduct.tprod ℂ y)) : HcV D U (complexWeightRep W0) D.β)) (funext fun a => ?_)
    by_cases ha : a = wS
    · subst ha; simp [wS]
    · simp [Function.update_of_ne ha]
  obtain ⟨m, hm⟩ := hG
  have hit : ∀ (m : ℕ) (z : (σs w).V) (hz : z ∈ InvertiblePartEigenspace (σs w) (D.N - 1) cc ϖ χw),
      (fun u => hkJ (σs w) (D.N - 1) χw (lp i ϖ) u - e • u)^[m] z = 0 → ((T - e • 1) ^ m) (Ψ ⟨z, hfix z hz⟩) = 0 := by
    intro m
    induction m with
    | zero =>
      intro z hz h
      simp only [Function.iterate_zero, id_eq] at h
      subst h
      exact map_zero Ψ
    | succ m ih =>
      intro z hz h
      rw [Function.iterate_succ_apply] at h
      have hz' : hkJ (σs w) (D.N - 1) χw (lp i ϖ) z - e • z ∈ InvertiblePartEigenspace (σs w) (D.N - 1) cc ϖ χw := by
        have h1 := ArtinGaloisProofs.f43.HJ_mem_invertiblePartEigenspace hχ hcc (isMonotoneExponent_blockExponent (j := i)) hz
        rw [← ArtinGaloisProofs.f43.heckeOperator_eq_leviHeckeOnRepresentation hχ.1 isMonotoneExponent_blockExponent, ← ArtinGaloisProofs.f43.lp_eq] at h1
        exact (ArtinGaloisProofs.f43.InvertibleEigenSubmodule (σs w) (D.N - 1) cc ϖ χw hχ.1).sub_mem h1
          ((ArtinGaloisProofs.f43.InvertibleEigenSubmodule (σs w) (D.N - 1) cc ϖ χw hχ.1).smul_mem e hz)
      rw [pow_succ, Module.End.mul_apply, ← ih _ hz' h]
      congr 1
      rw [LinearMap.sub_apply, hT, LinearMap.smul_apply, Module.End.one_apply, ← map_smul, ← map_sub]
      exact congrArg Ψ (Subtype.ext (by rw [Submodule.coe_sub, Submodule.coe_smul, hTw z hz]))
  have hne : Ψ ⟨v, hfix v hvE⟩ ≠ 0 := by
    intro h
    refine tprod_ne (Function.update x0 wS ⟨v, hfix v hvE⟩) (fun a => ?_) (ε.symm.injective ((Subtype.ext h).trans (map_zero ε.symm).symm))
    by_cases ha : a = wS
    · subst ha
      rw [Function.update_self]
      exact fun h => hv (congrArg Subtype.val h)
    · rw [Function.update_of_ne ha]; exact hx0 a
  obtain ⟨y, hy, hTy⟩ := exists_eigvec T e _ hne m (hit m v hvE hm)
  have hπ : IsUnif (D := D) (ϖ : w.adicCompletion D.K) := hχ.1
  have ht : ∀ z ∈ WeylModuleLattice (Zbp B) (WFb W0),
      (lowestWeightEigenvalueDiag ⟨w, above_p hp⟩ (ϖ : w.adicCompletion D.K) i)⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D t) z ∈ WeylModuleLattice (Zbp B) (WFb W0) := by
    intro z hz
    refine T_lat ⟨w, above_p hp⟩ _ hπ W0 i _ (fun w' hw' => ?_) ?_ z hz
    · exact Units.ext (ArtinGaloisProofs.LocalElementExistence.map_localMatrixEmbedding_of_ne w w'.1 (fun h => hw' (Subtype.ext h)) tw.val)
    · refine (ArtinGaloisProofs.LocalElementExistence.map_localMatrixEmbedding_self w tw.val).trans ?_
      show (lp i ϖ : GL (Fin D.N) (LocalCorrespondence.lf w).K).val = _
      rw [ArtinGaloisProofs.f43.lp_eq, ArtinGaloisProofs.f43.uniformizerDiagonal_val₂]
      refine congrArg Matrix.diagonal (funext fun r => ?_)
      by_cases hr : r.val < i <;> simp [ArtinGaloisProofs.f43.dv, ArtinGaloisProofs.f43.pz, hr]
  exact val_le _ hfg hspan T _ (by simpa using lowestWeightEigenvalueDiag_ne ⟨w, above_p hp⟩ _ hπ i) (smul_hecke_mem_cohomologyLattice W0 hint ht hφ D.β) e he y hy hTy

end ArtinGaloisProofs.EigenvalueIntegrality
