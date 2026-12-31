import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.NotIsobaricSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.UnitaryModel
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.WeightSumZeroFixedRank
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.TopCase
import Gln.ArtinConjecture.GaloisFields.Assembly.ZetaTower.Step
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField Filter CategoryTheory
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
open AutomorphicCohomology.DoubleCosetOrbitIsotypic (cmp_loc cmp_loc_ne)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.c1
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

theorem modelExistsIntegralLevel_of_wtZero2 (hWZ : WtZero2) : ModelExistsIntegralLevel := by
  unfold ModelExistsIntegralLevel
  intro hP B D wt V _ _ σ hσ U Uw S f A hn hLev hK hsph hsat hocc
  have hWZ' := hWZ D wt σ hσ U Uw S f A hn hLev hsph hsat hocc
  obtain ⟨n, hB⟩ : ∃ n, B.p = n + 1 := ⟨B.p - 1, by have := B.h7; omega⟩
  cases B
  subst hB
  obtain ⟨⟨⟨hA2o, hFrN, hPar, hL1b, hGN, hCoh, hArch, hWig, hPsi⟩, hHWD, hCusp, hVec, hWtN, hSphEx⟩, -⟩ := hP
  obtain ⟨⟨hmem, -⟩, hSf, hKO, hoc, -⟩ := hLev
  have hU : U = prodGL Uw := SetLike.ext fun g => by
    rw [hmem, ArtinGaloisProofs.l1a.mem_prod]
    refine forall_congr' fun w => ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨h, hh, e⟩
    rwa [show localComponentGL w g = h from Units.ext e.symm]
  let S0 : Finset (RamanujanSelberg.Pl D.K) := hSf.toFinset
  have hS0 : (S0 : Set (RamanujanSelberg.Pl D.K)) = S := hSf.coe_toFinset
  have hS0' : ∀ v, v ∉ S0 ↔ v ∉ S := fun v => by simp [S0]
  have hmap : ∀ w, (Uw w).map (cG (rfl : n + 1 = n + 1) (w.adicCompletion D.K)) = Uw w := fun w => by
    rw [cG_id]; exact Subgroup.map_id _
  let L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa D.K (n + 1)) :=
    ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodGL fun w => (Uw w).map (cG (rfl : n + 1 = n + 1) (w.adicCompletion D.K)))
  have hLK : L.K = U := by
    show ArithmeticGroupCohomology.prodGL (fun w => (Uw w).map (cG (rfl : n + 1 = n + 1) (w.adicCompletion D.K))) = U
    simp only [hmap]; exact hU.symm
  have hIsLev : ArithmeticGroupCohomology.IsLev (fun w => (Uw w).map (cG (rfl : n + 1 = n + 1) (w.adicCompletion D.K))) := by
    refine ⟨fun w => ?_, hSf.subset fun w hw => ?_⟩
    · simp only [hmap]; exact ⟨(hoc w).1, (hK w).trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.le⟩
    · by_contra h
      exact hw (show (Uw w).map _ = _ by rw [hmap, hKO w h, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL])
  have hJ : ∀ w ∉ S0, (Uw w).map (cG (rfl : n + 1 = n + 1) (w.adicCompletion D.K)) = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) :=
    fun w hw => by rw [hmap, hKO w ((hS0' w).1 hw), RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  have hLev : ArtinGalois.RCt.IsLevelOutsideGL L S0 := ⟨⟨_, hIsLev, rfl, hJ⟩, ⟨_, hIsLev, hJ, fun _ _ => rfl⟩⟩
  obtain ⟨l, e, hla, huni, he'⟩ := uni_model hHWD wt σ hσ
  obtain ⟨⟨Wl, -, hWl⟩, -⟩ := (hHWD D.K (n + 1)).2 l
  have he : ∀ γ v, e (σ γ v) = AutomorphicCohomology.matRep Wl γ (e v) := fun γ v => funext fun p => by
    rw [he' γ v p]
    show _ = (Wl γ *ᵥ e v) p
    rw [hWl]
    rfl
  have hex : l.ex = 0 := by
    unfold ArtinGalois.RCt.WeightWithModels.ex
    rw [hla, hWZ', zero_div]
  obtain ⟨groupStructure₂, lgf, hGNl⟩ := hGN D.K n
  letI := groupStructure₂
  letI := lgf
  let u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l := (hGNl l huni).some
  obtain ⟨⟨a, hsa⟩, -⟩ := hSphEx D.K (n + 1) L S0 hLev
  obtain ⟨-, -, -, hT⟩ := hCoh AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds D.K n l u L S0 hLev
  obtain ⟨a', ha', -⟩ := hT _ a
  have hLeq : L = ArithmeticGroupCohomology.Level.triv ℂ (prodGL Uw) := by simp only [L, hmap]
  have f1mem : ∀ f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U, f.1 ∈ L.sub V := fun f k g => by
    rw [show (L.χ k).val = 1 from rfl, one_smul]; exact f.2 k.1 (hLK ▸ k.2) g
  have hc : ∀ p : {v // v ∉ S0} × Fin (n + 1),
      ArtinGalois.HarmonicCochainModel.thA D S0 (n + 1) A (MvPolynomial.X p) = ev D p.1.1 (p.2.val + 1) (A p.1.1) := fun p =>
    MvPolynomial.aeval_X _ _
  have bridge : ∀ i, ∃ E : HcV D U σ i →+ AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (n + 1)) i,
      Function.Bijective E ∧ (∀ (c : ℂ) x, E (c • x) = algebraMap ℂ (AutomorphicCohomology.TS S0 (n + 1)) c • E x) ∧
      (∀ x, x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i ↔ E x ∈ (generalisedEigenspaceOfSystem (fun p => MvPolynomial.X p -
        MvPolynomial.C (ArtinGalois.HarmonicCochainModel.thA D S0 (n + 1) A (MvPolynomial.X p))) :
          Submodule (AutomorphicCohomology.TS S0 (n + 1)) (AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (n + 1)) i))) ∧
      ∀ w ∈ S, ∀ (t : FiniteAdelicGL₁₁ D) (tw : GL (Fin D.N) (w.adicCompletion D.K)) (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)),
        (∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w → comp D t w' = 1) → comp D t w = tw.val → IsDoubleCosetHeckeOperator₃ D U σ t φ →
        ∃ ψ : AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (n + 1)) ⟶ AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (n + 1)),
          (∀ f g, ArithmeticGroupCohomology.Fn.val (a := a) (ψ.hom f) g = ArithmeticGroupCohomology.transl _ (dbl ℂ (localToAdelicGL w)
            ((Uw w).map (cG (rfl : n + 1 = n + 1) (w.adicCompletion D.K))) (cG (rfl : n + 1 = n + 1) _ tw))
              (ArithmeticGroupCohomology.Fn.val (a := a) f) g) ∧
          ∀ x, E (CohomologyEndomorphism₂ D U σ φ i x) =
            ((groupCohomology.functor (AutomorphicCohomology.TS S0 (n + 1)) (ArithmeticGroupCohomology.GLq D.K (n + 1)) i).map ψ).hom (E x) := by
    intro i
    obtain ⟨E, hEb, hEc, hEt, hEn⟩ := exists_semilinear_cohomology_bijection D σ Wl e he U L a rfl hLK.le hLK.ge i
    refine ⟨E, hEb, hEc, fun x => ?_, fun w hw t tw φ h1 h2 hφ => ?_⟩
    · have hop : ∀ p : {v // v ∉ S0} × Fin (n + 1), ∀ y, E (CohomologyEndomorphism₂ D U σ (opF D U σ (standardHeckeOperator D p.1.1 (p.2.val + 1))
          (hU ▸ standardHeckeOperator_hecke D Uw p.1.1 (hKO _ ((hS0' _).1 p.1.2)) (p.2.val + 1))) i y) = MvPolynomial.X p • E y :=
        fun p y => hEt _ _ (fun f g => by
          rw [heckeOpFunction_val]
          exact (congrFun (ArithmeticGroupCohomology.Level.Act.congr V (hsa p) (f1mem f)) g).symm) y
      have gi := gen_iff E hEb.1 hEc _ MvPolynomial.X (fun p => ev D p.1.1 (p.2.val + 1) (A p.1.1)) hop x
      have hfun : (fun p : {v // v ∉ S0} × Fin (n + 1) => MvPolynomial.X p -
          MvPolynomial.C (ArtinGalois.HarmonicCochainModel.thA D S0 (n + 1) A (MvPolynomial.X p))) =
          fun p => MvPolynomial.X p - algebraMap ℂ (AutomorphicCohomology.TS S0 (n + 1)) (ev D p.1.1 (p.2.val + 1) (A p.1.1)) :=
        funext fun p => by rw [hc p]; rfl
      rw [hfun, mem_GE_iff D U Uw hU S (fun w hw => hKO w hw) σ A i x]
      refine Iff.trans ?_ gi
      constructor
      · intro h p
        exact h p.1.1 ((hS0' _).1 p.1.2) p.2
      · intro h w hw j
        exact h (⟨w, (hS0' w).2 hw⟩, j)
    · have ht : t = localToAdelicGL w tw := t_loc D h1 h2
      subst ht
      have hfin := orb_fin' w (Uw w) (hoc w).1 (hoc w).2 tw
      have hd : dbl ℂ (localToAdelicGL w) (Uw w) tw ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).hecke := hU ▸ dbl_hecke Uw w tw hfin
      have hφ' : φ = opF D U σ _ hd :=
        heckeOperator_eq_of_coset_eq D U hφ (fun f g => hecke_doubleCoset_sum_eq Uw w tw hfin U (fun g => by rw [hU]) f.1 f.2 g) rfl
      have hkR : dbl ℂ (localToAdelicGL w) ((Uw w).map (cG (rfl : n + 1 = n + 1) (w.adicCompletion D.K)))
          (cG (rfl : n + 1 = n + 1) _ tw) = dbl ℂ (localToAdelicGL w) (Uw w) tw := by
        rw [cG_id, Subgroup.map_id, MonoidHom.id_apply]
      have hdL : dbl ℂ (localToAdelicGL w) (Uw w) tw ∈ L.hecke := hLeq ▸ dbl_hecke Uw w tw hfin
      have hcm : ∀ t, a.op t * dbl ℂ (localToAdelicGL w) (Uw w) tw - dbl ℂ (localToAdelicGL w) (Uw w) tw * a.op t ∈ L.ideal :=
        comm_all a _ hdL fun p => comm_congr' hdL (hsa p)
          (dbl_comm (fun h => (hS0' _).1 p.1.2 (by rw [h]; exact hw)) _ _ (ArtinGaloisProofs.l1a.orb_fin _ _ (ArtinGaloisProofs.l1a.heckeElement_offDiag_eq_zero _ _)) _ _ hfin)
      refine ⟨opR a (AutomorphicCohomology.matRep Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (n + 1)) _ hdL hcm, fun f g => ?_, fun x => ?_⟩
      · rw [coeffHeckeOp_val, hkR]
      · rw [hφ']
        refine hEn _ _ (fun f g => ?_) x
        rw [coeffHeckeOp_val]
        exact ArtinGaloisProofs.l1a.transl_lin e.toLinearMap _ f.1 g
  obtain ⟨i0, hi0⟩ := hocc
  obtain ⟨x0, hx0, hx00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi0
  obtain ⟨E0, hE0b, -, hE0g, -⟩ := bridge i0
  have hTop : ArtinGalois.RCt.TopOf :=
    ArtinGalois.ArchimedeanStandardDatum.topOfOf_holds ⟨hHWD, hGN, hCusp, hCoh, hWtN, hArch, hVec, ArtinGalois.ArchimedeanStandardDatum.zStep_holds⟩ hWig hPsi
  have hN0 : 0 < n + 1 := Nat.succ_pos n
  let s : RamanujanSelberg.Pl D.K → ℕ → AutomorphicCohomology.TS S0 (n + 1) := fun v j =>
    if h : v ∉ S0 ∧ 1 ≤ j ∧ j ≤ n + 1 then MvPolynomial.X (⟨v, h.1⟩, ⟨j - 1, by omega⟩) else 0
  have hsv : ∀ v (hv : v ∉ S0) j (h1 : 1 ≤ j) (h2 : j ≤ n + 1),
      s v j = MvPolynomial.X (⟨v, hv⟩, ⟨j - 1, by omega⟩) := fun v hv j h1 h2 => by
    simp only [s, dif_pos (⟨hv, h1, h2⟩ : v ∉ S0 ∧ 1 ≤ j ∧ j ≤ n + 1)]
  have hs : ∀ v ∉ S0, ∀ j ∈ Finset.Icc 1 (n + 1), ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j) := fun v hv j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    have := hsa (⟨v, hv⟩, ⟨j - 1, by omega⟩)
    rw [hsv v hv j h1 h2]
    have e1 : j - 1 + 1 = j := by omega
    simp only [e1] at this
    exact this
  have hIsWt : ArtinGalois.RCt.IsWt l.a (AutomorphicCohomology.matRep Wl) := ⟨l, LinearEquiv.refl ℂ _, rfl, fun γ v p => by
    show (Wl γ *ᵥ v) p = _
    rw [hWl]
    rfl⟩
  have hnd : ¬ ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker (ArtinGalois.HarmonicCochainModel.thA D S0 (n + 1) A))
      (AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (n + 1)) i0) :=
    not_dies_ker_of_generalized_eigenvector _ (E0 x0) (fun h => hx00 (hE0b.1 (h.trans (map_zero E0).symm))) ((hE0g x0).1 hx0)
  have hni : ¬ ArtinGalois.RCt.IsIsobaricSystem (n + 1) 2 S0 (fun v j => ArtinGalois.HarmonicCochainModel.thA D S0 (n + 1) A (s v j)) :=
    no_iso hL1b D f hn hsph S0 A (fun w hw => hsat w ((hS0' w).1 hw)) _ fun v hv k hk => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
      rw [hsv v hv k h1 h2, hc]
      have e1 : k - 1 + 1 = k := by omega
      simp only [e1]
  obtain ⟨-, Pi, hPi, heig⟩ := hTop D.K (n + 1) hN0 (fun σ' hσ' => (hPar D.K (n + 1) hN0).2 σ' hσ') l.a (l.δ → ℂ)
    (AutomorphicCohomology.matRep Wl) L S0 (AutomorphicCohomology.TS S0 (n + 1)) a (ArtinGalois.HarmonicCochainModel.thA D S0 (n + 1) A) s i0 hIsWt hLev hs hnd hni
  obtain ⟨Zs, -, hcor, -⟩ := hArch AutomorphicCohomology.purN_proof AutomorphicCohomology.temperedPrincipalSeriesCochains_holds D.K n l u Pi hPi
  refine ⟨⟨n, rfl, S0, hS0, l, huni, u, L, rfl, hLev, a, hsa, a', ha', Wl, hWl, Pi, hPi, heig, Zs, hcor⟩, hex,
    fun i => ?_⟩
  obtain ⟨E, hEb, hEc, hEg, hEh⟩ := bridge i
  exact ⟨E, hEb.1, hEc, hEg, fun y _ => hEb.2 y, hEh⟩
end ArtinGaloisProofs.c1
