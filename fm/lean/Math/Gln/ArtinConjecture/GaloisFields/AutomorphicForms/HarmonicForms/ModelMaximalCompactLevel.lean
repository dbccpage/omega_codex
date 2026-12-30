import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.NotIsobaricSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.UnitaryModel
import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.Transport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.TopCase
import Gln.ArtinConjecture.GaloisFields.Assembly.ZetaTower.Step
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.TotalWeightZero
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.Model
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField Filter CategoryTheory
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.WeightModelMaximalCompact
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel ArtinGaloisProofs.c1
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

theorem exists_model_of_level_le_maximalCompact (hP : ArtinGalois.CuspidalCohomologyInputs.CuspidalCohomologyHypothesesFlath) {B : Base} (D : Datum B) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V) (hσ : ArtinGalois.RCt.IsWt wt σ)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (S : Set (RamanujanSelberg.Pl D.K)) (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N)
    (hLev : Lev D U Uw S) (hK : ∀ w, Uw w ≤ RamanujanSelberg.KO w D.N) (hsph : Sph f.φ)
    (hsat : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) (hocc : ∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) :
    ∃ M : CohomologyModelData D Uw S A, M.l.ex = 0 ∧ ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k) := by
  have hWZ' := ArtinGalois.HarmonicCochainModel.wtZero2_holds D wt σ hσ U Uw S f A hn hLev hsph hsat hocc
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
  have f1mem : ∀ f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U, f.1 ∈ L.sub V := fun f k g => by
    rw [show (L.χ k).val = 1 from rfl, one_smul]; exact f.2 k.1 (hLK ▸ k.2) g
  have hc : ∀ p : {v // v ∉ S0} × Fin (n + 1),
      ArtinGalois.HarmonicCochainModel.thA D S0 (n + 1) A (MvPolynomial.X p) = ev D p.1.1 (p.2.val + 1) (A p.1.1) := fun p =>
    MvPolynomial.aeval_X _ _
  obtain ⟨i, hi0⟩ := hocc
  obtain ⟨x0, hx0, hx00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi0
  obtain ⟨E, hEb, hEc, hEt, -⟩ := exists_semilinear_cohomology_bijection D σ Wl e he U L a rfl hLK.le hLK.ge i
  have hop : ∀ p : {v // v ∉ S0} × Fin (n + 1), ∀ y, E (CohomologyEndomorphism₂ D U σ (opF D U σ (standardHeckeOperator D p.1.1 (p.2.val + 1))
      (hU ▸ standardHeckeOperator_hecke D Uw p.1.1 (hKO _ ((hS0' _).1 p.1.2)) (p.2.val + 1))) i y) = MvPolynomial.X p • E y :=
    fun p y => hEt _ _ (fun f g => by
      rw [heckeOpFunction_val]
      exact (congrFun (ArithmeticGroupCohomology.Level.Act.congr V (hsa p) (f1mem f)) g).symm) y
  have gi := gen_iff E hEb.1 hEc _ MvPolynomial.X (fun p => ev D p.1.1 (p.2.val + 1) (A p.1.1)) hop x0
  have hfun : (fun p : {v // v ∉ S0} × Fin (n + 1) => MvPolynomial.X p -
      MvPolynomial.C (ArtinGalois.HarmonicCochainModel.thA D S0 (n + 1) A (MvPolynomial.X p))) =
      fun p => MvPolynomial.X p - algebraMap ℂ (AutomorphicCohomology.TS S0 (n + 1)) (ev D p.1.1 (p.2.val + 1) (A p.1.1)) :=
    funext fun p => by rw [hc p]; rfl
  have hgen : E x0 ∈ (generalisedEigenspaceOfSystem (fun p => MvPolynomial.X p -
      MvPolynomial.C (ArtinGalois.HarmonicCochainModel.thA D S0 (n + 1) A (MvPolynomial.X p))) :
        Submodule (AutomorphicCohomology.TS S0 (n + 1)) (AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (n + 1)) i)) := by
    rw [hfun]
    refine gi.1 fun p => ?_
    exact (mem_GE_iff D U Uw hU S (fun w hw => hKO w hw) σ A i x0).1 hx0 p.1.1 ((hS0' _).1 p.1.2) p.2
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
      (AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (n + 1)) i) :=
    not_dies_ker_of_generalized_eigenvector _ (E x0) (fun h => hx00 (hEb.1 (h.trans (map_zero E).symm))) hgen
  have hni : ¬ ArtinGalois.RCt.IsIsobaricSystem (n + 1) 2 S0 (fun v j => ArtinGalois.HarmonicCochainModel.thA D S0 (n + 1) A (s v j)) :=
    no_iso hL1b D f hn hsph S0 A (fun w hw => hsat w ((hS0' w).1 hw)) _ fun v hv k hk => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
      rw [hsv v hv k h1 h2, hc]
      have e1 : k - 1 + 1 = k := by omega
      simp only [e1]
  obtain ⟨-, Pi, hPi, heig⟩ := hTop D.K (n + 1) hN0 (fun σ' hσ' => (hPar D.K (n + 1) hN0).2 σ' hσ') l.a (l.δ → ℂ)
    (AutomorphicCohomology.matRep Wl) L S0 (AutomorphicCohomology.TS S0 (n + 1)) a (ArtinGalois.HarmonicCochainModel.thA D S0 (n + 1) A) s i hIsWt hLev hs hnd hni
  obtain ⟨Zs, -, hcor, -⟩ := hArch AutomorphicCohomology.purN_proof AutomorphicCohomology.temperedPrincipalSeriesCochains_holds D.K n l u Pi hPi
  exact ⟨⟨n, rfl, S0, hS0, l, huni, u, L, rfl, hLev, a, hsa, a', ha', Wl, hWl, Pi, hPi, heig, Zs, hcor⟩, hex,
    fun τ k => by rw [hla]; rfl⟩

end ArtinGaloisProofs.WeightModelMaximalCompact
