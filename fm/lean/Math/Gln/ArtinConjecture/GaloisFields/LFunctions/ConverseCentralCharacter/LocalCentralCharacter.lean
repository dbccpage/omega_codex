import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseCentralCharacter.FiniteDeterminant
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
namespace ArtinGaloisProofs.ConverseArchimedeanParameters

theorem det_eq_trace_of_size_one {m : ℕ} (hm : m = 1) (B : Matrix (Fin m) (Fin m) ℂ) : B.det = B.trace := by
  subst hm; simp [Matrix.trace]

theorem key (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (x : Pt) {N m : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ N) (W : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ m) (hm : m = 1)
    (hN : 0 < N) (hdim : parameterDim (l := locOf x) V.par = N) (hdet : ∀ w, (V.ρ w).det = (W.ρ w).det) (χ : Hecke x.k)
    (hWP : W.par = χ.cusp.par x) (ψ : AddChar x.K Circle) (hψ : GoodPsi x ψ) (D : Multiset (Cl x))
    (hD : IsLocalDatumOfParameter x ψ V.par D) : ccM (D.bind supp) = χ.loc x.v := by
  obtain ⟨a, ⟨m', ρ, g, c, -⟩, sq⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_isGenericClass_subquotient (L := D.toList) hψ
    (fun a ha => (hD.1 a (Multiset.mem_toList.1 ha)).1) (fun a ha => (hD.1 a (Multiset.mem_toList.1 ha)).2)
  have eL : (D.toList.map dm).sum = (D.map dm).sum := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have s : supp (cl ρ) = D.bind supp := by
    rw [c, sq.supp, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]; rfl
  have dpos : 0 < dm (cl ρ) := by
    rw [c, sq.dim.1, eL]
    have := hD.2.1
    unfold BaseChangeAndInduction.rk at this
    rw [this, hdim]; exact hN
  have e : ch V.ρ = chP x (rec' x (Fin m') ρ) := by
    rw [LocalLanglandsCorrespondence.recs.paramChar_rec_eq_sum_support S g, s, hD.2.2.2.2.1, LocalCoefficients.wlf.par.chP]
  have hcc := ((LocalCoefficients.recs S).1 x).cc (Fin m') ρ (BaseChangeAndInduction.cc (cl ρ)) N V.ρ g (BaseChangeAndInduction.cc_spec g) V.smooth e
  have hχ : ∀ w : x.W, ((χ.loc x.v (weilReciprocityMap x w) : ℂˣ) : ℂ) = (W.ρ w).det := fun w => by
    rw [← LocalCoefficients.Lift.chP_parQ_eq_recL x (χ.loc_cont x.v) w, ← AutomorphicRepresentationsGL.Hecke.par_cusp LocalCoefficients.locF_holds (LocalCoefficients.ht S) x χ, ← hWP,
      LocalCoefficients.wlf.par.chP, det_eq_trace_of_size_one hm, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ w.2]
  rw [← s, BaseChangeAndInduction.multisetCentralChar_support dpos]
  ext y
  obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj x y
  rw [← hcc w, hdet w, hχ w]

theorem finDet_holds : FinDet := by
  unfold FinDet
  intro L2 _ _ _ _ _ a ε r hL k _ F _ _ σ v N m V W χ P hm hN hV hW hdet hsm hdim D hD hs
  have S := L2.auxiliaryHypotheses₃.sch
  have hex : ∃ (M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v)) (_ : M.pt = WeilDeligneDictionary.ptOf σ v), WeilDeligneDictionary.Ext' σ M := by
    by_contra hno
    push Not at hno
    have any : ∀ φ, WeilDeligneDictionary.FinPar σ v W φ := fun φ M h hE => absurd hE (hno M h)
    have d1 := (((L2.auxiliaryHypotheses₃.df.ex k F σ v m).2 W).2 0 (any 0)).1
    simp [SymmetricPowerDeduction.Loc.parameterDim] at d1
    omega
  obtain ⟨M, hMpt, hE⟩ := hex
  have hVP := hV M hMpt hE
  have hWP := hW M hMpt hE
  cases M with
  | mk pt c tp ι alg ind θ eq deg q sm =>
    dsimp only at hMpt
    subst hMpt
    have eV : (LocalCorrespondence.LocalFieldModel.fl ⟨_, c, tp, ι, alg, ind, θ, eq, deg, q, sm⟩ V).par = P := hVP
    have eW : (LocalCorrespondence.LocalFieldModel.fl ⟨_, c, tp, ι, alg, ind, θ, eq, deg, q, sm⟩ W).par =
        χ.cusp.par (ptV k (AutomorphicRepresentationsGL.plE σ v)) := hWP
    exact key S (WeilDeligneDictionary.ptOf σ v) (LocalCorrespondence.LocalFieldModel.fl ⟨_, c, tp, ι, alg, ind, θ, eq, deg, q, sm⟩ V)
      (LocalCorrespondence.LocalFieldModel.fl ⟨_, c, tp, ι, alg, ind, θ, eq, deg, q, sm⟩ W) hm hN (by rw [eV]; exact hdim)
      (fun w => hdet (θ.symm w)) χ eW (ψv (AutomorphicRepresentationsGL.plE σ v)) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good _) D (by rw [eV]; exact hD)

end ArtinGaloisProofs.ConverseArchimedeanParameters
