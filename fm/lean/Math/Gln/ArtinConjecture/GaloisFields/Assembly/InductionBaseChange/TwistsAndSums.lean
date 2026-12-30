import Gln.ArtinConjecture.GaloisFields.Assembly.InductionBaseChange.TwistedFamilies
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.WeilDeligneInductionCongruence
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.TwistedParameterFamily
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LocalFieldBasicFacts (twistWeilDeligne₂)
open ArchimedeanLanglandsParameter (W tw)
open WeilDeligneDictionary (FinPar)
open AdmissibleField.In (atEm)
open AutomorphicRepComparison (FamPar InfPar sumParameterFamily famC)
open ArchimedeanWeilGroup (Cls trR trC)
open ArtinGalois.Par (IsSameParameterFamily)
open ArtinGaloisProofs.ParameterInductionRestriction (rd cls_re cls_co traceReal_sum traceComplex_sum)

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K)

theorem isReal_comp (τ : K →+* ℂ) :
    (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal ↔ (InfinitePlace.mk τ).IsReal := by
  rw [InfinitePlace.isReal_mk_iff, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    ext z
    obtain ⟨a, rfl⟩ := σ.surjective z
    exact RingHom.congr_fun h a
  · intro h
    ext a
    exact RingHom.congr_fun h (σ a)

theorem finPar_iso (D : WeilDeligneDictionary.WeilDeligneDictionary₂) {v : RamanujanSelberg.Pl K} {n : ℕ} {V U : WD (lf v) n} {φ : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v)}
    (h : FinPar σ v V φ) (e : V.Iso U) : FinPar σ v U φ :=
  (((D.ex k K σ v n).2 V).2 φ h).2.2 U |>.2 e

theorem finPar_tw (D : WeilDeligneDictionary.WeilDeligneDictionary₂) {v : RamanujanSelberg.Pl K} {n : ℕ} {V : WD (lf v) n} {φ : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v)}
    (h : FinPar σ v V φ) (x : ℝ) : FinPar σ v (twistWeilDeligne₂ V (x : ℂ)) (SymmetricPowerDeduction.Loc.shift x φ) := by
  have e := ((D.lc k K σ v).1 Unit (fun _ => n) (fun _ => V) (fun _ => x) (fun _ => φ) n (twistWeilDeligne₂ V (x : ℂ))
    fun _ => h).2 ⟨by simp, fun _ => 1, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · simpa using e
  · simp
  · exact (mul_one _).trans (one_mul _).symm
  · show (LocalCorrespondence.LF.nrm (x : ℂ) w • V.ρ w) * 1 = LocalCorrespondence.LF.nrm (x : ℂ) w • (1 * V.ρ w)
    rw [mul_one, one_mul]

theorem famPar_tw (D : WeilDeligneDictionary.WeilDeligneDictionary₂) {n : ℕ} {ψ : AutomorphicRepresentation.Fam K n} {c : TotallyRealAndCMFunctoriality.Fam k} (h : FamPar σ ψ c) (x : ℝ) :
    FamPar σ (twFam x ψ) (AutomorphicRepComparison.J.shFam x c) := by
  refine ⟨fun v => finPar_tw σ D (h.1 v) x, fun τ => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · have hc := (h.2 τ).1 hr
    have h1 := (ArchimedeanWeilGroup.w4a K τ _ _ _ hc).2.2.1 x
    refine (ArchimedeanWeilGroup.w4a K τ _ _ _ h1).1 _ fun g hg => ?_
    exact (ArtinGaloisProofs.ParameterInductionRestriction.w5.2.2.2.2.2.2.2.2.1 x _ g).symm
  · have hc := (h.2 τ).2 hr
    have h1 := (ArchimedeanWeilGroup.w4a K τ _ _ _ hc).2.2.1 x
    refine (ArchimedeanWeilGroup.w4a K τ _ _ _ h1).1 _ fun g hg => ?_
    rw [AutomorphicRepComparison.J.atEm_sh]
    have hn : ¬ ArchimedeanWeilGroup.IsRealEmbedding τ := fun e => hr ((isReal_comp σ τ).2 (InfinitePlace.isReal_mk_iff.2 e))
    exact (ArtinGaloisProofs.ParameterInductionRestriction.w5.2.2.2.2.2.2.2.2.2.1 x _ g (ArchimedeanWeilGroup.WeilGroupStructure.inC_of_not_isRealEmbedding hn ⟨g, hg⟩)).symm

theorem family_sum_at_embedding {r : ℕ} (c : Fin r → TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) : atEm (sumParameterFamily c) t = ∑ i, atEm (c i) t := by
  unfold atEm
  simp only [sumParameterFamily]
  split_ifs
  · exact ArtinGaloisProofs.ParameterInductionRestriction.resRC_sum _ _
  · rfl
  · exact ArtinGaloisProofs.ParameterInductionRestriction.cjC_sum₂ _

theorem read_at_embedding_sum {r : ℕ} {F : Type} [Field F] [NumberField F] (t : F →+* ℂ) (w : InfinitePlace F)
    (f : Fin r → Multiset (ℤ × ℂ)) : rd t w (∑ i, f i) = ∑ i, rd t w (f i) := by
  unfold ArtinGaloisProofs.ParameterInductionRestriction.rd
  split_ifs
  · rfl
  · exact ArtinGaloisProofs.ParameterInductionRestriction.cjC_sum₂ f

theorem famPar_sum (D : WeilDeligneDictionary.WeilDeligneDictionary₂) {r : ℕ} {θ : Fin r → ArtinGalois.Par.Fam K} {J : ArtinGalois.Par.Fam K}
    {ψ : ∀ i, AutomorphicRepresentation.Fam K (θ i).n} {Θ : AutomorphicRepresentation.Fam K J.n} {c : Fin r → TotallyRealAndCMFunctoriality.Fam k}
    (hc : ∀ i, FamPar σ (ψ i) (c i)) (hθ : ∀ i, IsSameParameterFamily (θ i) (ψ i)) (hJ : IsSameParameterFamily J Θ)
    (hs : ∀ v, WD.IsSum (fun i => (θ i).fin v) (fun _ => 0) (J.fin v))
    (hre : ∀ w hw, J.re w hw = ∑ i, (θ i).re w hw) (hco : ∀ w hw, J.co w hw = ∑ i, (θ i).co w hw) :
    FamPar σ Θ (sumParameterFamily c) := by
  refine ⟨fun v => ?_, fun τ => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · have h1 : ∀ i, FinPar σ v ((θ i).fin v) ((c i).fin (AutomorphicRepresentationsGL.plE σ v)) := fun i =>
      finPar_iso σ D ((hc i).1 v) (ArtinGaloisProofs.ParameterInductionRestriction.iso_symm ((hθ i).1 v))
    have e := ((D.lc k K σ v).1 (Fin r) (fun i => (θ i).n) (fun i => (θ i).fin v) (fun _ => (0 : ℝ))
      (fun i => (c i).fin (AutomorphicRepresentationsGL.plE σ v)) J.n (J.fin v) h1).2 (by simpa using hs v)
    refine finPar_iso σ D ?_ (hJ.1 v)
    simpa [SymmetricPowerDeduction.Loc.shift_zero, sumParameterFamily] using e
  · have hv := (isReal_comp σ τ).1 hr
    refine (ArchimedeanWeilGroup.w4a K τ _ _ _ (cls_re hJ rfl hv)).1 _ fun g hg => ?_
    show trR (J.re _ hv) g = trR (∑ i, (c i).re ⟨_, hr⟩) g
    rw [hre, traceReal_sum, traceReal_sum, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ =>
      ((cls_re (hθ i) rfl hv).2 ⟨g, hg⟩).symm.trans ((((hc i).2 τ).1 hr).2 ⟨g, hg⟩)
  · have hv : (InfinitePlace.mk τ).IsComplex :=
      InfinitePlace.not_isReal_iff_isComplex.1 fun e => hr ((isReal_comp σ τ).2 e)
    refine (ArchimedeanWeilGroup.w4a K τ _ _ _ (cls_co hJ rfl hv)).1 _ fun g hg => ?_
    rw [hco, read_at_embedding_sum, family_sum_at_embedding, traceComplex_sum, traceComplex_sum, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ =>
      ((cls_co (hθ i) rfl hv).2 ⟨g, hg⟩).symm.trans ((((hc i).2 τ).2 hr).2 ⟨g, hg⟩)

theorem cast_par {n m : ℕ} (e : n = m) {ψ : AutomorphicRepresentation.Fam K n} {c : TotallyRealAndCMFunctoriality.Fam k} (h : FamPar σ (e ▸ ψ) c) :
    FamPar σ ψ c := by
  subst e
  exact h

end ArtinGaloisProofs.TwistedParameterFamily
