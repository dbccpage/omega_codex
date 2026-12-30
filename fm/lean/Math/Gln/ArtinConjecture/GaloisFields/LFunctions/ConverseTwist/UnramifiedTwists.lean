import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTwist.TensorExponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTheorem.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.Main
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.FiniteFactors
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
namespace ArtinGaloisProofs.ConverseTwistedParameters
open ArtinGaloisProofs.e_comp

variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F]

theorem ex_fam {r : LocalCorrespondence.Rec} (hw : AutomorphicRepresentation.WellDefined r) (hfl : AutomorphicRepresentation.FormLink) (hsat : AutomorphicRepresentation.SatLink) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hbr : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison) {f : RamanujanSelberg.Form F} {π : AutomorphicRepresentation.Rep F f.n} (hπ : RepOf f π)
    {ψ : AutomorphicRepresentation.Fam F f.n} (hr : π.Rec r ψ) : ∃ (θ : Fam F) (h : f.n = θ.n), IsSameParameterFamily θ (h ▸ ψ) := by
  have hu : ∀ᶠ v in Filter.cofinite, (ψ.fin v).Unr :=
    ((hfl F).1 f.n π hπ.1 hπ.2.1).2.1.mono fun v hv => (hsat a ε r hL F f.n π ψ hr.1 v).1.2 hv
  obtain ⟨θ, h, hX⟩ := (hbr F).2.1 f.n ψ hu (fun τ => rec_wt (hr.2 τ)) (rec_conj hw hπ.1 hr) fun τ hτ => by
    obtain ⟨b, l, u, e, x, hd, -⟩ :=
      recR_standard_module_data ((hr.2 τ).1 (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (InfinitePlace.isReal_mk_iff.2 hτ)))
    exact ⟨_, isR_sum_pr_of_isRealStandardData hd⟩
  exact ⟨θ, h, hX⟩

theorem famPar_cast (σ : k ≃+* F) {m m' : ℕ} (h : m = m') (ψ : AutomorphicRepresentation.Fam F m) (η : TotallyRealAndCMFunctoriality.Fam k)
    (hp : AutomorphicRepComparison.FamPar σ ψ η) : AutomorphicRepComparison.FamPar σ (h ▸ ψ) η := by
  subst h; exact hp

theorem tenF_comm_family (η ξ : TotallyRealAndCMFunctoriality.Fam k) : CompletedLFunctionTheory.tenF η ξ = CompletedLFunctionTheory.tenF ξ η := by
  unfold CompletedLFunctionTheory.tenF
  congr 1
  · funext v; exact (LocalCoefficients.wlf.laws _).tensorComm₂ _ _
  · funext w; exact WeilDeligneTheory.laws_real.tensorComm₂ _ _
  · funext w
    unfold AdmissibleField.In.tenC
    rw [Multiset.bind_map_comm]
    simp only [add_comm]

end ArtinGaloisProofs.ConverseTwistedParameters

namespace ArtinGaloisProofs.ConverseTwistedParameters
variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F]

theorem famPar_of_parFacts (GE : WeilDeligneDictionary.GEx) (σ : k ≃+* F) {n : ℕ} {φ : Fam F} {φX : AutomorphicRepresentation.Fam F φ.n} {φ₀ : TotallyRealAndCMFunctoriality.Fam k}
    (h : ArtinGalois.ConverseCentralCharacter.ParFacts σ n φ φX φ₀) : AutomorphicRepComparison.FamPar σ φX φ₀ := by
  refine ⟨fun v => ?_, fun τ => ⟨fun hR => ?_, fun hC => ?_⟩⟩
  · exact ((((GE k F σ v φ.n).2 (φ.fin v)).2 _ (h.2.1 v)).2.2 (φX.fin v)).2 (h.1.1 v)
  · have hτ : (InfinitePlace.mk τ).IsReal := (ArtinGaloisProofs.ConverseTheoremSupercuspidal.isReal_comp σ τ).1 hR
    rw [h.2.2.1 τ hτ hR]
    exact ArtinGaloisProofs.ParameterFamilyRepresentations.class_of_isRealParameter (h.1.2.1 τ hτ)
  · have hτ : (InfinitePlace.mk τ).IsComplex :=
      InfinitePlace.not_isReal_iff_isComplex.1 (fun r => hC ((ArtinGaloisProofs.ConverseTheoremSupercuspidal.isReal_comp σ τ).2 r))
    rw [h.2.2.2.1 τ hτ]
    have nr : ¬ ComplexEmbedding.IsReal τ := fun r => hC ((ArtinGaloisProofs.ConverseTheoremSupercuspidal.isReal_comp σ τ).2 (InfinitePlace.isReal_mk_iff.2 r))
    exact ArtinGaloisProofs.ParameterFamilyRepresentations.class_of_isComplexParameter nr (h.1.2.2 τ hτ)

theorem re_small (σ : k ≃+* F) {n : ℕ} {φ : Fam F} {φX : AutomorphicRepresentation.Fam F φ.n} {φ₀ : TotallyRealAndCMFunctoriality.Fam k}
    (h : ArtinGalois.ConverseCentralCharacter.ParFacts σ n φ φX φ₀) (hsm : ArtinGalois.Par.Small φ) (w : RP k) : ∀ a ∈ φ₀.re w, |a.2| < 1 / 2 := by
  obtain ⟨w, hw⟩ := w
  set τ : F →+* ℂ := w.embedding.comp σ.symm.toRingHom with hτd
  have e1 : τ.comp σ.toRingHom = w.embedding := by ext x; simp [τ]
  have e2 : InfinitePlace.mk (τ.comp σ.toRingHom) = w := by rw [e1, InfinitePlace.mk_embedding]
  have hw' : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := e2 ▸ hw
  have hτ : (InfinitePlace.mk τ).IsReal := (ArtinGaloisProofs.ConverseTheoremSupercuspidal.isReal_comp σ τ).1 hw'
  have e := h.2.2.1 τ hτ hw'
  have e3 : (⟨InfinitePlace.mk (τ.comp σ.toRingHom), hw'⟩ : RP k) = ⟨w, hw⟩ := Subtype.ext e2
  rw [e3] at e
  rw [e]
  exact (hsm.2.1 _ hτ).1

theorem co_small (σ : k ≃+* F) {n : ℕ} {φ : Fam F} {φX : AutomorphicRepresentation.Fam F φ.n} {φ₀ : TotallyRealAndCMFunctoriality.Fam k}
    (h : ArtinGalois.ConverseCentralCharacter.ParFacts σ n φ φX φ₀) (hsm : ArtinGalois.Par.Small φ) (w : CP k) : ∀ a ∈ φ₀.co w, |a.2.re| < 1 / 2 := by
  obtain ⟨w, hw⟩ := w
  set τ : F →+* ℂ := w.embedding.comp σ.symm.toRingHom with hτd
  have e1 : τ.comp σ.toRingHom = w.embedding := by ext x; simp [τ]
  have nR : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hw
  have hτ : (InfinitePlace.mk τ).IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 (fun r => nR (by
    have := (ArtinGaloisProofs.ConverseTheoremSupercuspidal.isReal_comp σ τ).2 r
    rwa [e1, InfinitePlace.mk_embedding] at this))
  have e := h.2.2.2.1 τ hτ
  rw [e1] at e
  have hA : AdmissibleField.In.atEm φ₀ w.embedding = φ₀.co ⟨w, hw⟩ := by
    unfold AdmissibleField.In.atEm
    have nR' : ¬ (InfinitePlace.mk w.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact nR
    rw [dif_neg nR']
    have ee : w.embedding = (InfinitePlace.mk w.embedding).embedding := by rw [InfinitePlace.mk_embedding]
    rw [if_pos ee]
    congr 1
    exact Subtype.ext (InfinitePlace.mk_embedding w)
  intro a ha
  rw [← hA, e] at ha
  have hs := (hsm.2.2 _ hτ).1
  split_ifs at ha
  · exact hs a ha
  · unfold AdmissibleField.In.cjC at ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact hs b hb

theorem unramifiedTwist_of_finParameter (GE : WeilDeligneDictionary.GEx) (σ : k ≃+* F) (v : RamanujanSelberg.Pl F) {n m : ℕ} (h : n = m) (ψ : AutomorphicRepresentation.Fam F n)
    (W : LocalCorrespondence.WD (LocalCorrespondence.lf v) m) (hI : W.Iso ((h ▸ ψ : AutomorphicRepresentation.Fam F m).fin v)) (p : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v))
    (hp : WeilDeligneDictionary.FinPar σ v (ψ.fin v) p) {x' : ℕ} (V0 : LocalCorrespondence.WD (LocalCorrespondence.lf v) x')
    (hT : ∀ W' : LocalCorrespondence.WD (LocalCorrespondence.lf v) n, WeilDeligneDictionary.FinPar σ v W' p → ArtinGalois.ConverseMainTheoremsReduction.UTw V0 W') : ArtinGalois.ConverseMainTheoremsReduction.UTw V0 W := by
  subst h
  exact hT W (((((GE k F σ v n).2 (ψ.fin v)).2 p hp).2.2 W).2 (ArtinGaloisProofs.ParameterFamilyRepresentations.iso_symm hI))

end ArtinGaloisProofs.ConverseTwistedParameters
