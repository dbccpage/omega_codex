import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.InducedEpsilon
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.PoleOrders
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsSumOfCuspidalParameters IsRepresentationOfModelCuspForm AutomorphicHypotheses AdmissibleModelClauses)
open WeilDeligneDictionary (FinPar)
open AutomorphicRepresentation (Rep Fam)
open LocalCorrespondence (lf)
open SymmetricPowerDeduction.Loc (parameterDim)
namespace InducedEpsilonFactor₂
section
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
variable {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
theorem exSum (kit : AutomorphicHypotheses) (wd : AutomorphicRepresentation.WellDefined rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) {r : ℕ} {m : Fin r → ℕ}
    (ρ : ∀ i, Rep K (m i)) (hc : ∀ i, (ρ i).Cuspidal) : ∃ ψ : Fam K (∑ i, m i), ψ.Sum rec ρ := by
  choose π L using fun i => (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ (m i)).1 (ρ i) (hc i)
  choose φ hφ using fun i => (wd K (m i) (ρ i) (hc i)).2.1
  choose y hy using fun i => (wd K (m i) (ρ i) (hc i)).1
  have fφ : ∀ i, FamPar σ (φ i) (famC (π i)) := fun i => ((L i).rc _).1 (hφ i)
  have Z : IsSumOfCuspidalParameters (sumParameterFamily fun i => famC (π i)) (∑ i, m i) Set.univ :=
    ⟨r, m, π, y, rfl, fun i => ⟨(hc i).1, ((L i).expo _).1 (hy i), trivial⟩, rfl⟩
  obtain ⟨ψ, fψ⟩ := ((AutomorphicRepComparison.formalSumModelLifting_holds kit a ε rec hL k K σ).1 _ _ _ Z).1
  refine ⟨ψ, φ, fun i => ⟨hc i, hφ i⟩, fun v => ?_, fun τ => ?_⟩
  · have q := ((kit.df.lc k K σ v).1 (Fin r) m (fun i => (φ i).fin v) (fun _ => 0)
      (fun i => (famC (π i)).fin (plE σ v)) _ (ψ.fin v) (fun i => (fφ i).1 v)).1 (by
        simp only [SymmetricPowerDeduction.Loc.shift_zero]
        exact fψ.1 v)
    have e : (fun _ : Fin r => (((0 : ℝ) : ℂ))) = 0 := by
      funext i
      simp
    rwa [e] at q
  · exact ((kit.di.lc k K σ τ).1 r m _ (fun i => (φ i).inf τ) (ψ.inf τ) (fun i => famC (π i))
      (fun i => (fφ i).2 τ)).1 (fψ.2 τ)
theorem exInd (kit : AutomorphicHypotheses) [Algebra F K] (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
    (c : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) {n : ℕ} {φ : Fam K n} {φ₀ : TotallyRealAndCMFunctoriality.Fam k} (hφ : FamPar σ φ φ₀) :
    ∃ ψ : Fam F (n * Module.finrank F K), φ.Ind ψ := by
  have hI : IndInf h φ₀ (Cv.inducedFamily₃ h φ₀) := ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨ψ₁, h₁⟩ := Cv.ex_fam kit s (n := n * Module.finrank F K) (ψ₀ := Cv.inducedFamily₃ h φ₀)
    (fun u => (kit.df.dim.2.2 f k F K h s σ c).1 _ n u (Cv.dim_of kit σ hφ))
    (fun t => by rw [Cv.finrank_eq_degree_of_equiv h s σ c]; exact Cv.card_ind ArchimedeanWeilGroup.wAll.w5 h hI (Cv.card_of σ hφ) t)
  exact ⟨ψ₁, fun v _ e he => kit.df.ind f k F K h s σ c φ₀.fin v e n _ (fun w => φ.fin w.1) (ψ₁.fin v)
      (fun w => ⟨he w, hφ.1 w.1⟩) (h₁.1 v),
    kit.di.ind f k F K h s σ c n _ φ ψ₁ _ _ hφ h₁ hI⟩
theorem exRes (kit : AutomorphicHypotheses) [Algebra F K] (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
    (c : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) {n : ℕ} (φ : Fam F n) : ∃ ψ : Fam K n, φ.Res ψ := by
  have ex : ∀ u : AdelicSymplecticBasics.Pl f, ∃ p : WeilDeligneTheory.Par (WeilDeligneTheory.ptV f u), ∀ v (e : plE s v = u), FinPar s v (φ.fin v)
      (cast (congrArg (fun u => WeilDeligneTheory.Par (WeilDeligneTheory.ptV f u)) e.symm) p) := by
    intro u
    obtain ⟨v, rfl⟩ := (plE s).surjective u
    obtain ⟨p, hp⟩ := ((kit.df.ex f F s v n).2 (φ.fin v)).1
    refine ⟨p, fun v' e => ?_⟩
    obtain rfl := (plE s).injective e
    exact hp
  choose φ₀ h₀ using ex
  have H : ∀ v, FinPar s v (φ.fin v) (φ₀ (plE s v)) := fun v => h₀ _ v rfl
  have hd : ∀ u, parameterDim (φ₀ u) = n := fun u => by
    obtain ⟨v, rfl⟩ := (plE s).surjective u
    exact (((kit.df.ex f F s v n).2 (φ.fin v)).2 _ (H v)).1
  choose b hb using Cv.under_ex (K := K) h s σ c
  let ψ₀ : ∀ w : AdelicSymplecticBasics.Pl k, WeilDeligneTheory.Par (WeilDeligneTheory.ptV k w) := fun w =>
    resP (WeilDeligneTheory.ptV f (b w)) (WeilDeligneTheory.ptV k w) (WeilDeligneTheory.mv (WeilDeligneTheory.ptV f (b w)) (WeilDeligneTheory.ptV k w)) (φ₀ (b w))
  have hF : ∀ u u', PlaceLiesOver₆ h u u' → ψ₀ u' = resP (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u') (WeilDeligneTheory.mv (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u')) (φ₀ u) :=
    fun v w o => by
      obtain rfl := Cv.over_uniq o (hb w)
      rfl
  have hf : ∀ w : RamanujanSelberg.Pl K, ∃ U : LocalCorrespondence.WD (lf w) n, FinPar σ w U (ψ₀ (plE σ w)) := fun w =>
    (kit.df.ex k K σ w n).1 _ (((kit.df.dim.2.2 f k F K h s σ c).2 _ _ _ (hb _)).trans (hd _))
  choose U hU using hf
  exact ⟨⟨U, fun τ => (φ.inf (τ.comp (algebraMap F K))).comp (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le rfl))⟩,
    fun v w e he => kit.df.res f k F K h s σ c φ₀ ψ₀ hF v w e n _ _ he (H v) (hU w),
    fun τ => ⟨Representation.Equiv.refl _⟩⟩
end
end InducedEpsilonFactor₂
theorem nV2 : ParameterOperationsReduction := by
  intro kit kd llc DD
  refine ⟨llc, fun a ε rec hL => ?_⟩
  have wd := (AutomorphicRepComparison.tAr kit kd AutomorphicRepComparison.models (AutomorphicRepComparison.cuspidalModelLifting_holds kit)).2 a ε rec hL
  refine ⟨wd, fun F _ _ => ?_⟩
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  refine ⟨fun r m ρ hc => InducedEpsilonFactor₂.exSum kit wd hL σ ρ hc, fun K _ _ _ n => ?_⟩
  obtain ⟨f, k', _, _, h, s, σ', hs⟩ := AutomorphicRepComparison.models.2.1 F K
  refine ⟨fun π φ hc hr => ?_, fun φ => InducedEpsilonFactor₂.exRes kit h s σ' hs φ⟩
  obtain ⟨π₀, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k' K σ' n).1 π hc
  exact InducedEpsilonFactor₂.exInd kit h s σ' hs ((L.rc φ).1 hr)
end CompletedLFunctionTheory
end
end
section
end
