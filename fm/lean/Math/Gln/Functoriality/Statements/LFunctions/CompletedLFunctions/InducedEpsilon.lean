import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.InducedFamilies
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.StandardCharacterFactors
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.SatakeInductionRestriction
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv Unr sat)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsRepresentationOfModelCuspForm AutomorphicHypotheses AdmissibleModelClauses)
open CompletedLFunctionResults
open AutomorphicRepresentation (Rep Fam)
namespace InducedEpsilonFactor₂
section
variable {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
theorem ev_to (σ : k ≃+* K) {p : AdelicSymplecticBasics.Pl k → Prop} (h : ∀ᶠ u in cofinite, p u) : ∀ᶠ v in cofinite, p (plE σ v) :=
  (plE σ).injective.tendsto_cofinite.eventually h
theorem ev_of (σ : k ≃+* K) {p : AdelicSymplecticBasics.Pl k → Prop} (h : ∀ᶠ v in cofinite, p (plE σ v)) : ∀ᶠ u in cofinite, p u := by
  have := (plE σ).symm.injective.tendsto_cofinite.eventually h
  simpa using this
theorem unr_res [Algebra F K] (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (hs : ∀ a : f, σ (incl h a) = algebraMap F K (s a))
    {φ : TotallyRealAndCMFunctoriality.Fam f} {ψ : TotallyRealAndCMFunctoriality.Fam k} (r : ResFin h φ ψ) (u : ∀ᶠ v in cofinite, Unr (φ.fin v)) :
    ∀ᶠ w in cofinite, Unr (ψ.fin w) := by
  have a : IsSatakeFrobeniusEigenvalueFamily s φ fun v => sat (φ.fin (plE s v)) := (ev_to s u).mono fun v p => ⟨p, rfl⟩
  have := (AutomorphicRepComparison.satakeInductionBaseChange_holds f k F K h s σ hs).2 φ ψ _ r a
  exact ev_of σ (this.mono fun v p => p.1)
theorem eventually_unr_tenF {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (a : ∀ᶠ v in cofinite, Unr (φ.fin v)) (b : ∀ᶠ v in cofinite, Unr (ψ.fin v)) :
    ∀ᶠ v in cofinite, Unr ((tenF φ ψ).fin v) :=
  (a.and b).mono fun v p => StandardCharacterFactors.unramified_tensor₂ _ p.1 p.2
theorem cOf_up [Algebra F K] (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (hs : ∀ a : f, σ (incl h a) = algebraMap F K (s a))
    (A : Aux F) (B : Aux K) (e : B.c.val = algebraMap F K A.c) : cOf σ B = upC h (cOf s A) := by
  apply Units.ext
  apply σ.injective
  have := hs (s.symm A.c.val)
  simp only [RingEquiv.apply_symm_apply] at this
  simp only [cOf, upC, Units.coe_map]
  simpa [e] using this.symm
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
theorem core [Algebra F K] (kit : AutomorphicHypotheses) (LA : EpsilonInductivityDegreeZero) (LC : InducedTrivialEpsilonFormula) (CC : ConductorComparison) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (h : f ≤ k) (s : f ≃+* F)
    (σ : k ≃+* K) (hs : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) {l n : ℕ} {χ : Fam F l} {χ' : Fam K n}
    {χ₀ : TotallyRealAndCMFunctoriality.Fam f} {χ₀' : TotallyRealAndCMFunctoriality.Fam k} (fχ : FamPar s χ χ₀) (fχ' : FamPar σ χ' χ₀') (hF : IndFin h χ₀' χ₀)
    (hI : IndInf h χ₀' χ₀) (hu : ∀ᶠ w in cofinite, Unr (χ₀'.fin w)) {o : TotallyRealAndCMFunctoriality.Fam k} (ho : IsOne o)
    (A : Aux F) (B : Aux K) (e : B.c.val = algebraMap F K A.c) : globalEpsilon ε A χ = globalEpsilon ε B χ' := by
  have oF : IndFin h o (Cv.inducedFamily₃ h o) := fun _ => rfl
  have oI : IndInf h o (Cv.inducedFamily₃ h o) := ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨a1, a2, a3, a4⟩ := LA f k h o χ₀' (Cv.inducedFamily₃ h o) χ₀ n (cOf s A) ho oF oI (Cv.dim_of kit σ fχ')
    (Cv.card_of σ fχ') hu hF hI
  have q := LC f k h o (Cv.inducedFamily₃ h o) (cOf s A) ho oF oI
  have e1 := ((CC a ε rec hL f F s l χ χ₀ fχ).1 A a1).2
  have e2 := ((CC a ε rec hL k K σ n χ' χ₀' fχ').1 B (by rw [cOf_up h s σ hs A B e]; exact a2)).2
  rw [e1, e2, cOf_up h s σ hs A B e]
  funext z
  have w := a4 z
  rw [q] at w
  exact mul_right_cancel₀ (pow_ne_zero n (a3 z).1) (w.trans (mul_comm _ _))
end
end InducedEpsilonFactor₂
theorem epsA : EpsilonInductionReduction := by
  intro kit D LA LC CC DD CV I1 I2 a ε rec hL F K _ _ _ _ _
  obtain ⟨f, k, _, _, h, s, σ, hs⟩ := AutomorphicRepComparison.models.2.1 F K
  have lc := AutomorphicRepComparison.cuspidalModelLifting_holds kit
  have S := kit.sch
  obtain ⟨-, -, -, o₁, -, oe, -⟩ := D S k
  have ho : IsOne (famC o₁) := oe
  intro n π φ ψ A B hc hr hi e
  obtain ⟨π₀, L⟩ := (lc a ε rec hL k K σ n).1 π hc
  have hn := hc.1
  have fφ : FamPar σ φ (famC π₀) := (L.rc φ).1 hr
  obtain ⟨ψ₀, fψ, hF, hI⟩ := (CV f k F K h s σ hs).1 n φ _ ψ fφ hi
  have u₀ := StandardCharacterFactors.unr_par S π₀ hn
  refine ⟨InducedEpsilonFactor₂.core kit LA LC CC hL h s σ hs fψ fφ hF hI u₀ ho A B e, ?_⟩
  intro n' π' φ' ψ' χ χ' hc' hr' hres ht ht'
  obtain ⟨π₁, L'⟩ := (lc a ε rec hL f F s n').1 π' hc'
  have hn' := hc'.1
  have fφ' : FamPar s φ' (famC π₁) := (L'.rc φ').1 hr'
  obtain ⟨ψ₁, fψ', rF, rI⟩ := (CV f k F K h s σ hs).2 n' φ' _ ψ' fφ' hres
  have fχ : FamPar s χ (tenF ψ₀ (famC π₁)) := (DD f F s _ ψ ψ₀ fψ).2.2.2 n' φ' _ χ fφ' ht
  have fχ' : FamPar σ χ' (tenF (famC π₀) ψ₁) := (DD k K σ n φ _ fφ).2.2.2 n' ψ' ψ₁ χ' fψ' ht'
  have tF : IndFin h (tenF (famC π₀) ψ₁) (tenF ψ₀ (famC π₁)) := fun v => by
    change tenP (ψ₀.fin v) ((famC π₁).fin v) = _
    rw [hF v]
    exact (I1 f k h (famC π₀) v).2.2 (famC π₁) ψ₁ rF
  have tI : IndInf h (tenF (famC π₀) ψ₁) (tenF ψ₀ (famC π₁)) := ((I2.1 f k h).1 _ _ hI).2.1 _ _ rI
  exact InducedEpsilonFactor₂.core kit LA LC CC hL h s σ hs fχ fχ' tF tI
    (InducedEpsilonFactor₂.eventually_unr_tenF u₀ (InducedEpsilonFactor₂.unr_res h s σ hs rF (StandardCharacterFactors.unr_par S π₁ hn'))) ho A B e
end CompletedLFunctionTheory
end
