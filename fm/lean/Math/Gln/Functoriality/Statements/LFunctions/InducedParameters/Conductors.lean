import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.AdjointFactorisation
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.InducedEpsilon
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RootNumbers
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.GaloisFamilyUnique
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.LambdaFinitePlaces
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
namespace AdjointFactorisation
open CharactersWithLocalConditions (Fld)
open SymmetricPowerDeduction.Loc (tenP dualP parameterDim Unr)
open AdmissibleField.In (IndFin IndInf)
open AutomorphicRepComparison (famC FamPar AutomorphicHypotheses)
open CompletedLFunctionResults
open AutomorphicRepresentation (Rep Fam)
open AutomorphicRepresentationsGL (plE)
section
variable {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
theorem cmp {W c : ℂ} {C B : ℝ} (hW : W ≠ 0) (h : ∀ s : ℂ, W * (C : ℂ) ^ (1 / 2 - s) = c * (B : ℂ) ^ (1 / 2 - s)) : C = B := by
  have h1 := h (1 / 2)
  have h2 := h (-(1 / 2))
  have e : (1 / 2 - -(1 / 2) : ℂ) = 1 := by ring
  rw [sub_self, Complex.cpow_zero, Complex.cpow_zero, mul_one, mul_one] at h1
  rw [e, Complex.cpow_one, Complex.cpow_one, ← h1] at h2
  exact_mod_cast mul_left_cancel₀ hW h2
theorem infinitePlaceEpsilon_one_ne_zero (φ : TotallyRealAndCMFunctoriality.Fam k) (w s) : eW 1 φ w s ≠ 0 := by
  unfold eW
  split_ifs with h
  · simp only [eR, map_one, Units.val_one, Complex.one_re, AutomorphicRepresentationsGL.chR]
    refine Multiset.prod_ne_zero fun hz => ?_
    obtain ⟨a, -, e⟩ := Multiset.mem_map.1 hz
    rcases a with ⟨p | p, u⟩ <;> simp at e
  · simp only [eC, map_one, Units.val_one, AutomorphicRepresentationsGL.chC]
    refine Multiset.prod_ne_zero fun hz => ?_
    obtain ⟨a, -, e⟩ := Multiset.mem_map.1 hz
    simp at e
theorem eG_one_ne_zero (φ : TotallyRealAndCMFunctoriality.Fam k) (s) : eG 1 φ s ≠ 0 :=
  mul_ne_zero (La.fp_ne _ fun v => La.eF_ne_zero 1 φ v s) (Finset.prod_ne_zero_iff.2 fun w _ => infinitePlaceEpsilon_one_ne_zero φ w s)
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
theorem core [Algebra F K] (kit : AutomorphicHypotheses) (LA : EpsilonInductivityDegreeZero) (LC : InducedTrivialEpsilonFormula) (CC : ConductorComparison) (PU : AdditiveCharacterUniqueness) (PE : PsiE) (dF : DFc)
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (hs : ∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a))
    {l n : ℕ} {χ : Fam F l} {χ' : Fam K n} {χ₀ : TotallyRealAndCMFunctoriality.Fam f} {χ₀' : TotallyRealAndCMFunctoriality.Fam k} (fχ : FamPar s χ χ₀) (fχ' : FamPar σ χ' χ₀')
    (hF : IndFin h χ₀' χ₀) (hI : IndInf h χ₀' χ₀) (hu : ∀ᶠ w in cofinite, Unr (χ₀'.fin w)) {o : TotallyRealAndCMFunctoriality.Fam k} (ho : IsOne o) :
    (∀ (A : Aux F) (B : Aux K), (∀ᶠ v in cofinite, epsAt ε A χ v = 1) ∧ ∀ᶠ w in cofinite, epsAt ε B χ' w = 1) ∧
      globalConductorNorm χ = globalConductorNorm χ' := by
  have oF : IndFin h o (Cv.inducedFamily₃ h o) := fun _ => rfl
  have oI : IndInf h o (Cv.inducedFamily₃ h o) := ⟨fun _ => rfl, fun _ => rfl⟩
  have la := fun c : fˣ => LA f k h o χ₀' (Cv.inducedFamily₃ h o) χ₀ n c ho oF oI (Cv.dim_of kit σ fχ') (Cv.card_of σ fχ') hu hF hI
  have C1 := (CC a ε rec hL f F s l χ χ₀ fχ).1
  have C2 := (CC a ε rec hL k K σ n χ' χ₀' fχ').1
  refine ⟨fun A B => ⟨(C1 A (la _).1).1, (C2 B (La.eventually_finiteEpsilon_eq_one_of_unramified _ hu)).1⟩, ?_⟩
  obtain ⟨A, hA⟩ := PE F 1
  obtain ⟨B, hB⟩ := PE K 1
  have c1 : cOf s A = 1 := by simp [cOf, hA]
  have c2 : cOf σ B = 1 := by simp [cOf, hB]
  have q := InducedEpsilonFactor₂.core kit LA LC CC hL h s σ hs fχ fχ' hF hI hu ho A B (by simp [hA, hB])
  have q1 := (C1 A (la _).1).2
  have q2 := (C2 B (La.eventually_finiteEpsilon_eq_one_of_unramified _ hu)).2
  rw [c1] at q1
  rw [c2] at q2
  have E : eG 1 χ₀ = eG 1 χ₀' := q1.symm.trans (q.trans q2)
  have g1 := (LocalConductor.global kit.sch PU hL s A c1 χ χ₀ (fun v z => by
    have := (dF a ε rec hL f F s A _ χ _ fχ v z).2
    rwa [c1] at this) (la 1).1).2
  have g2 := (LocalConductor.global kit.sch PU hL σ B c2 χ' χ₀' (fun v z => by
    have := (dF a ε rec hL k K σ B _ χ' _ fχ' v z).2
    rwa [c2] at this) (La.eventually_finiteEpsilon_eq_one_of_unramified 1 hu)).2
  exact cmp (c := eG 1 χ₀ (1 / 2)) (eG_one_ne_zero χ₀ (1 / 2)) fun z => by
    rw [← g1 z, E, g2 z]
end
end AdjointFactorisation
open SymmetricPowerDeduction.Loc (tenP)
open AutomorphicRepComparison (famC FamPar)
open CompletedLFunctionResults
open AutomorphicRepresentation (Rep Fam)
open AutomorphicRepresentationsGL (plE)
theorem inducedConductorReduction_holds : InducedConductorReduction := by
  intro kit D LA LC CC PU PE dF dI DD CV I1 I2 a ε rec hL F K _ _ _ _ _
  obtain ⟨f, k, _, _, h, s, σ, hs⟩ := AutomorphicRepComparison.models.2.1 F K
  have lc := AutomorphicRepComparison.cuspidalModelLifting_holds kit
  have S := kit.sch
  obtain ⟨-, -, -, o₁, -, oe, -⟩ := D S k
  have ho : IsOne (famC o₁) := oe
  intro n π φ ψ hc hr hi
  obtain ⟨π₀, L⟩ := (lc a ε rec hL k K σ n).1 π hc
  have hn := hc.1
  have fφ : FamPar σ φ (famC π₀) := (L.rc φ).1 hr
  obtain ⟨ψ₀, fψ, hF, hI⟩ := (CV f k F K h s σ hs).1 n φ _ ψ fφ hi
  have u₀ := StandardCharacterFactors.unr_par S π₀ hn
  obtain ⟨c1, c2⟩ := AdjointFactorisation.core kit LA LC CC PU PE dF hL h s σ hs fψ fφ hF hI u₀ ho
  refine ⟨c1, c2, ?_⟩
  intro n' π' φ' ψ' χ χ' hc' hr' hres ht ht'
  obtain ⟨π₁, L'⟩ := (lc a ε rec hL f F s n').1 π' hc'
  have hn' := hc'.1
  have fφ' : FamPar s φ' (famC π₁) := (L'.rc φ').1 hr'
  obtain ⟨ψ₁, fψ', rF, rI⟩ := (CV f k F K h s σ hs).2 n' φ' _ ψ' fφ' hres
  have fχ : FamPar s χ (tenF ψ₀ (famC π₁)) := (DD f F s _ ψ ψ₀ fψ).2.2.2 n' φ' _ χ fφ' ht
  have fχ' : FamPar σ χ' (tenF (famC π₀) ψ₁) := (DD k K σ n φ _ fφ).2.2.2 n' ψ' ψ₁ χ' fψ' ht'
  have tF : AdmissibleField.In.IndFin h (tenF (famC π₀) ψ₁) (tenF ψ₀ (famC π₁)) := fun v => by
    change tenP (ψ₀.fin v) ((famC π₁).fin v) = _
    rw [hF v]
    exact (I1 f k h (famC π₀) v).2.2 (famC π₁) ψ₁ rF
  have tI : AdmissibleField.In.IndInf h (tenF (famC π₀) ψ₁) (tenF ψ₀ (famC π₁)) := ((I2.1 f k h).1 _ _ hI).2.1 _ _ rI
  exact AdjointFactorisation.core kit LA LC CC PU PE dF hL h s σ hs fχ fχ' tF tI
    (InducedEpsilonFactor₂.eventually_unr_tenF u₀ (InducedEpsilonFactor₂.unr_res h s σ hs rF (StandardCharacterFactors.unr_par S π₁ hn'))) ho
theorem dirichletComparison_holds : DirichletComparison := fun kit du pe rn zt dr a ε rec hL => by
  have rf : ∀ {F : Type} [Field F] [NumberField F] {N : ℕ} (φ : Fam F N), φ.Iso φ := fun φ =>
    ⟨fun v => GaloisFamilyUniqueness₂.iso_refl _, fun τ => ⟨Representation.Equiv.refl _⟩⟩
  refine ⟨fun F _ _ => ?_, fun N _ χ π φ hp hu hr => ?_⟩
  · obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
    obtain ⟨o, ou, oten, osat⟩ := (du kit.sch k).2.2.2
    obtain ⟨Ro, Lo⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k F σ 1).2 one_pos o
    have hs : Ro.HasSatakeFamily fun _ => {1} := Eventually.of_forall fun v => (Lo.sat v _).2 (osat _)
    refine ⟨⟨Ro, Lo.cusp, Lo.uni.2 ou, hs.mono fun v h => by simpa [contra] using h⟩, fun π φ hcu hab hr => ?_⟩
    have hV : π.V = Ro.V := AutomorphicRepComparison.checks.2.2.1 F 1 π Ro hcu Lo.cusp (by
      filter_upwards [hab, hs] with v h1 h2
      refine ⟨{1}, ?_, h2⟩
      simpa [contra] using h1)
    obtain rfl : π = Ro := LocalConductor.rep_eq hV (hcu.2.1.trans Lo.cusp.2.1.symm)
    have un : π.Unitary := Lo.uni.2 ou
    obtain ⟨-, W, hW, hroot⟩ := (rn a ε rec hL F _ _ _ _ φ (GaloisFamilyUniqueness₂.isobaric_singleton_of_cuspidal hcu un hr (rf φ))).1
    obtain ⟨A, -⟩ := pe F 1
    refine AdjointFactorisation.cmp (c := 1) (by rw [← norm_pos_iff, hW]; exact one_pos) fun s => ?_
    rw [← hroot A s, (zt a ε rec hL F π φ A s hcu hab hr).1, one_mul, Complex.ofReal_intCast]
  · obtain ⟨-, W, hW, hroot⟩ := (rn a ε rec hL ℚ _ _ _ _ φ (GaloisFamilyUniqueness₂.isobaric_singleton_of_cuspidal hu.1 hu.2.1 hr (rf φ))).1
    obtain ⟨A, -⟩ := pe ℚ 1
    refine AdjointFactorisation.cmp (c := χ.rootNumber) (by rw [← norm_pos_iff, hW]; exact one_pos) fun s => ?_
    rw [← hroot A s, ((dr a ε rec hL N χ hp).2 π φ A s hu.1 hu.2.2 hr).1]
    simp
end CompletedLFunctionTheory
end
