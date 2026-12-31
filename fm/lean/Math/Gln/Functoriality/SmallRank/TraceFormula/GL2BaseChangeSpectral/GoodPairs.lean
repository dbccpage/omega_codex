import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SelfDualFourierStatement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalFunctionalEquation
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsSec IsLocalFactorData pW Adm)
open DedekindConjecture (tf RightConvolution₄ n2 IsHaarFundamentalDomainSetting Pure zI IsUnipotentEquivariant₂)
open UnitaryConverseTheorem.Cp (dualWhittaker₃)
open BaseChangeAndInduction (MeromorphicEq rankinSelbergGammaFactor gC)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace SpectralGoodPairs
theorem hol_mul {f g : ℂ → ℂ} (hf : Hol f) (hg : Hol g) : Hol fun s => f s * g s := by
  refine ⟨hf.1.mul hg.1, fun a b ha => ?_⟩
  obtain ⟨C, N, h⟩ := hf.2 a b ha
  obtain ⟨C', N', h'⟩ := hg.2 a b ha
  refine ⟨C * C', N + N', fun s h1 h2 => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖f s‖ * ‖g s‖ ≤ (C * (1 + |s.im|) ^ N) * (C' * (1 + |s.im|) ^ N') :=
        mul_le_mul (h s h1 h2) (h' s h1 h2) (norm_nonneg _) ((norm_nonneg _).trans (h s h1 h2))
    _ = _ := by ring
theorem hol_ent {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hp : RankinSelbergTheory.Poly f) : Hol f :=
  ⟨hf.differentiableOn, fun a b _ => by
    obtain ⟨C, N, h⟩ := hp a b
    exact ⟨C, N, fun s h1 h2 => h s h1 h2⟩⟩
theorem hol_const (c : ℂ) : Hol fun _ => c :=
  ⟨differentiableOn_const c, fun a b _ => ⟨‖c‖, 0, fun s _ _ => by simp⟩⟩
section
variable {k : Fld} [NumberField k] [IsTotallyComplex k] {n : ℕ}
theorem side (hA : SelfDualEulerProduct) (hF : FinitePlacesStatement) (hC : ArchimedeanConvergence) (hAr : ArchFunctionalEquation) (hn : 0 < n) {μ : Measure (G k n)} {D : Set (G k n)}
    {ν : Measure (ArchimedeanGL₃ k n)} (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (hν : IsSec ν) {σ τ : Cusp k (Fin n)}
    (uσ : σ.Unitary) (uτ : τ.Unitary) {e₁ u₁ l y e₂ u₂ l' y'} (iσ : RankinSelbergTheory.Ind σ e₁ u₁ l y) (iτ : RankinSelbergTheory.Ind τ e₂ u₂ l' y')
    (hy : ∀ v a, (y v a).re = 0 ∧ (y' v a).re = 0) {P Pd ε} (J : IsLocalFactorData σ τ P Pd ε) {φ φ' : G k n → ℂ}
    (hφ : φ ≠ 0) (hφ' : φ' ≠ 0) (pφ : IsPureWithGoodArchFactor true σ φ) (pφ' : IsPureWithGoodArchFactor false τ φ')
    (Q : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ) {Φv} (hΦ : AdmΦ Φv) {χ l₀ t z} (hχ : IsCh χ l₀ t z) :
    ∃ (h h' : ℂ → ℂ) (x : ℝ), Hol h ∧ Hol h' ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → sJ n l₀ * h' (1 - s) = gI l l' y y' l₀ t s * (∏ᶠ v, ε v (s + z v)) * h s) ∧
      ∀ s : ℂ, x < s.re →
        (∀ a, HasShiftedEulerProduct P z s a → Zad χ μ D (PartialWhittakerCoefficient (χb k true) 1 φ) (PartialWhittakerCoefficient (χb k false) 1 φ') (RankinSelbergTheory.pureTensor₃ Q (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) s = h s * a) ∧
        ∀ a, HasShiftedEulerProduct Pd (-z) s a → Zad χ⁻¹ μ D (dualWhittaker₃ (PartialWhittakerCoefficient (χb k true) 1 φ)) (dualWhittaker₃ (PartialWhittakerCoefficient (χb k false) 1 φ'))
          (FT (RankinSelbergTheory.pureTensor₃ Q (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) s = h' s * a := by
  obtain ⟨w, W, pw, gw⟩ := pφ
  obtain ⟨w', W', pw', gw'⟩ := pφ'
  obtain ⟨cg, cP, cv⟩ := hC k n hn inferInstance
  obtain ⟨Pd₀, hPd₀⟩ := cP Q
  obtain ⟨Pd', hPd⟩ : ∃ Pd' : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ, ⇑Pd' = fun y => (RankinSelbergTheory.D.cS k n : ℂ)⁻¹ * RankinSelbergTheory.ArchimedeanFourierTransform₂ (⇑Q) y :=
    ⟨(RankinSelbergTheory.D.cS k n : ℂ)⁻¹ • Pd₀, funext fun y => by simp [hPd₀]⟩
  obtain ⟨c, c0, hc⟩ := hA k n hn inferInstance μ D ν hμ hD hν
  obtain ⟨x₁, h₁⟩ := hc σ τ φ φ' w w' W W' Q Pd' Φv χ l₀ t z uσ uτ pw pw' hΦ hPd hχ
  obtain ⟨e, e', x₂, de, pe, de', pe', fe, h₂⟩ := hF k n hn σ τ W W' Φv P Pd ε z uσ uτ pw.2.2.1 pw'.2.2.1 hΦ J
    (fun v => (hχ.2.2 v).1)
  have wc := pw.2.2.2.2.1
  have wc' := pw'.2.2.2.2.1
  have wN := pw.2.2.2.2.2
  have wN' := pw'.2.2.2.2.2
  have n1 : ∀ u, LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u → ∀ g, w (u * g) * w' (u * g) = w g * w' g := fun u hu g => by
    rw [wN u hu, wN' u hu]; linear_combination (w g * w' g) * RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanCharacter_true_mul_false u
  have n2' : ∀ u, LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u → ∀ g, archimedeanDualFunction w (u * g) * archimedeanDualFunction w' (u * g) = archimedeanDualFunction w g * archimedeanDualFunction w' g := fun u hu g => by
    show w (RankinSelbergTheory.LocalIntegrandEulerProduct.tI (u * g)) * w' (RankinSelbergTheory.LocalIntegrandEulerProduct.tI (u * g)) = w (RankinSelbergTheory.LocalIntegrandEulerProduct.tI g) * w' (RankinSelbergTheory.LocalIntegrandEulerProduct.tI g)
    rw [RankinSelbergTheory.LocalIntegrandEulerProduct.tI_mul₂]
    exact n1 _ (RankinSelbergTheory.LocalIntegrandEulerProduct.star_archimedean_unipotent hu) _
  have c1 : Continuous (archimedeanDualFunction w) := wc.comp RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanDualInvolution
  have c2 : Continuous (archimedeanDualFunction w') := wc'.comp RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanDualInvolution
  have H₁ := (cv ν w w' Q l₀ hν wc wc' n1 gw gw').1 t
  have H₂ := (cv ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd' (-l₀) hν c1 c2 n2' (cg w gw) (cg w' gw')).1 (-t)
  refine ⟨fun s => c * TwistedArchimedeanZetaIntegral ν w w' Q l₀ t s * e s, fun s => c * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd' (-l₀) (-t) s * e' s, max x₁ x₂,
    hol_mul (hol_mul (hol_const c) H₁) (hol_ent de pe), hol_mul (hol_mul (hol_const c) H₂) (hol_ent de' pe'),
    fun s h0 h1 => ?_, fun s hs => ?_⟩
  · have ha := hAr k n ν σ τ φ φ' w w' W W' Q Pd' e₁ u₁ l y e₂ u₂ l' y' l₀ t hn hν uσ uτ pw pw' hφ hφ' gw gw' hPd iσ iτ hy s h0 h1
    show sJ n l₀ * (c * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd' (-l₀) (-t) (1 - s) * e' (1 - s)) = _ * (_) * (c * TwistedArchimedeanZetaIntegral ν w w' Q l₀ t s * e s)
    rw [fe s]
    linear_combination (c * (∏ᶠ v, ε v (s + z v)) * e s) * ha
  · have s1 : x₁ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have s2 : x₂ < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [(h₁ s s1).1 _ ((h₂ s s2).1 a ha)]; ring
    · rw [(h₁ s s1).2 _ ((h₂ s s2).2 a ha)]; ring
end
section sj
variable {K : Type} [Field K] [NumberField K]
theorem eq_one_on_integral_units_of_local (c : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ →* ℂˣ) (hc : Continuous c) (h : ∀ v (x : (Fv K v)ˣ), ‖x.val‖ = 1 → c (RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.localToFiniteIdele v x) = 1)
    (u : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (hu : u ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K) : c u = 1 := by
  obtain ⟨S, hS⟩ := RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.ker_S c hc
  set P : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := ∏ v ∈ S, RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.localToFiniteIdele v (RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.evH v u) with hP
  have eP : ∀ w, RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.evH w P = ∏ v ∈ S, RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.evH w (RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.localToFiniteIdele v (RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.evH v u)) := fun w => map_prod _ _ _
  have in1 : ∀ w ∈ S, RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.evH w (u * P⁻¹) = 1 := fun w hw => by
    rw [map_mul, map_inv, eP, Finset.prod_eq_single_of_mem w hw fun v _ e => RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.unitComponent_localInclusion_of_ne e.symm _, RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.unitComponent_localInclusion, mul_inv_cancel]
  have out : ∀ w, w ∉ S → RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.evH w (u * P⁻¹) = RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.evH w u := fun w hw => by
    rw [map_mul, map_inv, eP, Finset.prod_eq_one fun v hv => RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.unitComponent_localInclusion_of_ne (by rintro rfl; exact hw hv) _, inv_one, mul_one]
  have hn : ∀ v, ‖(RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.evH v u).val‖ = 1 := AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.1 hu
  have k : c (u * P⁻¹) = 1 := hS _ ⟨AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun w => ?_, fun w hw => ?_⟩
  · have cP : c P = 1 := by
      rw [hP, map_prod]
      exact Finset.prod_eq_one fun v _ => h _ _ (hn v)
    rwa [map_mul, map_inv, cP, inv_one, mul_one] at k
  · by_cases m : w ∈ S
    · rw [← RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.unitComponent_val, in1 w m]; simp
    · rw [← RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.unitComponent_val, out w m]; exact hn w
  · rw [← RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.unitComponent_val, in1 w hw]; rfl
theorem chC_neg (l : ℤ) (u : ℂ) : chC l u (-1) = (-1) ^ l := by simp [chC]
theorem prod_chC_neg_one_mul_prod_eq_one [IsTotallyComplex K] (C : UnitaryIdeleCharacterPair K) {l₁ l₂ t₁ t₂ z₁ z₂} (h₁ : IsCh C.χ₁ l₁ t₁ z₁) (h₂ : IsCh C.χ₂ l₂ t₂ z₂) :
    (∏ v, chC (l₁ v) 0 (-1)) * ∏ v, chC (l₂ v) 0 (-1) = 1 := by
  have hr : ∀ x : CP K → ℂˣ, x = x := fun _ => rfl
  let xm : CP K → ℂˣ := fun _ => -1
  let χ : IdeleGroup₃ K →* ℂˣ := C.χ₁ * C.χ₂
  have cχ : Continuous χ := C.c₁.mul C.c₂
  let c : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ →* ℂˣ := χ.comp (MonoidHom.inr _ _)
  have hc : Continuous c := cχ.comp (continuous_const.prodMk continuous_id)
  set f : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := (principalIdele₂ K (-1)).2 with hf
  have ff : f * f = 1 := by
    have : principalIdele₂ K (-1) * principalIdele₂ K (-1) = 1 := by rw [← map_mul]; simp
    exact congrArg Prod.snd this
  have fU : f ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits K := AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun v => by
    have e : AutomorphicRepresentationsGL.ev v f.val * AutomorphicRepresentationsGL.ev v f.val = 1 := by
      rw [← map_mul, ← Units.val_mul, ff]; simp
    have : ‖AutomorphicRepresentationsGL.ev v f.val‖ * ‖AutomorphicRepresentationsGL.ev v f.val‖ = 1 := by rw [← norm_mul, e]; simp
    nlinarith [norm_nonneg (AutomorphicRepresentationsGL.ev v f.val)]
  have cf : c f = 1 := eq_one_on_integral_units_of_local c hc (fun v x hx => by
    have a := C.unr v x hx
    show χ (1, (localIdeleEmbedding₂ v x).2) = 1
    have : ((1, (localIdeleEmbedding₂ v x).2) : IdeleGroup₃ K) = localIdeleEmbedding₂ v x := rfl
    rw [this]
    show C.χ₁ _ * C.χ₂ _ = 1
    rw [a.1, a.2, one_mul]) f fU
  have dec : principalIdele₂ K (-1) = ((1, xm), 1) * (1, f) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact Subsingleton.elim _ _
    · funext w; exact Units.ext (by simp [principalIdele₂, xm])
    · simp [hf]
  have e1 : χ (principalIdele₂ K (-1)) = 1 := C.rat (-1)
  rw [dec, map_mul] at e1
  have e2 : χ (1, f) = 1 := cf
  rw [e2, mul_one] at e1
  have e3 : ((C.χ₁ ((1, xm), 1) : ℂˣ) : ℂ) * ((C.χ₂ ((1, xm), 1) : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul]
    exact congrArg Units.val e1
  rw [h₁.2.1, h₂.2.1] at e3
  simpa [xm, chC_neg] using e3
theorem sJ_mul_sJ_eq_one [IsTotallyComplex K] (C : UnitaryIdeleCharacterPair K) {l₁ l₂ t₁ t₂ z₁ z₂} (h₁ : IsCh C.χ₁ l₁ t₁ z₁) (h₂ : IsCh C.χ₂ l₂ t₂ z₂) (n : ℕ) :
    sJ n l₁ * sJ n l₂ = 1 := by
  have e : (SymplecticTransfer.Jn n ℂ).val.det * (SymplecticTransfer.Jn n ℂ).val.det = 1 := by
    rw [← det_mul, ← Units.val_mul, SymplecticTransfer.Jn_mul_self_eq_one]; simp
  rcases mul_self_eq_one_iff.1 e with d | d
  · simp [sJ, d, chC]
  · simp only [sJ, d]
    exact prod_chC_neg_one_mul_prod_eq_one C h₁ h₂
end sj
section zero
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem wk0 (χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ) : PartialWhittakerCoefficient χ 1 (0 : G K n → ℂ) = 0 := funext fun g => by simp [PartialWhittakerCoefficient]
theorem ti0 : ti (0 : G K n → ℂ) = 0 := rfl
variable (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K n)) (D : Set (G K n)) (κ : ℝ → ℂ) (a b c d : G K n → ℂ) (Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ)
theorem fourVectorIntegral_zero_first : Lam C μ D κ 0 a b c Φ₁ Φ₂ = 0 := by simp [Lam, FourVectorIntegrand, wk0]
theorem fourVectorIntegral_zero_second : Lam C μ D κ a 0 b c Φ₁ Φ₂ = 0 := by simp [Lam, FourVectorIntegrand]
theorem fourVectorIntegral_zero_third : Lam C μ D κ a b 0 c Φ₁ Φ₂ = 0 := by simp [Lam, FourVectorIntegrand, wk0]
theorem fourVectorIntegral_zero_fourth : Lam C μ D κ a b c 0 Φ₁ Φ₂ = 0 := by simp [Lam, FourVectorIntegrand]
end zero
end SpectralGoodPairs
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsSec IsLocalFactorData pW Adm)
open DedekindConjecture (tf RightConvolution₄ n2 IsHaarFundamentalDomainSetting Pure zI IsUnipotentEquivariant₂)
open UnitaryConverseTheorem.Cp (dualWhittaker₃)
open BaseChangeAndInduction (MeromorphicEq rankinSelbergGammaFactor gC)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace SpectralGoodPairs
theorem sc_of {K : Type} [Field K] [NumberField K] {n : ℕ} {b} {σ : Cusp K (Fin n)} {φ : G K n → ℂ} (h : IsPureWithGoodArchFactor b σ φ) : IsSmoothBoundedCuspidal φ := by
  obtain ⟨w, W, p, _⟩ := h
  exact p.2.1
theorem quad_ne (hM : FoldingMellinInversion) (hFl : AdditiveCharacterChange) (hA : SelfDualEulerProduct) (hF : FinitePlacesStatement) (hC : ArchimedeanConvergence) (hAr : ArchFunctionalEquation) (hS : ContourShift) (hT : TripleProductLFunction₂)
    {k : Fld} [NumberField k] [IsCMField k] (hB : Base k) (D : Dat k) (z) (u) (n : ℕ) (hn : 0 < n) (σ τ : Cusp k (Fin n))
    (μ : Measure (G k n)) (E) (κ) (P₁ P₂ : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ) (Φ₁ Φ₂) (hz : HasCharacterExponents D z) (hu : u ∉ D.Sig)
    (tσ : Tm σ hn) (tτ : Tm τ hn) (ok : Ok D z u σ τ) (hμ : μ.IsHaarMeasure) (hE : IsRationalFundamentalDomain 0 μ E) (hκ : Kap κ)
    (a₁ : AdmΦ Φ₁) (a₂ : AdmΦ Φ₂) (φ₁ φ₁' φ₂ φ₂' : G k n → ℂ) (p₁ : IsPureWithGoodArchFactor true σ φ₁) (p₁' : IsPureWithGoodArchFactor false τ φ₁')
    (p₂ : IsPureWithGoodArchFactor true σ φ₂) (p₂' : IsPureWithGoodArchFactor false τ φ₂') (n₁ : φ₁ ≠ 0) (n₁' : φ₁' ≠ 0) (n₂ : φ₂ ≠ 0) (n₂' : φ₂' ≠ 0) :
    FourVectorIdentity D.C μ E κ φ₁ φ₁' φ₂ φ₂' (RankinSelbergTheory.pureTensor₃ P₁ (RankinSelbergTheory.EqualRankIntegral.PhF Φ₁)) (RankinSelbergTheory.pureTensor₃ P₂ (RankinSelbergTheory.EqualRankIntegral.PhF Φ₂)) := by
  have : IsTotallyComplex k := inferInstance
  have tσ' := tσ
  have tτ' := tτ
  obtain ⟨uσ, -, ⟨e₁, u₁, l, y, iσ, hy⟩, -⟩ := tσ
  obtain ⟨uτ, -, ⟨e₂, u₂, l', y', iτ, hy'⟩, -⟩ := tτ
  have hyy : ∀ v a, (y v a).re = 0 ∧ (y' v a).re = 0 := fun v a => ⟨hy v a, hy' v a⟩
  obtain ⟨P, Pd, ε, J⟩ := RankinSelbergTheory.HeckeEigenvalueBound.exists_local_factor_data RankinSelbergTheory.Main.facEx hn hn uσ uτ
  obtain ⟨ν, hν⟩ := (RankinSelbergTheory.L1.sec k n).1
  obtain ⟨f, g, x₀, Hf, Hg, hfg, hst⟩ := hT k hB D z u n hn σ τ P Pd ε e₁ u₁ l y e₂ u₂ l' y' hz hu tσ' tτ' ok J iσ iτ hyy
  obtain ⟨h₁, h₁', x₁, H₁, H₁', st₁, L₁⟩ := side hA hF hC hAr hn hμ hE hν uσ uτ iσ iτ hyy J n₁ n₁' p₁ p₁' P₁ a₁ hz.1
  obtain ⟨h₂, h₂', x₂, H₂, H₂', st₂, L₂⟩ := side hA hF hC hAr hn hμ hE hν uσ uτ iσ iτ hyy J n₂ n₂' p₂ p₂' P₂ a₂ hz.2
  have hj : sJ n (D.l 0) * sJ n (D.l 1) = 1 := sJ_mul_sJ_eq_one D.C hz.1 hz.2 n
  obtain ⟨A₀, hMel⟩ := hM k n hn
  obtain ⟨e₀, hfl⟩ := hFl k n hn
  have sb₁ : RapidDecayWithFourier (RankinSelbergTheory.pureTensor₃ (⇑P₁) (RankinSelbergTheory.EqualRankIntegral.PhF Φ₁)) := RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor P₁ (RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible a₁).finiteSchwartzBruhat_prod₂
  have sb₂ : RapidDecayWithFourier (RankinSelbergTheory.pureTensor₃ (⇑P₂) (RankinSelbergTheory.EqualRankIntegral.PhF Φ₂)) := RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor P₂ (RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible a₂).finiteSchwartzBruhat_prod₂
  have hκ' : Kap fun x => κ (-x) := ⟨hκ.1.comp contDiff_neg, hκ.2.comp_homeomorph (Homeomorph.neg ℝ)⟩
  set A : ℝ := max (max A₀ 0) (max x₀ (max x₁ x₂)) with hAdef
  have A1 : A₀ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have A2 : 0 ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have A3 : x₀ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have A4 : x₁ ≤ A := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have A5 : x₂ ≤ A := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have sc₁ := sc_of p₁
  have sc₁' := sc_of p₁'
  have sc₂ := sc_of p₂
  have sc₂' := sc_of p₂'
  have T := fun {φ : G k n → ℂ} (h : IsSmoothBoundedCuspidal φ) => RankinSelbergTheory.L2.smoothCuspidal_comp_inverseTranspose h
  have e1 := hMel D.C μ E κ φ₁ φ₁' φ₂ φ₂' _ _ A A1 hμ hE hκ sc₁ sc₁' sc₂ sc₂' sb₁.1 sb₂.1
  have e2 := hMel D.C.dual μ E (fun x => κ (-x)) (ti φ₂) (ti φ₂') (ti φ₁) (ti φ₁') _ _ A A1 hμ hE hκ' (T sc₂) (T sc₂') (T sc₁) (T sc₁') sb₂.2 sb₁.2
  have sh := hS κ (fun s => h₁ s * h₂ s * f s) (fun s => h₁' s * h₂' s * g s) A hκ (hol_mul (hol_mul H₁ H₂) Hf)
    (hol_mul (hol_mul H₁' H₂') Hg) (fun s h0 h1 => by
      show h₁ s * h₂ s * f s = h₁' (1 - s) * h₂' (1 - s) * g (1 - s)
      have A1 := st₁ s h0 h1
      have A2' := st₂ s h0 h1
      rw [hst s h0 h1]
      linear_combination (g (1 - s)) * (-(gI l l' y y' (D.l 1) (D.t 1) s * (∏ᶠ v, ε v (s + z 1 v)) * h₂ s) * A1 -
        sJ n (D.l 0) * h₁' (1 - s) * A2' + h₁' (1 - s) * h₂' (1 - s) * hj)) A2
  have re : ∀ t : ℝ, max x₀ (max x₁ x₂) < ((1 / 2 + (A + t * Complex.I) : ℂ)).re := fun t => by
    have : ((1 / 2 + (A + t * Complex.I) : ℂ)).re = 1 / 2 + A := by simp
    rw [this]
    have : max x₀ (max x₁ x₂) ≤ A := le_max_right _ _
    linarith
  have q1 : ∀ t : ℝ, kh κ (A + t * Complex.I) *
      (Zad D.C.χ₁ μ E (PartialWhittakerCoefficient (χb k true) 1 φ₁) (PartialWhittakerCoefficient (χb k false) 1 φ₁') (RankinSelbergTheory.pureTensor₃ P₁ (RankinSelbergTheory.EqualRankIntegral.PhF Φ₁)) (1 / 2 + (A + t * Complex.I)) *
       Zad D.C.χ₂ μ E (PartialWhittakerCoefficient (χb k true) 1 φ₂) (PartialWhittakerCoefficient (χb k false) 1 φ₂') (RankinSelbergTheory.pureTensor₃ P₂ (RankinSelbergTheory.EqualRankIntegral.PhF Φ₂)) (1 / 2 + (A + t * Complex.I))) =
      kh κ (A + t * Complex.I) * (h₁ (1 / 2 + (A + t * Complex.I)) * h₂ (1 / 2 + (A + t * Complex.I)) * f (1 / 2 + (A + t * Complex.I))) := fun t => by
    have r := re t
    set s : ℂ := 1 / 2 + (A + t * Complex.I)
    have r0 : x₀ < s.re := lt_of_le_of_lt (le_max_left _ _) r
    have r1 : x₁ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) r
    have r2 : x₂ < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) r
    obtain ⟨c₁, c₂, b₁, b₂, l₁, l₂, m₁, m₂, ef, eg⟩ := hfg s r0
    rw [(L₁ s r1).1 _ l₁, (L₂ s r2).1 _ l₂, ef]; ring
  have q2 : ∀ t : ℝ, kh (fun x => κ (-x)) (A + t * Complex.I) *
      (Zad D.C.dual.χ₁ μ E (PartialWhittakerCoefficient (χb k true) 1 (ti φ₂)) (PartialWhittakerCoefficient (χb k false) 1 (ti φ₂')) (FT (RankinSelbergTheory.pureTensor₃ P₂ (RankinSelbergTheory.EqualRankIntegral.PhF Φ₂))) (1 / 2 + (A + t * Complex.I)) *
       Zad D.C.dual.χ₂ μ E (PartialWhittakerCoefficient (χb k true) 1 (ti φ₁)) (PartialWhittakerCoefficient (χb k false) 1 (ti φ₁')) (FT (RankinSelbergTheory.pureTensor₃ P₁ (RankinSelbergTheory.EqualRankIntegral.PhF Φ₁))) (1 / 2 + (A + t * Complex.I))) =
      kh (fun x => κ (-x)) (A + t * Complex.I) * (h₁' (1 / 2 + (A + t * Complex.I)) * h₂' (1 / 2 + (A + t * Complex.I)) * g (1 / 2 + (A + t * Complex.I))) := fun t => by
    have r := re t
    set s : ℂ := 1 / 2 + (A + t * Complex.I)
    have r0 : x₀ < s.re := lt_of_le_of_lt (le_max_left _ _) r
    have r1 : x₁ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) r
    have r2 : x₂ < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) r
    obtain ⟨c₁, c₂, b₁, b₂, l₁, l₂, m₁, m₂, ef, eg⟩ := hfg s r0
    rw [hfl D.C.dual.χ₁ μ E φ₂ φ₂' _ s D.C.dual.c₁ hμ hE sc₂ sc₂' sb₂.2.1, hfl D.C.dual.χ₂ μ E φ₁ φ₁' _ s D.C.dual.c₂ hμ hE sc₁ sc₁' sb₁.2.1]
    have z₂ := (L₂ s r2).2 _ m₂
    have z₁ := (L₁ s r1).2 _ m₁
    have o : ((D.C.dual.χ₁ (principalIdele₂ k e₀) : ℂˣ) : ℂ) * ((D.C.dual.χ₂ (principalIdele₂ k e₀) : ℂˣ) : ℂ) = 1 := by
      have := D.C.dual.rat e₀
      rw [← Units.val_mul, this, Units.val_one]
    show _ * ((_ * Zad D.C.χ₂⁻¹ μ E _ _ _ s) * (_ * Zad D.C.χ₁⁻¹ μ E _ _ _ s)) = _
    rw [z₂, z₁, eg]
    linear_combination (kh (fun x => κ (-x)) (A + t * Complex.I) * (h₁' s * h₂' s * (b₁ * b₂))) * o
  show Lam _ _ _ _ _ _ _ _ _ _ = Lam _ _ _ _ _ _ _ _ _ _
  rw [e1, e2]
  simp only [q1, q2]
  rw [sh]
end SpectralGoodPairs
open SpectralGoodPairs in
theorem SpectralGoodPairs.goodPairsStatement_of (hM : FoldingMellinInversion) (hFl : AdditiveCharacterChange) (hA : SelfDualEulerProduct) (hF : FinitePlacesStatement) (hC : ArchimedeanConvergence) (hAr : ArchFunctionalEquation) (hS : ContourShift) (hT : TripleProductLFunction₂) : GoodPairsStatement := by
  intro k _ _ hB D z u n hn σ τ μ E κ P₁ P₂ Φ₁ Φ₂ hz hu tσ tτ ok hμ hE hκ a₁ a₂ φ₁ φ₁' φ₂ φ₂' p₁ p₁' p₂ p₂'
  by_cases n₁ : φ₁ = 0
  · subst n₁; show Lam _ _ _ _ _ _ _ _ _ _ = Lam _ _ _ _ _ _ _ _ _ _; rw [fourVectorIntegral_zero_first, ti0, fourVectorIntegral_zero_third]
  by_cases n₁' : φ₁' = 0
  · subst n₁'; show Lam _ _ _ _ _ _ _ _ _ _ = Lam _ _ _ _ _ _ _ _ _ _; rw [fourVectorIntegral_zero_second, ti0, fourVectorIntegral_zero_fourth]
  by_cases n₂ : φ₂ = 0
  · subst n₂; show Lam _ _ _ _ _ _ _ _ _ _ = Lam _ _ _ _ _ _ _ _ _ _; rw [fourVectorIntegral_zero_third, ti0, fourVectorIntegral_zero_first]
  by_cases n₂' : φ₂' = 0
  · subst n₂'; show Lam _ _ _ _ _ _ _ _ _ _ = Lam _ _ _ _ _ _ _ _ _ _; rw [fourVectorIntegral_zero_fourth, ti0, fourVectorIntegral_zero_second]
  exact quad_ne hM hFl hA hF hC hAr hS hT hB D z u n hn σ τ μ E κ P₁ P₂ Φ₁ Φ₂ hz hu tσ tτ ok hμ hE hκ a₁ a₂ φ₁ φ₁' φ₂ φ₂' p₁ p₁' p₂ p₂' n₁ n₁' n₂ n₂'
end CyclicBaseChange.E.S
end
end
section
open NumberField Filter Topology Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.SpectralGoodPairs
open LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja
open SymplecticTransfer (qv)
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {e : ℂ → ℂ}
theorem normPow_add₂ (s z : ℂ) : Xs v (s + z) = Xs v s * Xs v z := by
  simp only [Xs, neg_add, Complex.cpow_add _ _ (qc0 (v := v))]
theorem la_comp_add_const (h : La v e) (z : ℂ) : La v fun s => e (s + z) := by
  obtain ⟨p, N, h⟩ := h
  refine ⟨C ((Xs v z ^ N)⁻¹) * p.comp (C (Xs v z) * Polynomial.X), N, fun s => ?_⟩
  have a := h (s + z)
  rw [normPow_add₂, mul_pow] at a
  have b := pow_ne_zero N (residueCardNegPow_ne_zero (v := v) z)
  simp only [eval_mul, eval_C, eval_comp, eval_X]
  rw [mul_comm (Xs v z) (Xs v s), ← a]
  field_simp
theorem ev_shift {p : ℂ → Prop} (h : ∀ᶠ s in lR, p s) (z : ℂ) : ∀ᶠ s in lR, p (s + z) := by
  obtain ⟨x, hx⟩ := ev_lR.1 h
  exact ev_lR.2 ⟨x - z.re, fun s hs => hx _ (by simp only [Complex.add_re]; linarith)⟩
def tT (v : AdelicSymplecticBasics.Pl F) : ℂ := ((2 * Real.pi / Real.log (qv v) : ℝ) : ℂ) * Complex.I
theorem lq : 0 < Real.log (qv v) := Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ v)
theorem q_cpow (w : ℂ) : (qv v : ℂ) ^ w = Complex.exp ((Real.log (qv v) : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (qc0 (v := v)), Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ v).le]
theorem normPow_T : Xs v (tT v) = 1 := by
  have L : (Real.log (qv v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lq (v := v)).ne'
  have : (Real.log (qv v) : ℂ) * -tT v = -(2 * Real.pi * Complex.I) := by
    simp only [tT]; push_cast; field_simp
  rw [Xs, q_cpow, this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
theorem normPow_per (s : ℂ) : Xs v (s + tT v) = Xs v s := by rw [normPow_add₂, normPow_T, mul_one]
theorem periodic_of_la (h : La v e) (s : ℂ) : e (s + tT v) = e s := by
  obtain ⟨p, N, h⟩ := h
  have a := h (s + tT v)
  rw [normPow_per, ← h s] at a
  exact mul_right_cancel₀ (pow_ne_zero N (residueCardNegPow_ne_zero s)) a
theorem pw {A Q : ℂ → ℂ} (lA : La v A) (lQ : La v Q) (hQ : ∀ᶠ s in lR, Q s ≠ 0) {c : ℂ} (c0 : c ≠ 0) {r : ℝ} (r0 : 0 < r)
    (h : ∀ᶠ s in lR, A s = c * (r : ℂ) ^ s * Q s) : ∃ a : ℤ, ∀ s : ℂ, (r : ℂ) ^ s = (qv v : ℂ) ^ ((a : ℂ) * s) := by
  obtain ⟨x, hx⟩ := ev_lR.1 (hQ.and h)
  have h1 := hx ((x + 1 : ℝ) : ℂ) (by simp)
  have h2 := (hx (((x + 1 : ℝ) : ℂ) + tT v) (by simp [tT])).2
  set s : ℂ := ((x + 1 : ℝ) : ℂ)
  have rc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 r0.ne'
  rw [periodic_of_la lA, periodic_of_la lQ, Complex.cpow_add _ _ rc, h1.2] at h2
  have rs : (r : ℂ) ^ s ≠ 0 := by rw [Complex.cpow_def_of_ne_zero rc]; exact Complex.exp_ne_zero _
  have t1 : (r : ℂ) ^ tT v = 1 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero c0 rs) h1.1) (by linear_combination -h2)
  rw [Complex.cpow_def_of_ne_zero rc, ← Complex.ofReal_log r0.le, Complex.exp_eq_one_iff] at t1
  obtain ⟨a, ha⟩ := t1
  have L : (Real.log (qv v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lq (v := v)).ne'
  have pi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e1 : (Real.log r : ℂ) = a * (Real.log (qv v) : ℂ) := by
    simp only [tT] at ha
    push_cast at ha
    field_simp at ha
    linear_combination ha
  refine ⟨a, fun w => ?_⟩
  rw [Complex.cpow_def_of_ne_zero rc, q_cpow, ← Complex.ofReal_log r0.le, e1]
  ring_nf
theorem la_qv_cpow_int_mul (a : ℤ) : La v fun s => (qv v : ℂ) ^ ((a : ℂ) * s) := by
  obtain ⟨k, rfl | rfl⟩ := a.eq_nat_or_neg
  · have : (fun s : ℂ => (qv v : ℂ) ^ (((k : ℤ) : ℂ) * s)) = (fun s : ℂ => (qv v : ℂ) ^ s) ^ k :=
      funext fun s => by simp [Complex.cpow_nat_mul]
    rw [this]; exact isLaurentInNegPow_residueCard_cpow.pow k
  · have : (fun s : ℂ => (qv v : ℂ) ^ (((-(k : ℤ) : ℤ) : ℂ) * s)) = (fun s : ℂ => (Polynomial.X : ℂ[X]).eval (Xs v s)) ^ k :=
      funext fun s => by
        have : ((-(k : ℤ) : ℤ) : ℂ) * s = (k : ℂ) * (-s) := by push_cast; ring
        simp only [Pi.pow_apply, eval_X]
        rw [this, Complex.cpow_nat_mul, Xs]
    rw [this]; exact La.pow (isLaurentPolynomialIn_eval Polynomial.X) k
theorem abs_core {P Pd : ℂ[X]} (h1 : P.eval 0 = 1) (h2 : Pd.eval 0 = 1) {η : ℂ → ℂ} (hη : LocalHarmonicAnalysis.Ja.Mono v η) {z₁ z₂ : ℂ}
    {J Jd A B : ℂ → ℂ} (lA : La v A) (lB : La v B)
    (eA : ∀ᶠ s in lR, A s = J s * (P.eval (Xs v (s + z₁)) * P.eval (Xs v (s + z₂))))
    (eB : ∀ᶠ s in lR, B s = Jd s * (Pd.eval (Xs v (s + -z₂)) * Pd.eval (Xs v (s + -z₁))))
    (fe : ∀ s, B (1 - s) = η (s + z₂) * η (s + z₁) * A s) (mJ : IsMonomialFarRight J) (mJd : IsMonomialFarRight Jd) :
    (∃ x : ℝ, ∀ s : ℂ, x < s.re → J s = 0 ∧ Jd s = 0) ∨ ∃ (C : ℂ) (j : ℤ), C ≠ 0 ∧ ∀ s : ℂ,
      η (s + z₂) * η (s + z₁) * (P.eval (Xs v (s + z₁)) * P.eval (Xs v (s + z₂))) =
        C * (qv v : ℂ) ^ (-((j : ℂ) * s)) * (Pd.eval (Xs v (1 - s + -z₂)) * Pd.eval (Xs v (1 - s + -z₁))) := by
  set PP : ℂ → ℂ := fun s => P.eval (Xs v (s + z₁)) * P.eval (Xs v (s + z₂)) with hPPd
  set QQ : ℂ → ℂ := fun s => Pd.eval (Xs v (s + -z₂)) * Pd.eval (Xs v (s + -z₁)) with hQQd
  have lPP : La v PP := (la_comp_add_const (isLaurentPolynomialIn_eval P) z₁).mul (la_comp_add_const (isLaurentPolynomialIn_eval P) z₂)
  have lQQ : La v QQ := (la_comp_add_const (isLaurentPolynomialIn_eval Pd) (-z₂)).mul (la_comp_add_const (isLaurentPolynomialIn_eval Pd) (-z₁))
  have P0 : P ≠ 0 := fun h => by simp [h] at h1
  have Pd0 : Pd ≠ 0 := fun h => by simp [h] at h2
  have hPP : ∀ᶠ s in lR, PP s ≠ 0 := ((ev_shift (poly_ev (v := v) P0) z₁).and (ev_shift (poly_ev (v := v) P0) z₂)).mono
    fun s a => mul_ne_zero a.1 a.2
  have hQQ : ∀ᶠ s in lR, QQ s ≠ 0 := ((ev_shift (poly_ev (v := v) Pd0) (-z₂)).and (ev_shift (poly_ev (v := v) Pd0) (-z₁))).mono
    fun s a => mul_ne_zero a.1 a.2
  have hn : ∀ s, η s ≠ 0 := hη.ne
  have AB : (∀ s, A s = 0) → ∀ s, B s = 0 := fun h s => by
    have := fe (1 - s); rw [sub_sub_cancel, h, mul_zero] at this; exact this
  have BA : (∀ s, B s = 0) → ∀ s, A s = 0 := fun h s => by
    have := fe s
    rw [h] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero (hn _) (hn _))
  have fin : (∀ s, A s = 0) → ∃ x : ℝ, ∀ s : ℂ, x < s.re → J s = 0 ∧ Jd s = 0 := fun h => ev_lR.1 (by
    filter_upwards [eA, eB, hPP, hQQ] with s a b c d
    rw [h] at a; rw [AB h] at b
    exact ⟨(mul_eq_zero.1 a.symm).resolve_right c, (mul_eq_zero.1 b.symm).resolve_right d⟩)
  have tA : (∀ᶠ s in lR, J s = 0) → ∀ s, A s = 0 := fun h => congrFun (lA.zero
    ((h.and eA).mono fun s a => by rw [a.2, a.1, zero_mul]).frequently)
  have tB : (∀ᶠ s in lR, Jd s = 0) → ∀ s, B s = 0 := fun h => congrFun (lB.zero
    ((h.and eB).mono fun s a => by rw [a.2, a.1, zero_mul]).frequently)
  obtain ⟨c, r, x, r0, hJ⟩ := mJ
  obtain ⟨d, r', x', r0', hJd⟩ := mJd
  by_cases c0 : c = 0
  · exact .inl (fin (tA (ev_lR.2 ⟨x, fun s hs => by rw [hJ s hs, c0, zero_mul]⟩)))
  by_cases d0 : d = 0
  · exact .inl (fin (BA (tB (ev_lR.2 ⟨x', fun s hs => by rw [hJd s hs, d0, zero_mul]⟩))))
  have hJ' : ∀ᶠ s in lR, J s = c * (r : ℂ) ^ s := ev_lR.2 ⟨x, hJ⟩
  have hJd' : ∀ᶠ s in lR, Jd s = d * (r' : ℂ) ^ s := ev_lR.2 ⟨x', hJd⟩
  obtain ⟨a, ha⟩ := pw lA lPP hPP c0 r0 ((eA.and hJ').mono fun s p => by rw [p.1, p.2])
  obtain ⟨b, hb⟩ := pw lB lQQ hQQ d0 r0' ((eB.and hJd').mono fun s p => by rw [p.1, p.2])
  have gA : A = fun s => c * (qv v : ℂ) ^ ((a : ℂ) * s) * PP s := lA.ext (((isLaurentPolynomialIn_const c).mul (la_qv_cpow_int_mul a)).mul lPP)
    ((eA.and hJ').mono fun s p => by rw [p.1, p.2, ha])
  have gB : B = fun s => d * (qv v : ℂ) ^ ((b : ℂ) * s) * QQ s := lB.ext (((isLaurentPolynomialIn_const d).mul (la_qv_cpow_int_mul b)).mul lQQ)
    ((eB.and hJd').mono fun s p => by rw [p.1, p.2, hb])
  have q0 := qc0 (v := v)
  have Qb : (qv v : ℂ) ^ (b : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero q0]; exact Complex.exp_ne_zero _
  refine .inr ⟨d * (qv v : ℂ) ^ (b : ℂ) / c, a + b, div_ne_zero (mul_ne_zero d0 Qb) c0, fun s => ?_⟩
  have th := fe s
  rw [gB, gA] at th
  beta_reduce at th
  set Y := (qv v : ℂ) ^ ((a : ℂ) * s) with hY
  have Y0 : Y ≠ 0 := by rw [hY, Complex.cpow_def_of_ne_zero q0]; exact Complex.exp_ne_zero _
  set Z := (qv v : ℂ) ^ (-(((a + b : ℤ) : ℂ) * s)) with hZd
  set W := (qv v : ℂ) ^ (-((b : ℂ) * s)) with hWd
  set V := (qv v : ℂ) ^ ((b : ℂ) * (1 - s)) with hVd
  have hZ : Z * Y = W := by
    rw [hZd, hY, hWd, ← Complex.cpow_add _ _ q0]; congr 1; push_cast; ring
  have hB : V = (qv v : ℂ) ^ (b : ℂ) * W := by
    rw [hVd, hWd, ← Complex.cpow_add _ _ q0]; congr 1; ring
  have hc : c * (d * (qv v : ℂ) ^ (b : ℂ) / c) = d * (qv v : ℂ) ^ (b : ℂ) := by field_simp
  refine mul_left_cancel₀ (mul_ne_zero c0 Y0) ?_
  show c * Y * (η (s + z₂) * η (s + z₁) * PP s) = c * Y * (d * (qv v : ℂ) ^ (b : ℂ) / c * Z * QQ (1 - s))
  linear_combination -th + d * QQ (1 - s) * hB - Y * Z * QQ (1 - s) * hc - d * (qv v : ℂ) ^ (b : ℂ) * QQ (1 - s) * hZ
end CyclicBaseChange.E.S.SpectralGoodPairs
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne)
open BaseChangeAndInduction (MeromorphicEq rankinSelbergGammaFactor)
namespace SpectralGoodPairs
open LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB
open SymplecticTransfer (qv)
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
open SymplecticTransfer AdelicSymplecticBasics in
theorem mono_s {ρ ρ' : Rp (GLv (Fin n) v)} {P Pd : ℂ[X]} {ε : ℂ → ℂ} {ψ : AddChar (AdelicSymplecticBasics.Fv F v) Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1)
    (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε) : LocalHarmonicAnalysis.Ja.Mono v fun s => centralCharacterNegOne ρ' ^ (n - 1) * ε s := by
  obtain ⟨c, h⟩ := exists_conductor ψ hc h1
  have hH : ∀ φ : SymplecticTransfer.SchwartzBruhatSpace n v, hat ψ φ.1 = (((selfDualVolume₂ ψ ^ n : ℝ) : ℂ) • Cond.W h φ).1 := fun _ => rfl
  refine mono_gen L.1 L.2.1 ?_ ?_
  · rintro _ ⟨W, hW, W', hW', Φ, hΦ, rfl⟩ e q
    obtain ⟨e', q'⟩ := L.2.1.2.1 _ ⟨W, hW, W', hW', hat ψ Φ, hH ⟨Φ, hΦ⟩ ▸ Subtype.prop _, rfl⟩
    exact ⟨e', (quot_iff.1 q').1, L.2.2 _ hW _ hW' _ hΦ e e' q q'⟩
  · rintro _ ⟨W, hW, W', hW', Φ, hΦ, rfl⟩ e' q'
    let φ := ((selfDualVolume₂ ψ ^ n : ℝ) : ℂ)⁻¹ • InverseFourierOperator h ⟨Φ, hΦ⟩
    obtain ⟨e, q⟩ := L.1.2.1 _ ⟨W, hW, W', hW', φ.1, φ.2, rfl⟩
    refine ⟨e, (quot_iff.1 q).1, L.2.2 _ hW _ hW' _ φ.2 e e' q ?_⟩
    rwa [hH, map_smul, smul_inv_smul₀ (selfDualVolume_pow_ne_zero hc h1 n), fourier_inverseFourierOperator h]
theorem laurent_finset_sum₃ {ι : Type} (T : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ c, La v (f c)) : La v fun s => ∑ c ∈ T, f c s := by
  induction T using Finset.induction_on with
  | empty => simpa using isLaurentPolynomialIn_const (x := Xs v) 0
  | insert a T ha ih =>
    have := (h a).add ih
    convert this using 1
    funext s; simp [Finset.sum_insert ha]
theorem ev_den {Pd : ℂ[X]} (h2 : Pd.eval 0 = 1) (z : ℂ) : ∀ᶠ s in codiscrete ℂ, Pd.eval (Xs v (1 - s + -z)) ≠ 0 := by
  have Pd0 : Pd ≠ 0 := fun h => by simp [h] at h2
  have d : Differentiable ℂ fun s => Pd.eval (Xs v (1 - s + -z)) := by
    have : Differentiable ℂ fun s : ℂ => Xs v (1 - s + -z) := fun s => by
      simp only [Xs]
      exact DifferentiableAt.const_cpow (by fun_prop) (.inl qc0)
    exact Pd.differentiable.comp this
  obtain ⟨x, hx⟩ := ev_lR.1 (poly_ev (v := v) Pd0)
  have h0 : Pd.eval (Xs v (1 - (1 - ((x + 1 : ℝ) : ℂ) - z) + -z)) ≠ 0 := by
    have e : (1 - (1 - ((x + 1 : ℝ) : ℂ) - z) + -z) = ((x + 1 : ℝ) : ℂ) := by ring
    rw [e]; exact hx _ (by simp)
  exact AnalyticOnNhd.preimage_zero_mem_codiscrete (fun s _ => d.analyticAt s) h0
end SpectralGoodPairs
open SpectralGoodPairs LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja in
theorem SpectralGoodPairs.localMonomialRelation_holds : LocalMonomialRelation := by
  intro K _ _ n hn v ρ ρ' z₁ z₂ m W₁ W₁' W₂ W₂' P₁ P₂ hLE good nMG mem J Jd mJ mJd
  obtain ⟨P₀, Pd₀, ε₀, h₀⟩ := hLE
  let t := Classical.epsilon fun t : ℂ[X] × ℂ[X] × (ℂ → ℂ) => HasPairLAndEpsilonFactors ρ ρ' (psi v) t.1 t.2.1 t.2.2
  have hL : HasPairLAndEpsilonFactors ρ ρ' (psi v) t.1 t.2.1 t.2.2 :=
    Classical.epsilon_spec (p := fun t : ℂ[X] × ℂ[X] × (ℂ → ℂ) => HasPairLAndEpsilonFactors ρ ρ' (psi v) t.1 t.2.1 t.2.2) ⟨(P₀, Pd₀, ε₀), h₀⟩
  have gE : ∀ w, rankinSelbergGammaFactor ρ ρ' (psi v) w = t.2.2 w * t.1.eval (Xs v w) / t.2.1.eval (Xs v (1 - w)) := fun w => rfl
  generalize t = t' at hL gE
  obtain ⟨P, Pd, ε⟩ := t'
  simp only at hL gE
  have L : LEpsilonFactorsOfEq ρ ρ' (psi v) P Pd ε := by
    rcases hL with ⟨l, _⟩ | ⟨l, _⟩ | ⟨h, L⟩
    · exact absurd l (lt_irrefl _)
    · exact absurd l (lt_irrefl _)
    · exact L
  have hc := psi_cont v
  have h1 := psi_ne v
  have hη := mono_s hc h1 L
  set sg := centralCharacterNegOne ρ' ^ (n - 1) with hsg
  have sg0 : sg ≠ 0 := left_ne_zero_of_mul (hη.ne 0)
  choose e₁ e₁' q₁ q₁' f₁ using fun c => RankinSelbergTheory.functional_equation_equal_rank hc h1 L (mem c).1 (mem c).2.2.1 (mem c).2.2.2.2.1
  choose e₂ e₂' q₂ q₂' f₂ using fun c => RankinSelbergTheory.functional_equation_equal_rank hc h1 L (mem c).2.1 (mem c).2.2.2.1 (mem c).2.2.2.2.2
  have lA : La v fun s => ∑ c, e₁ c (s + z₁) * e₂ c (s + z₂) := laurent_finset_sum₃ _ fun c =>
    (la_comp_add_const (quot_iff.1 (q₁ c)).1 z₁).mul (la_comp_add_const (quot_iff.1 (q₂ c)).1 z₂)
  have lB : La v fun s => ∑ c, e₂' c (s + -z₂) * e₁' c (s + -z₁) := laurent_finset_sum₃ _ fun c =>
    (la_comp_add_const (quot_iff.1 (q₂' c)).1 (-z₂)).mul (la_comp_add_const (quot_iff.1 (q₁' c)).1 (-z₁))
  have eA : ∀ᶠ s in lR, (∑ c, e₁ c (s + z₁) * e₂ c (s + z₂)) = J s * (P.eval (Xs v (s + z₁)) * P.eval (Xs v (s + z₂))) := by
    filter_upwards [eventually_all.2 fun c => ev_shift (quot_iff.1 (q₁ c)).2 z₁,
      eventually_all.2 fun c => ev_shift (quot_iff.1 (q₂ c)).2 z₂] with s a b
    show _ = (∑ c, _) * _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [a c, b c]; ring
  have eB : ∀ᶠ s in lR, (∑ c, e₂' c (s + -z₂) * e₁' c (s + -z₁)) = Jd s * (Pd.eval (Xs v (s + -z₂)) * Pd.eval (Xs v (s + -z₁))) := by
    filter_upwards [eventually_all.2 fun c => ev_shift (quot_iff.1 (q₂' c)).2 (-z₂),
      eventually_all.2 fun c => ev_shift (quot_iff.1 (q₁' c)).2 (-z₁)] with s a b
    show _ = (∑ c, _) * _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [a c, b c, ← sub_eq_add_neg, ← sub_eq_add_neg]; ring
  have fe : ∀ s, (∑ c, e₂' c (1 - s + -z₂) * e₁' c (1 - s + -z₁)) =
      (sg * ε (s + z₂)) * (sg * ε (s + z₁)) * ∑ c, e₁ c (s + z₁) * e₂ c (s + z₂) := fun s => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have a₁ : 1 - s + -z₁ = 1 - (s + z₁) := by ring
    have a₂ : 1 - s + -z₂ = 1 - (s + z₂) := by ring
    rw [a₁, a₂, f₁ c (s + z₁), f₂ c (s + z₂)]; ring
  rcases abs_core L.1.1 L.2.1.1 hη lA lB eA eB fe mJ mJd with h | ⟨C, j, C0, key⟩
  · exact h
  exfalso
  refine nMG ⟨C / (sg * sg), j, div_ne_zero C0 (mul_ne_zero sg0 sg0), ?_⟩
  filter_upwards [ev_den (v := v) L.2.1.1 z₁, ev_den (v := v) L.2.1.1 z₂] with s d₁ d₂
  have k := key s
  rw [gE, gE]
  have a₁ : 1 - (s + z₁) = 1 - s + -z₁ := by ring
  have a₂ : 1 - (s + z₂) = 1 - s + -z₂ := by ring
  rw [a₁, a₂, div_mul_div_comm, div_eq_iff (mul_ne_zero d₁ d₂)]
  have hcc : sg * sg * (C / (sg * sg)) = C := by field_simp
  refine mul_left_cancel₀ (mul_ne_zero sg0 sg0) ?_
  linear_combination k - (SymplecticTransfer.qv v : ℂ) ^ (-((j : ℂ) * s)) * (Pd.eval (Xs v (1 - s + -z₁)) * Pd.eval (Xs v (1 - s + -z₂))) * hcc
end CyclicBaseChange.E.S
end
end
section
namespace CyclicBaseChange.E.S
theorem quad (hM : FoldingMellinInversion) (hFl : AdditiveCharacterChange) (hA : SelfDualEulerProduct) (hF : FinitePlacesStatement) (hC : ArchimedeanConvergence) (hAr : ArchFunctionalEquation) (hS : ContourShift) (hT : TripleProductLFunction₂) : GoodPairsStatement :=
  SpectralGoodPairs.goodPairsStatement_of hM hFl hA hF hC hAr hS hT
theorem localMonomialRelation_holds₂ : LocalMonomialRelation := SpectralGoodPairs.localMonomialRelation_holds
end CyclicBaseChange.E.S
end
