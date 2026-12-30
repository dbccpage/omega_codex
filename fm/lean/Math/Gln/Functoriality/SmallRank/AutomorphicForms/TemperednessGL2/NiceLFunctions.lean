import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.Niceness
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.H
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.QuadraticBaseChangeDatum
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)
open TotallyRealFunctoriality.Ba (InducedArchimedeanData)

theorem continuousOn_archimedeanGammaGL2 {k' : Fld} [NumberField k'] {L : CP k' → Fin 2 → ℤ} {Z : CP k' → Fin 2 → ℂ} {α : ℝ}
    (hZ : ∀ w i, |(Z w i).re| ≤ α) (w : CP k') (l : ℤ) (t : ℝ) :
    ContinuousOn (archimedeanGammaGL2 L Z w l t) {s | α < s.re ∧ s.re < 1 - α} := fun s hs => by
  have b : ∀ i, (s + (Z w i + t * I)).re < 1 := fun i => by
    have := le_trans (le_abs_self _) (hZ w i)
    have h2 := hs.2
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
    linarith
  have : ContinuousAt (fun s => gC (L w 0 + l) (Z w 0 + t * I) s * gC (L w 1 + l) (Z w 1 + t * I) s) s :=
    (TotallyRealFunctoriality.InductionCentralCharacter.continuousAt_complexGammaFactor _ _ s (b 0)).mul (TotallyRealFunctoriality.InductionCentralCharacter.continuousAt_complexGammaFactor _ _ s (b 1))
  exact this.continuousWithinAt

variable [Fact AutomorphicRepresentationsGL.CharCusp]

theorem niceG (hAI : AI2) (hP1 : P1) (hWO : WeakLiftFormalProperties) (hG : Glob) (hE : LocalExponentBounds) (hP : AutomorphicTensorProduct.Places) (hFE : RankinSelbergTheory.GlobalFunctionalEquation₂) (hG1 : G1I)
    (hEu : RankinSelbergEulerProduct) (hMu : DatumEulerProductConverges) (hEp : EpsUnr) (hAr : Arch) (hNS : NonsplitLocalFactorsMatch) (hQ : FunctionalEquationWithoutAuxFactor) (hDu : InducedPairNoPole) : Nice := by
  intro k k' _ _ s σ η C tc π d L Z α hu hUp hns v₀ w₀ w₀' θ hv₀ hs₀ hw₀ hw₀' hne hθ hθi hr₀ hr₀' hθσ φ hφD
  have hU : ∀ v w e e', IsSplitCompletionIso (incl C.le) v w e → IsSplitCompletionIso (incl C.le) v w e' → e' = e := fun _ _ _ _ a b => isSplitCompletionIso_unique b a
  have hS : ∀ w, w ∈ ({w₀, w₀'} : Finset (AutomorphicTensorProduct.Pl k')) ↔ und C.le w = v₀ := by
    have e1 : ({w₀, w₀'} : Set (AutomorphicTensorProduct.Pl k')) = {w | und C.le w = v₀} :=
      Set.eq_of_subset_of_ncard_le (by rintro w (rfl | rfl) <;> assumption)
        (by rw [Set.ncard_pair hne, show {w | und C.le w = v₀}.ncard = _ from hv₀, relfinrank_cyc C Nat.prime_two])
        (fib_finite _ _)
    intro w; have := Set.ext_iff.1 e1 w; simpa using this
  have hov : ov C.le v₀ = {w₀, w₀'} := Finset.ext fun w => by rw [BaseChangeAndInduction.mem_placesOver₆, hS]
  obtain ⟨K, F, hK⟩ := v0_place hG hE hP C hU hu hθ hv₀ hs₀ fun w hw => by
    rcases Finset.mem_insert.1 ((hS w).2 hw) with rfl | h
    · exact hr₀
    · rw [Finset.mem_singleton.1 h]; exact hr₀'
  obtain ⟨β, hβ⟩ := φ.unr
  have hrp : IsEmpty (RP k') := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (tc.isComplex w.1)) w.2⟩
  refine ⟨|β| + 2, K, F, fun μ e' t l r hμ hμS hAt => ?_⟩
  have hτ : UH (θ.hmul μ) := fun a => by simp [Hecke.hmul, hθ a, hμ a]
  obtain ⟨Sg, hSu, hW, hX⟩ := sigma_ex hAI hP1 hWO C tc hτ (hθσ μ hμ (hμS _ (by simp)) (hμS _ (by simp)))
  have hnD := hDu k k' s σ η C π Sg θ μ w₀ hu (hw₀ ▸ hv₀) (hw₀ ▸ hs₀) hr₀ (hμS _ (by simp)) hX
  obtain ⟨E, Ed, dE, pE, dEd, pEd, hprod⟩ := hEu k 2 2 Sg π two_pos two_pos hSu hu hnD
  obtain ⟨a, b, hab⟩ := hFE k 2 2 Sg π two_pos two_pos hSu hu
  have hGam := hab Sg π hSu hu (BaseChangeAndInduction.SupportCharacterSeparation.same_self Sg) (BaseChangeAndInduction.SupportCharacterSeparation.same_self π)
  obtain ⟨c, c0, c1, cloc, cinf⟩ := hG1 k k' 2 s σ η C Nat.prime_two (cf (θ.hmul μ).cusp one_pos) {cf Sg two_pos}
    (hecke_unit hτ) (unitary_singleton_cusp₂ two_pos hSu) hW
  have hAτ : AtInf (θ.hmul μ) e' t l r := ⟨fun w => (hrp.false w).elim, fun w x => by
    rw [← hAt.2 w x, show (θ.hmul μ).co w x = θ.co w x * μ.co w x from rfl, hθi, one_mul]⟩
  have hA := hAr k k' s σ η C tc π Sg d L Z α (θ.hmul μ) c e' t l r a b hu hUp hτ hSu hAτ cinf hGam
  have csp : ∀ v, SplitIn C.le v → c v = 1 := fun v hv =>
    BaseChangeAndInduction.constSplit hG hP k k' 2 s σ η C Nat.prime_two (cf (θ.hmul μ).cusp one_pos) (cf Sg two_pos) (hecke_unit hτ) hSu hW hX
      v (c v) hv fun χ hχ => by simpa only [Multiset.map_singleton, Multiset.prod_singleton] using cloc v χ hχ
  obtain ⟨L0, Ld0, γ0⟩ := hK μ Sg hμ (fun w hw => hμS w ((hS w).2 hw)) hX
  have loc : ∀ v, (∀ s', ∏ w ∈ ov C.le v, ((φ.D w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (ch (lch μ w)) a) s').prod =
        evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (localComponentClass Sg v) (localComponentClass π v)) s') ∧
      (∀ s', ∏ w ∈ ov C.le v, ((φ.D w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (mirrorClass (ch (lch μ w))) (mirrorClass a)) s').prod =
        evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (mirrorClass (localComponentClass Sg v)) (mirrorClass (localComponentClass π v))) s') ∧
      MeromorphicEq (fun s' => ∏ w ∈ ov C.le v, ((φ.D w).map fun a => gam (ch (lch μ w)) a (ψv w) s').prod)
        fun s' => c v ^ 2 * gam (localComponentClass Sg v) (localComponentClass π v) (ψv v) s' := fun v => by
    rw [hφD]
    by_cases hv : SplitIn C.le v
    · refine ⟨split_place_L hG hE hP C hU hu hθ hμ hX hv, dualL_prod_split_place hG hE hP C hU hu hθ hμ hX hv, ?_⟩
      simpa only [csp v hv, one_pow, one_mul] using split_place_gam hG hE hP C hU hu hX hv
    · obtain ⟨w, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton hP C Nat.prime_two v).1 hv
      have := hNS k k' s σ η C π Sg θ μ c v w hu hSu hθ hμ hw (hns v hv) (cloc v)
      simpa only [hw, Finset.prod_singleton] using this
  have gS : ∀ v, 0 < dm (localComponentClass Sg v) ∧ IsGenericClass (ψv v) (localComponentClass Sg v) := fun v => by
    obtain ⟨-, -, -, d, g, -⟩ := hG k 2 Sg v two_pos; exact ⟨by rw [d]; norm_num, g⟩
  have gπ : ∀ v, 0 < dm (localComponentClass π v) ∧ IsGenericClass (ψv v) (localComponentClass π v) := fun v => by
    obtain ⟨-, -, -, d, g, -⟩ := hG k 2 π v two_pos; exact ⟨by rw [d]; norm_num, g⟩
  refine ⟨E, Ed, dE, pE, dEd, pEd, fun P Pd ε hLE => ⟨fun s' hs' => ?_, fun s' h1 h2 => ?_⟩⟩
  · have hb := le_abs_self β
    have h0 := abs_nonneg β
    obtain ⟨m1, m2⟩ := hMu k' _ 2 φ μ β hμ hβ s' (by linarith)
    obtain ⟨p1, p2⟩ := hprod s' (by linarith)
    constructor
    · convert regroup C.le hS (L0 s') (fun v _ => (loc v).1 s') m1 p1 using 4 with w
      exact Multiset.map_congr rfl fun a ha => by rw [AutomorphicTensorProduct.lp_eq (WeilDeligneTheory.F.psi_good _) (gammaData_of_localFactors φ μ hLE w.2 ha)]
    · convert regroup C.le hS (Ld0 s') (fun v _ => (loc v).2.1 s') m2 p2 using 4 with w
      exact Multiset.map_congr rfl fun a ha => by rw [AutomorphicTensorProduct.lp_dual (WeilDeligneTheory.F.psi_good _) (gammaData_of_localFactors φ μ hLE w.2 ha)]
  · set εD : AutomorphicTensorProduct.Pl k' → ℂ → ℂ := fun w =>
      if w ∈ ({w₀, w₀'} : Finset (AutomorphicTensorProduct.Pl k')) then 1 else fun s' => ((φ.D w).map fun a => ε w a s').prod with hεD
    have ae : ∀ᶠ w in cofinite, εD w = 1 := by
      filter_upwards [hβ, ae_unr hG μ, hEp k'] with w h3 ⟨y, hy⟩ h5
      simp only [hεD]; split_ifs with hw
      · rfl
      · funext s'
        refine Multiset.prod_eq_one fun x hx => ?_
        obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.1 hx
        obtain ⟨z, -, rfl⟩ := h3 a' ha'
        have d := gammaData_of_localFactors φ μ hLE hw ha'
        rw [hy] at d
        rw [h5 y z _ _ _ d]; rfl
    have B := Filter.eventually_cofinite.1 ae
    have B' := Filter.eventually_cofinite.1 c1
    have d0 := gammaData_classEpsilonFactor (WeilDeligneTheory.F.psi_good _) (gS v₀).1 (gπ v₀).1 (gS v₀).2 (gπ v₀).2
    have c0' : Continuous (Ep (ψv v₀) (localComponentClass Sg v₀) (localComponentClass π v₀)) := mono_cont (d0.mono (WeilDeligneTheory.F.psi_good _))
    have e0 : Ep (ψv v₀) (localComponentClass Sg v₀) (localComponentClass π v₀) = fun s' =>
        K * ∏ w ∈ ov C.le v₀, ((μ.loc w (SymplecticTransfer.unif w) : ℂ) * (SymplecticTransfer.qv w : ℂ) ^ (-s')) ^ F w := by
      refine MeromorphicEq.eq_of_cont (MeromorphicEq.trans (MeromorphicEq.of_eq fun s' => ?_) γ0) c0' (continuous_const.mul
        (continuous_finsetProd _ fun w _ => ?_))
      · rw [d0.gam (WeilDeligneTheory.F.psi_good _)]
        show _ = _ * evq v₀ _ s' / evq v₀ _ (1 - s')
        rw [L0, Ld0]; simp
      · have hq : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
        refine (continuous_const.mul (continuous_neg.const_cpow (Or.inl hq))).zpow₀ _ fun s' => Or.inl ?_
        exact mul_ne_zero (Units.ne_zero _) (by simp [hq])
    have key := functionalEquation_on_strip C.le _ v₀ hS E Ed a b (fun s' => ∏ w, archimedeanGammaGL2 L Z w (l w) (r w) s')
      (fun v => Ep (ψv v) (localComponentClass Sg v) (localComponentClass π v)) εD (fun v => c v ^ 2) dE.continuous dEd.continuous hGam.2.1 hGam.2.2.2.1
      (fun v => pow_ne_zero _ (c0 v)) (by rw [csp v₀ hv₀, one_pow])
      (insert v₀ (B.toFinset.image (und C.le) ∪ B'.toFinset)) (Finset.mem_insert_self _ _)
      (fun v hv => by
        have : c v = 1 := by
          by_contra h; exact hv (Finset.mem_insert_of_mem (Finset.mem_union_right _ (B'.mem_toFinset.2 h)))
        simp [this])
      (fun w hw => by
        by_contra h
        exact hw (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (B.mem_toFinset.2 h)))))
      (fun w => by
        simp only [hεD]; split_ifs with hw
        · exact continuous_const
        · exact cont_eps fun a ha => gammaData_of_localFactors φ μ hLE hw ha)
      c0' (hQ k 2 2 Sg π a b E Ed two_pos two_pos hGam dE dEd hprod).2
      (fun v hv s' => by
        have hn : ∀ w ∈ ov C.le v, w ∉ ({w₀, w₀'} : Finset (AutomorphicTensorProduct.Pl k')) := fun w hw h =>
          hv ((BaseChangeAndInduction.mem_placesOver₆.1 hw).symm.trans ((hS w).1 h))
        rw [← eps_place (fun w hw a ha => gammaData_of_localFactors φ μ hLE (hn w hw) ha) (gS v).1 (gπ v).1 (gS v).2 (gπ v).2 _
          (loc v).1 (loc v).2.1 (loc v).2.2 s']
        exact Finset.prod_congr rfl fun w hw => by simp only [hεD, if_neg (hn w hw)])
      {s' | α < s'.re ∧ s'.re < 1 - α}
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const))
      (continuousOn_finsetProd _ fun w _ => continuousOn_archimedeanGammaGL2 hUp.2.2.2.1 w (l w) (r w))
      (fun s' hs' => by rw [hA s' hs'.1 hs'.2, finprod_pow B']) s' ⟨h1, h2⟩
    rw [key, e0, hov, finprod_congr (g := fun w : {w // w ∉ ({w₀, w₀'} : Finset (AutomorphicTensorProduct.Pl k'))} =>
      ((φ.D w).map fun a => ε w a s').prod) fun w => by simp only [hεD, if_neg w.2]]
    simp only [Finset.prod_const_one]; ring
end GT.H
