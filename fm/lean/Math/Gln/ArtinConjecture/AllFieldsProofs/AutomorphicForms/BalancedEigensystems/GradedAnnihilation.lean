import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.AnnihilationStatements
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsStarShapedChart Disc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.GradedAnnihilationEigenclass
open AutomorphicCohomology AutomorphicCohomology.PrimitiveOfKilling AutomorphicCohomology.DiscreteLatticeParabolic ArtinAllFieldsProofs.P3_11
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

theorem exists_exactInDegree_parabolic (hFl : Flat) (hC : Calc) (hD : DeRhamIsomorphism) (hG : HasCompactOpenSubgroupBasis Gf) (hS : IsStarShapedChart S) (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf)
    {Kf : Subgroup Gf} {m : ℕ} {C : Cusps S (latticeImage g) Kf m} (F : Flags C) {T : Type} [CommRing T] [Algebra ℂ T]
    (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (k : ℕ) (hO : OpenLev L) (hK : IsCompact (L.K : Set Gf))
    (hDies : ∀ σ : Finset (Fin m), σ.Nonempty → σ.card ≤ k + 1 →
      ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology w (parabolicRationalPoints (latticeImage g) (F.par σ)) a (k + 1 - σ.card))) :
    ∃ t, θ t ≠ 0 ∧ ∀ σ : Finset (Fin m), σ.Nonempty → σ.card ≤ k + 1 →
      MakesClosedFormsExactInDegree w (parabolicRationalPoints (latticeImage g) (F.par σ)) L (k + 1 - σ.card) (a.op t) := by
  have h' : ∀ σ : Finset (Fin m), ∃ t, θ t ≠ 0 ∧ (σ.Nonempty → σ.card ≤ k + 1 →
      ∀ x : latticeCoefficientCohomology w (parabolicRationalPoints (latticeImage g) (F.par σ)) a (k + 1 - σ.card), t • x = 0) := by
    intro σ
    by_cases e : σ.Nonempty ∧ σ.card ≤ k + 1
    · obtain ⟨t, ht, hk⟩ := hDies σ e.1 e.2
      exact ⟨t, fun z => ht (RingHom.mem_ker.2 z), fun _ _ => hk⟩
    · exact ⟨1, by simp, fun z z' => absurd ⟨z, z'⟩ e⟩
  choose tt h1 h2 using h'
  refine ⟨∏ σ, tt σ, ?_, fun σ hσ hc c hf hd h0 => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun σ _ => h1 σ
  · obtain ⟨cl, hcl⟩ := hD hFl hC G A ι κ Gf δ S w hG hS (parabolicRationalPoints (latticeImage g) (F.par σ)) T L a (par_disc g _) hO hK
      (k + 1 - σ.card)
    have f := form_heck_and_dExt_comm_and_cptS w hC hG (a.mem (∏ σ, tt σ)) hf
    refine (hcl.ker _ f.1 (heck_phiModuleDegree _ hd) (by rw [f.2.1, h0, heckeActionForm_zero₂])).1 ?_
    obtain ⟨r, e⟩ := Finset.dvd_prod_of_mem tt (Finset.mem_univ σ)
    rw [hcl.hk c _ hf hd h0, e, mul_comm, mul_smul, h2 σ hσ hc, smul_zero]

theorem core (hI : DeRhamInputs) (hD : DeRhamIsomorphism) (hMV : GradedMayerVietorisAnnihilation) (hP : GradedCuspRegionAnnihilation) (hF : InteriorCohomologyFinite) (hG : HasCompactOpenSubgroupBasis Gf) (hS : IsStarShapedChart S)
    (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) (Kf : Subgroup Gf) (m : ℕ) (C : Cusps S (latticeImage g) Kf m) (F : Flags C) (T : Type)
    [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (k : ℕ) (hK : L.K ≤ Kf) (hO : OpenLev L)
    (hCpt : IsCompact (L.K : Set Gf))
    (hDies : ∀ σ : Finset (Fin m), σ.Nonempty → σ.card ≤ k + 1 →
      ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology w (parabolicRationalPoints (latticeImage g) (F.par σ)) a (k + 1 - σ.card)))
    (hND : ¬ ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology w (latticeImage g) a k)) :
    ∃ c, Form w (latticeImage g) L c ∧ HasFormDegree k c ∧ dExt w c = 0 ∧ HasCompactSupportModLattice (latticeImage g) c ∧ ¬ IsExactForm w (latticeImage g) L c ∧
      ∀ t, ∃ b, Form w (latticeImage g) L b ∧ heckeActionForm (a.op t) c - θ t • c = dExt w b := by
  obtain ⟨hEP, hFl, hC, hFw, hSm, hCut, hDec, hDu, hHR, hHo⟩ := hI
  obtain ⟨t₀, ht₀, hkA⟩ := exists_exactInDegree_parabolic w hFl hC hD hG hS g L F a θ k hO hCpt hDies
  obtain ⟨N, hN⟩ := hMV hC hCut G A ι κ Gf δ S w hG (latticeImage g) L Kf m C T a t₀ k hK hO fun σ hσ hc =>
    hP hC hFw hCut G A ι κ Gf δ S w hG (latticeImage g) L Kf m C F σ (a.op t₀) (a.mem t₀) (k + 1 - σ.card) hK hO hσ
      (hkA σ hσ hc)
  have hτ : θ (t₀ ^ N) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ht₀
  generalize t₀ ^ N = τ at hN hτ
  have hop := a.mem τ
  have red : ∀ c, Form w (latticeImage g) L c → HasFormDegree k c → dExt w c = 0 → ∃ β, Form w (latticeImage g) L β ∧ HasFormDegree k β ∧
      dExt w β = 0 ∧ HasCompactSupportModLattice (latticeImage g) β ∧ IsExactForm w (latticeImage g) L (heckeActionForm (a.op τ) c - β) := by
    intro c hc hd h0
    obtain ⟨η, hη, hdη, hk0, hcp⟩ := hN c hc hd (by rw [h0]; exact cpt_zero)
    have f := form_heck_and_dExt_comm_and_cptS w hC hG hop hc
    have e := f_d w hC hG hη
    have s := f_sub w hC hG f.1 e.1
    have hdd : HasFormDegree k (dExt w η) := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · rw [hk0 rfl, (f_zero w hC hG hc).2]
        exact fun x p _ => rfl
      · have := degr_succ_dExt w hC hG hη hdη
        rwa [Nat.sub_add_cancel hp] at this
    refine ⟨_, s.1, fun x p hp => ?_, ?_, hcp, η, hη, ?_⟩
    · simp [heck_phiModuleDegree (a.op τ) hd x p hp, hdd x p hp]
    · rw [s.2, f.2.1, h0, heckeActionForm_zero₂, e.2, sub_zero]
    · simp
  obtain ⟨cl, hcl⟩ := hD hFl hC G A ι κ Gf δ S w hG hS (latticeImage g) T L a (lattice_discrete₂ g) hO hCpt k
  obtain ⟨n, cc, hcc, hspan⟩ := hF hEP hC hSm hCut hDec hFw hDu hFl G A ι κ Gf δ S w hG hS g L Kf m C hK hO hCpt k
  have hv : ∀ x : latticeCoefficientCohomology w (latticeImage g) a k, ∃ z : Fin n → ℂ, τ • x = ∑ j, algebraMap ℂ T (z j) • cl (cc j) := by
    intro x
    obtain ⟨c, hc, hd, h0, rfl⟩ := hcl.surj x
    obtain ⟨β, b1, b2, b3, b4, b5⟩ := red c hc hd h0
    obtain ⟨z, hz⟩ := hspan β b1 b2 b3 b4
    refine ⟨z, ?_⟩
    have f := form_heck_and_dExt_comm_and_cptS w hC hG hop hc
    have zf := (f_zero w hC hG hc).1
    obtain ⟨s1, s2, s3, s4⟩ :=
      cl_sum w hC hG hcl zf cc z (fun j => ⟨(hcc j).1, (hcc j).2.1, (hcc j).2.2.1⟩) Finset.univ
    rw [← s4, ← cl_eq w hC hG hcl b1 b2 b3 s1 s2 s3 hz, ← hcl.hk c τ hc hd h0]
    exact cl_eq w hC hG hcl f.1 (heck_phiModuleDegree _ hd) (by rw [f.2.1, h0, heckeActionForm_zero₂]) b1 b2 b3 b5
  obtain ⟨y, hy0, hy⟩ := AutomorphicCohomology.FiniteModuleEigenvector.finEig θ τ hτ hND (fun j => cl (cc j)) hv
  obtain ⟨c₀, hc₀, hd₀, h0₀, rfl⟩ := hcl.surj y
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := red c₀ hc₀ hd₀ h0₀
  have f₀ := form_heck_and_dExt_comm_and_cptS w hC hG hop hc₀
  have ex : τ • cl c₀ = cl β := by
    rw [← hcl.hk c₀ τ hc₀ hd₀ h0₀]
    exact cl_eq w hC hG hcl f₀.1 (heck_phiModuleDegree _ hd₀) (by rw [f₀.2.1, h0₀, heckeActionForm_zero₂]) b1 b2 b3 b5
  rw [ex] at hy0 hy
  refine ⟨β, b1, b2, b3, b4, fun hex => hy0 ((hcl.ker _ b1 b2 b3).2 hex), fun t => ?_⟩
  have ft := form_heck_and_dExt_comm_and_cptS w hC hG (a.mem t) b1
  have l := (hC G A ι κ Gf δ S w hG (latticeImage g) L).1 β _ (-(θ t)) b1 ft.1
  have dl : dExt w ((-(θ t)) • β + heckeActionForm (a.op t) β) = 0 := by rw [l.2.1, ft.2.1, b3, heckeActionForm_zero₂]; simp
  have dg : HasFormDegree k ((-(θ t)) • β + heckeActionForm (a.op t) β) := fun x p hp => by
    simp [heck_phiModuleDegree (a.op t) b2 x p hp, b2 x p hp]
  have e0 : cl ((-(θ t)) • β + heckeActionForm (a.op t) β) = 0 := by
    rw [hcl.lin β _ (-(θ t)) b1 b2 b3 ft.1 (heck_phiModuleDegree _ b2) (by rw [ft.2.1, b3, heckeActionForm_zero₂]),
      hcl.hk β t b1 b2 b3, hy t, map_neg, neg_smul]
    simp
  obtain ⟨b, hb, e⟩ := (hcl.ker _ l.1 dg dl).1 e0
  refine ⟨b, hb, ?_⟩
  rw [e, neg_smul]
  abel

end ArtinAllFieldsLemmas.GradedAnnihilationEigenclass

open AutomorphicCohomology in
theorem ArtinAllFieldsProofs.P3_11.gradedCoreEigensystem_holds : ArtinAllFieldsProofs.P3_11.GradedCoreEigensystem := by
  intro hI hD hMV hP hF G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hG hS g L Kf m C F T _ _ a θ k hK hO hC hDies hND
  exact ArtinAllFieldsLemmas.GradedAnnihilationEigenclass.core w hI hD hMV hP hF hG hS g L Kf m C F T a θ k hK hO hC hDies hND
