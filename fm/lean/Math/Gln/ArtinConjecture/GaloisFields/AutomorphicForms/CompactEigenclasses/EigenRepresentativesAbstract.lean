import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
set_option autoImplicit false
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsStarShapedChart Disc)
open AutomorphicCohomology
open AutomorphicCohomology.PrimitiveOfKilling AutomorphicCohomology.DiscreteLatticeParabolic
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.CompactEigenRepresentative
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

theorem eig_smul {T H : Type} [CommRing T] [Algebra ℂ T] [AddCommGroup H] [Module T H] (θ : T →ₐ[ℂ] ℂ) {x : H}
    (hx : ∀ t : T, t • x = algebraMap ℂ T (θ t) • x) (z : ℂ) (t : T) :
    t • (algebraMap ℂ T z • x) = algebraMap ℂ T (θ t) • (algebraMap ℂ T z • x) := by
  rw [smul_smul, mul_comm, ← smul_smul, hx t, smul_smul, smul_smul, mul_comm]

set_option maxHeartbeats 800000 in
theorem core_eig (hI : DeRhamInputs) (hD : DeRhamIsomorphism) (hMV : MayerVietorisGermVanishing) (hP : FlowHomotopyLimit) (hG : HasCompactOpenSubgroupBasis Gf) (hS : IsStarShapedChart S) (g : Glob G Gf)
    (L : ArithmeticGroupCohomology.Level ℂ Gf) (Kf : Subgroup Gf) (m : ℕ) (C : Cusps S (latticeImage g) Kf m) (F : Flags C) (T : Type) [CommRing T] [Algebra ℂ T]
    (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (k : ℕ) (hK : L.K ≤ Kf) (hO : OpenLev L) (hCpt : IsCompact (L.K : Set Gf))
    (hDies : ∀ σ : Finset (Fin m), σ.Nonempty → ∀ j, ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology w (parabolicRationalPoints (latticeImage g) (F.par σ)) a j))
    (cl : Frm G Gf ι δ → latticeCoefficientCohomology w (latticeImage g) a k) (hcl : ClMap w (latticeImage g) a k cl) (x : latticeCoefficientCohomology w (latticeImage g) a k)
    (hx : ∀ t : T, t • x = algebraMap ℂ T (θ t) • x) :
    ∃ c, Form w (latticeImage g) L c ∧ HasFormDegree k c ∧ dExt w c = 0 ∧ HasCompactSupportModLattice (latticeImage g) c ∧ cl c = x ∧
      ∀ t, ∃ b, Form w (latticeImage g) L b ∧ HasCompactSupportModLattice (latticeImage g) b ∧ heckeActionForm (a.op t) c - θ t • c = dExt w b := by
  obtain ⟨hEP, hFl, hC, hFw, hSm, hCut, hDec, hDu, hHR, hHo⟩ := hI
  obtain ⟨t₀, ht₀, hkA⟩ := AutomorphicCohomology.HeckeKillingCore.exists_hecke_annihilating_parabolics w hFl hC hD hG hS g L F a θ hO hCpt hDies
  have hKill : ∀ σ : Finset (Fin m), σ.Nonempty → Kill w (latticeImage g) L (fun T x => ∀ j ∈ σ, IsHighInCusp C j T x) (a.op t₀) := fun σ hσ =>
    hP hC hFw hCut G A ι κ Gf δ S w hG (latticeImage g) L Kf m C F σ (a.op t₀) (a.mem t₀) hK hO hσ (hkA σ hσ)
  obtain ⟨N, hN⟩ := hMV hC hCut G A ι κ Gf δ S w hG (latticeImage g) L Kf m C T a t₀ hK hO hKill
  have hτ : θ (t₀ ^ N) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ht₀
  generalize t₀ ^ N = τ at hN hτ
  have hop := a.mem τ
  have red : ∀ c, Form w (latticeImage g) L c → HasFormDegree k c → dExt w c = 0 → ∃ β, Form w (latticeImage g) L β ∧ HasFormDegree k β ∧ dExt w β = 0 ∧
      HasCompactSupportModLattice (latticeImage g) β ∧ IsExactForm w (latticeImage g) L (heckeActionForm (a.op τ) c - β) := by
    intro c hc hd h0
    obtain ⟨η, hη, hdη, hk0, hcp⟩ := hN c k hc hd (by rw [h0]; exact cpt_zero)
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
    · have h1 := heck_phiModuleDegree (a.op τ) hd x p hp
      have h2 := hdd x p hp
      simp [h1, h2]
    · rw [s.2, f.2.1, h0, heckeActionForm_zero₂, e.2, sub_zero]
    · simp
  obtain ⟨c₀, hc₀, hd₀, h0₀, rfl⟩ := hcl.surj x
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := red c₀ hc₀ hd₀ h0₀
  have f₀ := form_heck_and_dExt_comm_and_cptS w hC hG hop hc₀
  have ex : τ • cl c₀ = cl β := by
    rw [← hcl.hk c₀ τ hc₀ hd₀ h0₀]
    exact cl_eq w hC hG hcl f₀.1 (heck_phiModuleDegree _ hd₀) (by rw [f₀.2.1, h0₀, heckeActionForm_zero₂]) b1 b2 b3 b5
  obtain ⟨s, hs⟩ : ∃ s : ℂ, θ τ * s = 1 := ⟨(θ τ)⁻¹, mul_inv_cancel₀ hτ⟩
  have hss : s * s * θ τ = s := by rw [mul_assoc, mul_comm s (θ τ), hs, mul_one]
  have z := f_zero w hC hG b1
  have p1 := f_smul w hC hG (s * s) b1
  have d1 : dExt w ((s * s) • β) = 0 := by rw [p1.2, b3, smul_zero]
  have g1 : HasFormDegree k ((s * s) • β) := fun x p hp => by simp [b2 x p hp]
  have k1 : HasCompactSupportModLattice (latticeImage g) ((s * s) • β) := cpt_smul _ b4
  have cl1 : cl ((s * s) • β) = algebraMap ℂ T s • cl c₀ := by
    have e := hcl.lin β 0 (s * s) b1 b2 b3 z.1 (fun x p _ => rfl) z.2
    rw [add_zero, cl_zero w hC hG hcl z.1, add_zero] at e
    rw [e, ← ex, hx τ, smul_smul, ← map_mul, hss]
  have hy : ∀ t, t • cl ((s * s) • β) = algebraMap ℂ T (θ t) • cl ((s * s) • β) := by
    rw [cl1]; exact eig_smul θ hx s
  have fb := form_heck_and_dExt_comm_and_cptS w hC hG hop p1.1
  refine ⟨heckeActionForm (a.op τ) ((s * s) • β), fb.1, heck_phiModuleDegree _ g1, by rw [fb.2.1, d1, heckeActionForm_zero₂], fb.2.2 k1, ?_, fun t => ?_⟩
  · rw [hcl.hk _ τ p1.1 g1 d1, cl1, eig_smul θ hx s τ, smul_smul, ← map_mul, hs, map_one, one_smul]
  · have ft := form_heck_and_dExt_comm_and_cptS w hC hG (a.mem t) p1.1
    have l := (hC G A ι κ Gf δ S w hG (latticeImage g) L).1 _ _ (-(θ t)) p1.1 ft.1
    have dl : dExt w ((-(θ t)) • ((s * s) • β) + heckeActionForm (a.op t) ((s * s) • β)) = 0 := by
      rw [l.2.1, ft.2.1, d1, heckeActionForm_zero₂]; simp
    have dg : HasFormDegree k ((-(θ t)) • ((s * s) • β) + heckeActionForm (a.op t) ((s * s) • β)) := fun x p hp => by
      have h1 := heck_phiModuleDegree (a.op t) g1 x p hp
      simp [h1, b2 x p hp]
    have e0 : cl ((-(θ t)) • ((s * s) • β) + heckeActionForm (a.op t) ((s * s) • β)) = 0 := by
      rw [hcl.lin _ _ (-(θ t)) p1.1 g1 d1 ft.1 (heck_phiModuleDegree _ g1) (by rw [ft.2.1, d1, heckeActionForm_zero₂]), hcl.hk _ t p1.1 g1 d1, hy t,
        map_neg, neg_smul]
      simp
    obtain ⟨βt, hβ, e⟩ := (hcl.ker _ l.1 dg dl).1 e0
    have cp : HasCompactSupportModLattice (latticeImage g) (dExt w βt) := by
      rw [e]; exact cpt_add (cpt_smul _ k1) (ft.2.2 k1)
    obtain ⟨b, hb, hbc, hbd⟩ := prim_of w hC hG hop (fun β k h1 h2 h3 => by
      obtain ⟨η, hη, -, -, hcp⟩ := hN β k h1 h2 h3
      exact ⟨η, hη, hcp⟩) hβ cp
    refine ⟨b, hb, hbc, ?_⟩
    rw [hbd, e, heckeActionForm_add, heckeActionForm_smul (a.op τ) (-(θ t)) ((s * s) • β), heckeActionForm_op_comm₂ w hC hG a τ t p1.1, neg_smul]
    abel
end ArtinGaloisProofs.CompactEigenRepresentative
