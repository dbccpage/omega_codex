import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.JacobiFormula
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.QuotientStokes
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

section gen
variable {E V W F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem wedge_zero_left (B : V →L[ℝ] W →L[ℝ] F) {p r : ℕ} (c : E [⋀^Fin r]→L[ℝ] W) (w : Fin (p + r) → E) :
    ArtinGalois.StokesWedgeAlexanderWhitney.gw B (0 : E [⋀^Fin p]→L[ℝ] V) c w = 0 := by
  simp [ArtinGalois.StokesWedgeAlexanderWhitney.gw]

theorem wedge_zero_right₂ (B : V →L[ℝ] W →L[ℝ] F) {p r : ℕ} (a : E [⋀^Fin p]→L[ℝ] V) (w : Fin (p + r) → E) :
    ArtinGalois.StokesWedgeAlexanderWhitney.gw B a (0 : E [⋀^Fin r]→L[ℝ] W) w = 0 := by
  simp [ArtinGalois.StokesWedgeAlexanderWhitney.gw]

theorem gw_comp_invariant (B : V →L[ℝ] W →L[ℝ] F) {p r : ℕ} (a a' : E [⋀^Fin p]→L[ℝ] V) (c c' : E [⋀^Fin r]→L[ℝ] W)
    (T : E → E) (ha : ∀ u, a' (fun i => T (u i)) = a u) (hc : ∀ u, c' (fun i => T (u i)) = c u)
    (w : Fin (p + r) → E) : ArtinGalois.StokesWedgeAlexanderWhitney.gw B a' c' (fun i => T (w i)) = ArtinGalois.StokesWedgeAlexanderWhitney.gw B a c w := by
  simp only [ArtinGalois.StokesWedgeAlexanderWhitney.gw, ha, hc]

end gen

def ComplexMulPairing : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

theorem Bm_apply_eq_mul (u v : ℂ) : ComplexMulPairing u v = u * v := rfl

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem adet_quotient_out (a : FiniteAdelicGeneralLinear₂ K N) : Setup.adet (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out = Setup.adet a := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U a
  rw [hu, adelicDet_mul₃, adet_eq_one_of_isCompact X.cptU u.2, mul_one]

theorem m_act (g : GL (Fin N) K) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) :
    X.detProduct₂ (X.act g x) * Setup.adet (iK K N g * a) = X.detProduct₂ x * Setup.adet a := by
  have h := det_modulus_invariant K N X g (x, (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) hx
  have e : iK K N g • (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = ((iK K N g * a : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := rfl
  simp only [Setup.m, e, adet_quotient_out] at h
  exact h

theorem weightedDlogForm_mul_level (ρ : ℝ → ℝ) (a : FiniteAdelicGeneralLinear₂ K N) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) : om1 X ρ (a * u) = om1 X ρ a := by
  unfold om1 DlogDetPrimitive
  rw [adelicDet_mul₃, adet_eq_one_of_isCompact X.cptU hu, mul_one]

theorem weightedDlogForm_invariant {ρ : ℝ → ℝ} (hρ : Continuous ρ) (g : GL (Fin N) K) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N)
    (u : Fin 1 → X.H) : om1 X ρ (iK K N g * a) (X.act g x) (fun i => X.act g (u i)) = om1 X ρ a x u := by
  rw [weightedDlogForm_apply X hρ _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hx), weightedDlogForm_apply X hρ _ hx, m_act X g hx, dlog_act]

theorem weightedDlogForm_eq_zero {ρ : ℝ → ℝ} (hρ : Continuous ρ) (a : FiniteAdelicGeneralLinear₂ K N) {y : X.H} (hy : y ∈ X.cone)
    (h0 : ρ (Real.log (X.detProduct₂ y * Setup.adet a)) = 0) : om1 X ρ a y = 0 := by
  ext v
  rw [weightedDlogForm_apply X hρ a hy, h0]
  simp

theorem L_cont (c0 : ℝ) (hc0 : 0 < c0) : ContinuousOn (fun y => Real.log (X.detProduct₂ y * c0)) X.cone := by
  intro y hy
  have hc : Continuous (fun y => X.detProduct₂ y * c0) := (contDiff_coneDet X).continuous.mul continuous_const
  exact (ContinuousAt.comp (f := fun y => X.detProduct₂ y * c0) (Real.continuousAt_log (mul_pos (dete_pos_of_mem_cone X hy) hc0).ne')
    hc.continuousAt).continuousWithinAt

theorem growth {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (f : X.H → E') (c0 M : ℝ) (hc0 : 0 < c0)
    (hs : ContDiffOn ℝ ∞ f X.cone) (hz : ∀ y ∈ X.cone, M < |Real.log (X.detProduct₂ y * c0)| → f y = 0) (n : ℕ)
    (C : Set X.H) (hC : C ⊆ X.cone) (hCc : IsCompact C) :
    ∃ c : ℝ, ∀ x ∈ C, ∀ r : ℝ, 0 < r → ‖f (r • x)‖ * r ^ n ≤ c * min r r⁻¹ ∧
      ‖fderiv ℝ f (r • x)‖ * r ^ (n + 1) ≤ c * min r r⁻¹ := by
  set L : X.H → ℝ := fun y => Real.log (X.detProduct₂ y * c0) with hLdef
  have hLc : ContinuousOn L X.cone := L_cont X c0 hc0
  obtain ⟨M0, hM0⟩ := hCc.exists_bound_of_continuousOn (hLc.mono hC)
  have hk : (1 : ℝ) ≤ ((N * Fintype.card X.Φ : ℕ) : ℝ) := by exact_mod_cast card_pos X
  have hL : ∀ x ∈ X.cone, ∀ r : ℝ, 0 < r → L (r • x) = ((N * Fintype.card X.Φ : ℕ) : ℝ) * Real.log r + L x := by
    intro x hx r hr
    simp only [hLdef, coneDet_smul]
    rw [mul_assoc, Real.log_mul (pow_pos hr _).ne' (mul_pos (dete_pos_of_mem_cone X hx) hc0).ne', Real.log_pow]
  set B : ℝ := |M| + |M0| + 1 with hB
  set T : ℝ := Real.exp B with hT
  have hT1 : 1 ≤ T := Real.one_le_exp (by positivity)
  have hT0 : 0 < T := Real.exp_pos B
  have hout : ∀ x ∈ C, ∀ r : ℝ, 0 < r → B < |Real.log r| → f (r • x) = 0 ∧ fderiv ℝ f (r • x) = 0 := by
    intro x hx r hr hlr
    have hrx : r • x ∈ X.cone := cone_smul X hr (hC hx)
    have norms_le_uniformBound : M < |L (r • x)| := by
      rw [hL x (hC hx) r hr]
      have h1 : ‖L x‖ ≤ M0 := hM0 x hx
      rw [Real.norm_eq_abs] at h1
      have h2 : |Real.log r| ≤ ((N * Fintype.card X.Φ : ℕ) : ℝ) * |Real.log r| :=
        le_mul_of_one_le_left (abs_nonneg _) hk
      have h3 : ((N * Fintype.card X.Φ : ℕ) : ℝ) * |Real.log r| ≤
          |((N * Fintype.card X.Φ : ℕ) : ℝ) * Real.log r + L x| + |L x| := by
        have hkpos : (0 : ℝ) < ((N * Fintype.card X.Φ : ℕ) : ℝ) := by linarith
        have := abs_add_le (((N * Fintype.card X.Φ : ℕ) : ℝ) * Real.log r + L x) (-(L x))
        rwa [abs_neg, ← sub_eq_add_neg, add_sub_cancel_right, abs_mul, abs_of_pos hkpos] at this
      have h4 := le_abs_self M
      linarith [abs_nonneg M0, le_abs_self M0]
    have hO : IsOpen (X.cone ∩ L ⁻¹' {s | M < |s|}) :=
      hLc.isOpen_inter_preimage (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (isOpen_lt continuous_const continuous_abs)
    have hev : f =ᶠ[nhds (r • x)] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hO.mem_nhds ⟨hrx, norms_le_uniformBound⟩) fun y hy => hz y hy.1 hy.2
    refine ⟨hz _ hrx norms_le_uniformBound, ?_⟩
    rw [hev.fderiv_eq]
    simp
  set Kc : Set X.H := (fun p : ℝ × X.H => p.1 • p.2) '' (Set.Icc T⁻¹ T ×ˢ C) with hKc
  have hKcc : IsCompact Kc := (isCompact_Icc.prod hCc).image (continuous_fst.smul continuous_snd)
  have hKs : Kc ⊆ X.cone := by
    rintro _ ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
    exact cone_smul X (lt_of_lt_of_le (inv_pos.2 hT0) hr.1) (hC hx)
  obtain ⟨B1, hB1⟩ := hKcc.exists_bound_of_continuousOn (hs.continuousOn.mono hKs)
  obtain ⟨B2, hB2⟩ := hKcc.exists_bound_of_continuousOn
    ((hs.continuousOn_fderiv_of_isOpen (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (by simp)).mono hKs)
  refine ⟨(|B1| + |B2|) * T ^ (n + 2), fun x hx r hr => ?_⟩
  have hc0' : 0 ≤ (|B1| + |B2|) * T ^ (n + 2) := by positivity
  have hmin : 0 < min r r⁻¹ := lt_min hr (inv_pos.2 hr)
  by_cases hlr : B < |Real.log r|
  · obtain ⟨h1, h2⟩ := hout x hx r hr hlr
    simp only [h1, h2, norm_zero, zero_mul]
    exact ⟨mul_nonneg hc0' hmin.le, mul_nonneg hc0' hmin.le⟩
  · push Not at hlr
    have hr1 : r ≤ T := by
      rw [hT, ← Real.exp_log hr]
      exact Real.exp_le_exp.2 (le_trans (le_abs_self _) hlr)
    have hr2 : T⁻¹ ≤ r := by
      rw [hT, ← Real.exp_neg, ← Real.exp_log hr]
      exact Real.exp_le_exp.2 (by linarith [neg_abs_le (Real.log r)])
    have hmem : r • x ∈ Kc := ⟨(r, x), ⟨⟨hr2, hr1⟩, hx⟩, rfl⟩
    have hminT : T⁻¹ ≤ min r r⁻¹ := le_min hr2 ((inv_le_inv₀ hT0 hr).2 hr1)
    have hkey : ∀ (b : ℝ) (m : ℕ), b ≤ |B1| + |B2| → m ≤ n + 1 → 0 ≤ b →
        b * r ^ m ≤ (|B1| + |B2|) * T ^ (n + 2) * min r r⁻¹ := by
      intro b m hb hm hb0
      have e1 : r ^ m ≤ T ^ (n + 1) :=
        le_trans (pow_le_pow_left₀ hr.le hr1 m) (pow_le_pow_right₀ hT1 hm)
      have e2 : T ^ (n + 1) = T ^ (n + 2) * T⁻¹ := by
        rw [pow_succ T (n + 1)]; field_simp
      calc b * r ^ m ≤ (|B1| + |B2|) * T ^ (n + 1) := mul_le_mul hb e1 (by positivity) (by positivity)
        _ = (|B1| + |B2|) * T ^ (n + 2) * T⁻¹ := by rw [e2]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hminT (by positivity)
    refine ⟨hkey _ n (le_trans (hB1 _ hmem) (by linarith [le_abs_self B1, abs_nonneg B2])) (by omega) (norm_nonneg _),
      hkey _ (n + 1) (le_trans (hB2 _ hmem) (by linarith [le_abs_self B2, abs_nonneg B1])) le_rfl (norm_nonneg _)⟩

theorem rho_bound {ρ : ℝ → ℝ} (hρc : HasCompactSupport ρ) : ∃ M : ℝ, ∀ s, M < |s| → ρ s = 0 := by
  obtain ⟨M, hM⟩ := hρc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨M, fun s hs => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hM h
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  linarith

theorem stokes_gen (hDiv : ArtinGalois.QuotientStokesForms.QuotientStokesVanishing) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (D : Set X.Z) (hD : X.IsStrictFundamentalDomain D) {k : ℕ} (o : Fin (1 + k + 1) ≃ X.ι) (Ω : X.H → FiniteAdelicGeneralLinear₂ K N → X.H [⋀^Fin k]→L[ℝ] ℂ)
    (hs : ∀ a, ContDiffOn ℝ ∞ (Ω · a) X.cone)
    (hg : ∀ g, ∀ x ∈ X.cone, ∀ a v, Ω (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = Ω x a v)
    (hu : ∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, Ω x (a * u) = Ω x a)
    (hc : ∃ (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N)), IsCompact C ∧ C ⊆ X.cone ∧ ∀ x ∈ X.cone, ∀ a, Ω x a ≠ 0 →
      ∃ g, ∃ r : ℝ, 0 < r ∧ ∃ x₀ ∈ C, ∃ a₀ ∈ A, ∃ u ∈ X.U, x = r • X.act g x₀ ∧ a = iK K N g * a₀ * u) :
    ∫ z in D, ArtinGalois.StokesWedgeAlexanderWhitney.gw ComplexMulPairing (om1 X ρ z.2.out z.1) (extDeriv (Ω · z.2.out) z.1)
      (fun i => X.e (o (Fin.cast (Nat.add_assoc 1 k 1).symm i))) ∂X.μ = 0 := by
  have ex : ∀ a : FiniteAdelicGeneralLinear₂ K N, ∃ om : X.H → X.H [⋀^Fin (1 + k)]→L[ℝ] ℂ, ContDiffOn ℝ ∞ om X.cone ∧
      (∀ x w, om x w = ArtinGalois.StokesWedgeAlexanderWhitney.gw ComplexMulPairing (om1 X ρ a x) (Ω x a) w) ∧
      ∀ x ∈ X.cone, ∀ w : Fin (1 + k + 1) → X.H, extDeriv om x w =
        ArtinGalois.StokesWedgeAlexanderWhitney.gw ComplexMulPairing (extDeriv (om1 X ρ a) x) (Ω x a) (w ∘ Fin.cast (Nat.add_right_comm 1 1 k)) +
        ((-1 : ℝ) ^ 1) • ArtinGalois.StokesWedgeAlexanderWhitney.gw ComplexMulPairing (om1 X ρ a x) (extDeriv (Ω · a) x) (w ∘ Fin.cast (Nat.add_assoc 1 k 1).symm) :=
    fun a => ArtinGalois.StokesWedgeAlexanderWhitney.wedgeLeibnizRule_holds X.H ℂ ℂ ℂ ComplexMulPairing 1 k X.cone (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (om1 X ρ a) (Ω · a)
      (weightedDlogForm_contDiffOn X hρ a) (hs a)
  choose Bt hBs hBv hBd using ex
  obtain ⟨M, hM⟩ := rho_bound hρc
  have key := hDiv K N X D (1 + k) o (fun x a => Bt a x) hD (fun a => hBs a) ?_ ?_ ?_ ?_
  · have e : ∀ z ∈ D, extDeriv (fun x => Bt z.2.out x) z.1 (fun i => X.e (o i)) =
        -ArtinGalois.StokesWedgeAlexanderWhitney.gw ComplexMulPairing (om1 X ρ z.2.out z.1) (extDeriv (Ω · z.2.out) z.1)
          (fun i => X.e (o (Fin.cast (Nat.add_assoc 1 k 1).symm i))) := by
      intro z hz
      have hz1 : z.1 ∈ X.cone := hD.2.1 z hz
      rw [hBd _ _ hz1, weightedDlogForm_closed X hρ _ hz1, wedge_zero_left]
      simp
      rfl
    have h2 := key.2
    rw [setIntegral_congr_fun hD.1 e, integral_neg, neg_eq_zero] at h2
    exact h2
  · intro g x hx a v
    simp only [hBv]
    exact gw_comp_invariant ComplexMulPairing _ _ _ _ (X.act g) (fun u => weightedDlogForm_invariant X hρ.continuous g hx a u) (fun u => hg g x hx a u) v
  · intro u hu' x hx a
    ext w
    simp only [hBv, hu u hu' x hx a, weightedDlogForm_mul_level X ρ a hu']
  · obtain ⟨C, A, h1, h2, h3⟩ := hc
    refine ⟨C, A, h1, h2, fun x hx a hne => h3 x hx a fun h0 => hne ?_⟩
    ext w
    simp only [hBv, h0, wedge_zero_right₂]
    rfl
  · intro C hC hCc a
    refine growth X (Bt a) (Setup.adet a) M (adelicDet_pos₂ a) (hBs a) ?_ (1 + k) C hC hCc
    intro y hy hlt
    ext w
    rw [hBv, weightedDlogForm_eq_zero X hρ.continuous a hy (hM _ hlt), wedge_zero_left]
    rfl

end
end ArtinGaloisProofs.SlabStokes
