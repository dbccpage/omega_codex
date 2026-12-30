import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DivergenceTheorem.EuclideanStokes
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DivergenceTheorem.PartitionOfUnity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z Filter Topology Set
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.z6div
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem ext_cont {n : ℕ} {bt : X.H → X.H [⋀^Fin n]→L[ℝ] ℂ} (h : ContDiffOn ℝ ∞ bt X.cone) (v : Fin (n + 1) → X.H) :
    ContinuousOn (fun x => extDeriv bt x v) X.cone := by
  have h1 : ContinuousOn (fderiv ℝ bt) X.cone := h.continuousOn_fderiv_of_isOpen (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (by simp)
  have h2 : ContinuousOn (fun x => extDeriv bt x) X.cone :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X.H ℂ).continuous.comp_continuousOn h1
  exact (ContinuousAlternatingMap.apply ℝ X.H ℂ v).continuous.comp_continuousOn h2

theorem extDeriv_finset_sum {n : ℕ} {ι : Type} (S : Finset ι) (bt : ι → X.H → X.H [⋀^Fin n]→L[ℝ] ℂ) {x : X.H}
    (h : ∀ i ∈ S, DifferentiableAt ℝ (bt i) x) :
    extDeriv (fun y => ∑ i ∈ S, bt i y) x = ∑ i ∈ S, extDeriv (bt i) x := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [extDeriv_fun_add (h a (Finset.mem_insert_self a S))
      (DifferentiableAt.fun_sum fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem gam_dec {n : ℕ} (p : X.H → ℝ) (hp : ContDiffOn ℝ ∞ p X.cone) {P0 : ℝ} (hP0 : ∀ x, |p x| ≤ P0)
    (hps : ∀ x ∈ X.cone, ∀ r : ℝ, 0 < r → p (r • x) = p x) (bt : X.H → X.H [⋀^Fin n]→L[ℝ] ℂ)
    (hbt : ContDiffOn ℝ ∞ bt X.cone) {L : Set X.H} (hL : IsCompact L) (hLc : L ⊆ X.cone) {c : ℝ}
    (hc : ∀ x ∈ L, ∀ r : ℝ, 0 < r → ‖bt (r • x)‖ * r ^ n ≤ c * min r r⁻¹ ∧
      ‖fderiv ℝ bt (r • x)‖ * r ^ (n + 1) ≤ c * min r r⁻¹) :
    ∃ c' : ℝ, ∀ x ∈ L, ∀ r : ℝ, 0 < r → ‖(fun y => p y • bt y) (r • x)‖ * r ^ n ≤ c' * min r r⁻¹ ∧
      ‖fderiv ℝ (fun y => p y • bt y) (r • x)‖ * r ^ (n + 1) ≤ c' * min r r⁻¹ := by
  have hcont : ContinuousOn (fderiv ℝ p) L :=
    (hp.continuousOn_fderiv_of_isOpen (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (by simp)).mono hLc
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn hcont
  have hP0' : 0 ≤ P0 := (abs_nonneg _).trans (hP0 0)
  refine ⟨(P0 + max M 0) * c, fun x hx r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hc x hx r hr
  have hrx : r • x ∈ X.cone := ArtinGaloisProofs.z6quo.smul_cone X hr (hLc hx)
  have hcm : 0 ≤ c * min r r⁻¹ := le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) h1
  have hM' : 0 ≤ max M 0 := le_max_right _ _
  constructor
  · simp only [norm_smul, Real.norm_eq_abs]
    calc |p (r • x)| * ‖bt (r • x)‖ * r ^ n ≤ P0 * (‖bt (r • x)‖ * r ^ n) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hP0 _) (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
      _ ≤ P0 * (c * min r r⁻¹) := mul_le_mul_of_nonneg_left h1 hP0'
      _ ≤ (P0 + max M 0) * c * min r r⁻¹ := by nlinarith
  · have hdp : DifferentiableAt ℝ p (r • x) :=
      (hp.contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hrx)).differentiableAt (by simp)
    have hdb : DifferentiableAt ℝ bt (r • x) :=
      (hbt.contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hrx)).differentiableAt (by simp)
    have hfd : fderiv ℝ (fun y => p y • bt y) (r • x) =
        p (r • x) • fderiv ℝ bt (r • x) + (fderiv ℝ p (r • x)).smulRight (bt (r • x)) :=
      (hdp.hasFDerivAt.smul hdb.hasFDerivAt).fderiv
    rw [hfd]
    have hsc := fderiv_scale X hp hr (fun y hy => hps y hy r hr) (hLc hx)
    have hfp : ‖fderiv ℝ p (r • x)‖ * r = ‖fderiv ℝ p x‖ := by
      rw [← hsc, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm]
    have hfp' : ‖fderiv ℝ p (r • x)‖ * r ≤ max M 0 := hfp ▸ (hM x hx).trans (le_max_left _ _)
    calc ‖p (r • x) • fderiv ℝ bt (r • x) + (fderiv ℝ p (r • x)).smulRight (bt (r • x))‖ * r ^ (n + 1)
        ≤ (|p (r • x)| * ‖fderiv ℝ bt (r • x)‖ + ‖fderiv ℝ p (r • x)‖ * ‖bt (r • x)‖) * r ^ (n + 1) := by
          refine mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_add_le _ _).trans ?_) (pow_nonneg hr.le _)
          rw [ContinuousLinearMap.norm_smulRight_apply]
          have := ContinuousLinearMap.opNorm_smul_le (p (r • x)) (fderiv ℝ bt (r • x))
          rw [Real.norm_eq_abs] at this
          linarith
      _ = |p (r • x)| * (‖fderiv ℝ bt (r • x)‖ * r ^ (n + 1)) + (‖fderiv ℝ p (r • x)‖ * r) * (‖bt (r • x)‖ * r ^ n) := by
          ring
      _ ≤ P0 * (c * min r r⁻¹) + max M 0 * (c * min r r⁻¹) := by
          gcongr
          · exact hP0 _
      _ = (P0 + max M 0) * c * min r r⁻¹ := by ring

theorem main (D : Set X.Z) {n : ℕ} (o : Fin (n + 1) ≃ X.ι) (β : X.H → FiniteAdelicGeneralLinear₂ K N → X.H [⋀^Fin n]→L[ℝ] ℂ)
    (hD : X.IsStrictFundamentalDomain D) (hsm : ∀ a, ContDiffOn ℝ ∞ (β · a) X.cone)
    (heqv : ∀ g, ∀ x ∈ X.cone, ∀ a v, β (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = β x a v)
    (hlev : ∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, β x (a * u) = β x a)
    (hsupp : ∃ (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N)), IsCompact C ∧ C ⊆ X.cone ∧ ∀ x ∈ X.cone, ∀ a, β x a ≠ 0 →
      ∃ g, ∃ r : ℝ, 0 < r ∧ ∃ x₀ ∈ C, ∃ a₀ ∈ A, ∃ u ∈ X.U, x = r • X.act g x₀ ∧ a = iK K N g * a₀ * u)
    (hdec : ∀ C ⊆ X.cone, IsCompact C → ∀ a, ∃ c : ℝ, ∀ x ∈ C, ∀ r : ℝ, 0 < r → ‖β (r • x) a‖ * r ^ n ≤ c * min r r⁻¹ ∧
      ‖fderiv ℝ (β · a) (r • x)‖ * r ^ (n + 1) ≤ c * min r r⁻¹) :
    IntegrableOn (fun z : X.Z => extDeriv (β · z.2.out) z.1 fun i => X.e (o i)) D X.μ ∧
      ∫ z in D, extDeriv (β · z.2.out) z.1 (fun i => X.e (o i)) ∂X.μ = 0 := by
  have hΦ : Nonempty X.Φ := ⟨(o 0).1⟩
  set v : Fin (n + 1) → X.H := fun i => X.e (o i) with hv
  obtain ⟨C, A, hC, hCc, hs⟩ := hsupp
  obtain ⟨b, L, hL, hLc, hbcd, hb0, hb1, hbC, hbs, hbr⟩ := bump X hC hCc hΦ
  set Aq : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := A.image (fun a : FiniteAdelicGeneralLinear₂ K N => (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) with hAq
  obtain ⟨c0, hc0, hc0C⟩ : ∃ c0 : ℝ, 0 < c0 ∧ ∀ x ∈ C, c0 ≤ b x := by
    rcases C.eq_empty_or_nonempty with h | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (h ▸ Set.notMem_empty x)⟩
    obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn hne (hbcd.continuousOn.mono hCc)
    exact ⟨b p, hbC p hp, fun x hx => hmin hx⟩
  have hPhi : ∀ x ∈ X.cone, ∀ a, β x a ≠ 0 → c0 ≤ Phi X b Aq x (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
    intro x hx a ha
    obtain ⟨g, r, hr, x₀, hx₀, a₀, ha₀, u, hu, rfl, rfl⟩ := hs x hx a ha
    have e1 : ((iK K N g * a₀ * u : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = iK K N g • (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
      rw [QuotientGroup.mk_mul_of_mem _ hu, MulAction.Quotient.smul_mk, smul_eq_mul]
    rw [e1, ← act_smul, Phi_inv, Phi_smul X hbr Aq hr (hCc hx₀)]
    have h1 := Phi_ge X hL hLc hΦ hb0 hbs Aq x₀ (hCc hx₀) (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) 1
    rw [ArtinGaloisProofs.z6quo.act_one, map_one, one_smul] at h1
    have h2 : cosetCutoff X b Aq x₀ (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = b x₀ := by
      have : (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) ∈ Aq := Finset.mem_image.2 ⟨a₀, ha₀, rfl⟩
      simp [cosetCutoff, this]
    exact (hc0C x₀ hx₀).trans (h2 ▸ h1)
  set ps : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → X.H → ℝ := fun q x => psi X b Aq c0 x q
  set γ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → X.H → X.H [⋀^Fin n]→L[ℝ] ℂ := fun q y => ps q y • β y q.out
  have hps_cd : ∀ q, ContDiffOn ℝ ∞ (ps q) X.cone := fun q => contDiffOn_psi X hL hLc hΦ hbcd hbs Aq hc0 q
  have hγ_cd : ∀ q, ContDiffOn ℝ ∞ (γ q) X.cone := fun q => (hps_cd q).smul (hsm q.out)
  set H : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → X.H → ℂ := fun q x => X.cone.indicator (fun x => extDeriv (γ q) x v) x
  have hEU : ∀ q, Integrable (H q) ∧ ∫ x, H q x = 0 := by
    intro q
    obtain ⟨c, hc⟩ := hdec L hLc hL q.out
    obtain ⟨c', hc'⟩ := gam_dec X (ps q) (hps_cd q) (P0 := 2 / c0)
      (fun x => by rw [abs_of_nonneg (psi_nonneg X hb0 Aq hc0 x q)]; exact psi_le X hb1 Aq hc0 x q)
      (fun x hx r hr => psi_smul X hbr Aq hr hx q) (β · q.out) (hsm q.out) hL hLc hc
    refine eucl X o (γ q) hL hLc (hγ_cd q) ?_ c' hc'
    intro x hx hne
    have h1 : ps q x ≠ 0 := fun h => hne (by show ps q x • _ = 0; rw [h]; ext w; simp)
    have h2 := psi_ne X Aq h1
    have h3 : b x ≠ 0 := fun h => h2 (by simp [cosetCutoff, h])
    exact hbs x hx h3

  have hH0 : ∀ q, q ∉ Aq → ∀ x, H q x = 0 := by
    intro q hq x
    have hγ0 : γ q = fun _ => 0 := by
      funext y
      have : ps q y = 0 := by simp [ps, psi, cosetCutoff, hq]
      show ps q y • _ = 0
      rw [this]; ext w; simp
    simp only [H, hγ0]
    by_cases hx : x ∈ X.cone
    · rw [Set.indicator_of_mem hx]
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    · rw [Set.indicator_of_notMem hx]
  set hfun : X.Z → ℂ := fun z => H z.2 z.1
  set gq : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℂ := fun q'' => Set.indicator {q''} fun _ => (1 : ℂ)
  have hsplit : hfun = fun z => ∑ q'' ∈ Aq, H q'' z.1 * gq q'' z.2 := by
    funext z
    by_cases hz : z.2 ∈ Aq
    · rw [Finset.sum_eq_single_of_mem z.2 hz]
      · show H z.2 z.1 = H z.2 z.1 * gq z.2 z.2
        rw [show gq z.2 z.2 = 1 from Set.indicator_of_mem (Set.mem_singleton _) _, mul_one]
      · intro q'' _ hne
        show H q'' z.1 * gq q'' z.2 = 0
        rw [show gq q'' z.2 = 0 from Set.indicator_of_notMem (show z.2 ∉ ({q''} : Set _) from hne.symm) _, mul_zero]
    · rw [Finset.sum_eq_zero]
      · exact hH0 z.2 hz z.1
      · intro q'' hq''
        have hne : z.2 ≠ q'' := fun h => hz (h ▸ hq'')
        show H q'' z.1 * gq q'' z.2 = 0
        rw [show gq q'' z.2 = 0 from Set.indicator_of_notMem (show z.2 ∉ ({q''} : Set _) from hne) _, mul_zero]
  have hgq : ∀ q'', Integrable (gq q'') (Measure.count : Measure (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) := by
    intro q''
    rw [integrable_indicator_iff (measurableSet_singleton _)]
    exact integrableOn_const (by simp)
  have hfun_int : Integrable hfun X.μ := by
    rw [hsplit]
    exact integrable_finsetSum _ fun q'' _ => (hEU q'').1.mul_prod (hgq q'')
  have hfun_zero : ∫ z, hfun z ∂X.μ = 0 := by
    rw [hsplit, integral_finsetSum (μ := X.μ) _ fun q'' _ => (hEU q'').1.mul_prod (hgq q'')]
    refine Finset.sum_eq_zero fun q'' _ => ?_
    show ∫ z, H q'' z.1 * gq q'' z.2 ∂((volume : Measure X.H).prod Measure.count) = 0
    rw [integral_prod_mul, (hEU q'').2, zero_mul]

  have hfold : ∀ z : X.Z, z.1 ∈ X.cone → ∃ S : Finset (GL (Fin N) K),
      (∀ g ∉ S, (ArtinGaloisProofs.z6quo.cc g : ℂ) * hfun (ArtinGaloisProofs.z6quo.T X g z) = 0) ∧
      extDeriv (β · z.2.out) z.1 v = ∑ g ∈ S, (ArtinGaloisProofs.z6quo.cc g : ℂ) * hfun (ArtinGaloisProofs.z6quo.T X g z) := by
    rintro ⟨x, q⟩ hx
    simp only at hx ⊢
    set a := q.out
    obtain ⟨V, hV, hxV, hVc, S, hS0, -⟩ := Phi_loc X hL hLc hΦ hbs Aq hx q
    set ω' : GL (Fin N) K → X.H → X.H [⋀^Fin n]→L[ℝ] ℂ := fun g y => ps (iK K N g • q) (X.act g y) • β y a
    have hdω : ∀ g, DifferentiableAt ℝ (ω' g) x := by
      intro g
      have h1 : ContDiffAt ℝ ∞ (ps (iK K N g • q)) (X.act g x) :=
        (hps_cd _).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds (ArtinGaloisProofs.z6quo.act_cone X g hx))
      have h2 := h1.comp x (LinearMap.toContinuousLinearMap (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g)).contDiff.contDiffAt
      have h3 : ContDiffAt ℝ ∞ (β · a) x := (hsm a).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)
      exact (h2.differentiableAt (by simp)).smul (h3.differentiableAt (by simp))
    have hnat : ∀ g, extDeriv (ω' g) x v = (ArtinGaloisProofs.z6quo.cc g : ℂ) * hfun (ArtinGaloisProofs.z6quo.T X g (x, q)) := by
      intro g
      have hgx := ArtinGaloisProofs.z6quo.act_cone X g hx
      show _ = _ * H (iK K N g • q) (X.act g x)
      simp only [H, Set.indicator_of_mem hgx]
      refine nat X o (γ (iK K N g • q)) (ω' g) g hx
        (((hγ_cd _).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hgx)).differentiableAt (by simp)) ?_
      intro y hy w
      obtain ⟨u, hu, hout⟩ := ArtinGaloisProofs.z6quo.out_smul X (iK K N g) q
      have hgy := ArtinGaloisProofs.z6quo.act_cone X g hy
      simp only [ω', γ, ContinuousAlternatingMap.smul_apply, hout, hlev u hu _ hgy, heqv g y hy]
      rfl
    have hz : ∀ g ∉ S, ∀ y ∈ V, ps (iK K N g • q) (X.act g y) = 0 := by
      intro g hg y hy
      simp [ps, psi, hS0 g hg y hy]
    have hω0 : ∀ g ∉ S, ω' g =ᶠ[𝓝 x] 0 := by
      intro g hg
      filter_upwards [hV.mem_nhds hxV] with y hy
      show ps (iK K N g • q) (X.act g y) • β y a = 0
      rw [hz g hg y hy]; ext w; simp
    have hsumV : ∀ y ∈ V, ∑ g ∈ S, ω' g y = β y a := by
      intro y hy
      ext w
      rw [ContinuousAlternatingMap.sum_apply]
      simp only [ω', ContinuousAlternatingMap.smul_apply]
      rw [← Finset.sum_smul]
      by_cases hβ : β y a = 0
      · simp [hβ]
      have hq : ((a : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = q := QuotientGroup.out_eq' q
      have h1 := hPhi y (hVc hy) a hβ
      rw [hq] at h1
      have h2 := psi_sum X Aq hc0 h1
      rw [tsum_eq_sum (s := S) fun g hg => hz g hg y hy] at h2
      simp only [ps] at h2 ⊢
      rw [h2, one_smul]
    refine ⟨S, fun g hg => ?_, ?_⟩
    · rw [← hnat g, (hω0 g hg).extDeriv_eq]
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    · have hev : (fun y => ∑ g ∈ S, ω' g y) =ᶠ[𝓝 x] (β · a) :=
        Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) hsumV
      rw [← hev.extDeriv_eq, extDeriv_finset_sum X S ω' fun g _ => hdω g, ContinuousAlternatingMap.sum_apply]
      exact Finset.sum_congr rfl fun g _ => hnat g

  have hfD : ∀ z ∈ D, extDeriv (β · z.2.out) z.1 v =
      ∑' g : GL (Fin N) K, (ArtinGaloisProofs.z6quo.cc g : ℂ) * hfun (ArtinGaloisProofs.z6quo.T X g z) := by
    intro z hz
    obtain ⟨S, hS0, hS⟩ := hfold z (hD.2.1 z hz)
    rw [hS, tsum_eq_sum (fun g hg => hS0 g hg)]
  have hoff : ∀ z, z ∉ ArtinGaloisProofs.z6quo.coneCylinder X → hfun z = 0 := fun z hz =>
    Set.indicator_of_notMem (s := X.cone) (show z.1 ∉ X.cone from hz) _
  have hint : ∫ z in D, extDeriv (β · z.2.out) z.1 v ∂X.μ = 0 := by
    rw [setIntegral_congr_fun hD.1 hfD, ← ArtinGaloisProofs.z6quo.int_fd X hD hfun_int hoff, hfun_zero]
  refine ⟨⟨?_, ?_⟩, hint⟩
  ·
    set fI : X.Z → ℂ := fun z => X.cone.indicator (fun x => extDeriv (β · z.2.out) x v) z.1
    have hfI : Measurable fI := by
      refine measurable_from_prod_countable_left fun q => ?_
      have := (ext_cont X (hsm q.out) v).measurable_piecewise continuousOn_const (ArtinGaloisProofs.z6quo.cone_meas X)
        (g := fun _ => (0 : ℂ))
      have e : (fun x => fI (x, q)) = X.cone.piecewise (fun x => extDeriv (β · q.out) x v) (fun _ => (0 : ℂ)) := by
        funext x; simp only [fI, Set.piecewise, Set.indicator]
      rw [e]; exact this
    refine hfI.aestronglyMeasurable.congr ?_
    refine (ae_restrict_iff' hD.1).2 (Eventually.of_forall fun z hz => ?_)
    exact Set.indicator_of_mem (hD.2.1 z hz) _
  ·
    show ∫⁻ z in D, ‖extDeriv (β · z.2.out) z.1 v‖ₑ ∂X.μ < ⊤
    have hcc : ∀ (g : GL (Fin N) K) (w : ℂ), ‖(ArtinGaloisProofs.z6quo.cc g : ℂ) * w‖ₑ = ENNReal.ofReal (ArtinGaloisProofs.z6quo.cc g) * ‖w‖ₑ := by
      intro g w
      rw [enorm_mul, ← ofReal_norm (ArtinGaloisProofs.z6quo.cc g : ℂ), Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (ArtinGaloisProofs.z6quo.cc_pos g)]
    calc ∫⁻ z in D, ‖extDeriv (β · z.2.out) z.1 v‖ₑ ∂X.μ
        ≤ ∫⁻ z in D, ∑' g : GL (Fin N) K, ENNReal.ofReal (ArtinGaloisProofs.z6quo.cc g) * ‖hfun (ArtinGaloisProofs.z6quo.T X g z)‖ₑ ∂X.μ := by
          refine setLIntegral_mono' hD.1 fun z hz => ?_
          obtain ⟨S, hS0, hS⟩ := hfold z (hD.2.1 z hz)
          rw [hS]
          refine (enorm_sum_le _ _).trans ?_
          simp only [hcc]
          exact ENNReal.sum_le_tsum S
      _ = ∫⁻ z in ArtinGaloisProofs.z6quo.coneCylinder X, ‖hfun z‖ₑ ∂X.μ := (ArtinGaloisProofs.z6quo.lint_sum X hD hfun_int.1.enorm).symm
      _ ≤ ∫⁻ z, ‖hfun z‖ₑ ∂X.μ := setLIntegral_le_lintegral _ _
      _ < ⊤ := hfun_int.2

end ArtinGaloisProofs.z6div
