import Gln.ArtinConjecture.GaloisFields.Topology.DeRhamTheorem.InvariantSystemsOfForms
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.DeRhamInjectivity
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.WhitneyFormsOnLists ArtinGalois.DeRhamListComparison ArtinSoluble

theorem slice_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun y => f y • y) x v = f x • v + fderiv ℝ f x v • x := by
  have h : HasFDerivAt (fun y => f y • y) _ x := hf.hasFDerivAt.fun_smul (hasFDerivAt_id x)
  rw [h.fderiv]
  simp

theorem pull_smooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {n : ℕ} {s : Set E} (hs : IsOpen s) {o : E → E [⋀^Fin n]→L[ℝ] F}
    (ho : ContDiffOn ℝ ∞ o s) {f : E → E} (hf : ContDiffOn ℝ ∞ f s) (hm : ∀ x ∈ s, f x ∈ s) :
    ContDiffOn ℝ ∞ (fun x => (o (f x)).compContinuousLinearMap (fderiv ℝ f x)) s := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  let b := Module.finBasis ℝ E
  let Φ : (E [⋀^Fin n]→L[ℝ] F) →ₗ[ℝ] ((Fin n → Fin (Module.finrank ℝ E)) → F) :=
    { toFun := fun a σ => a (fun i => b (σ i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ : Function.Injective Φ := fun a a' e => by
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact Module.Basis.ext_alternating b fun σ _ => congrFun e σ
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective Φ (LinearMap.ker_eq_bot.2 hΦ)
  have hc := hf.contDiffAt (hs.mem_nhds hx)
  have hA : ContDiffAt ℝ ∞ (fun y => (o (f y)).toContinuousMultilinearMap) x :=
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ :
      (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F).contDiff.comp_contDiffAt x
        ((ho.contDiffAt (hs.mem_nhds (hm x hx))).comp x hc)
  let M := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ (fun _ : Fin n => E) (fun _ : Fin n => E) F
  have hL : ContDiffAt ℝ ∞ (fun y => fun _ : Fin n => fderiv ℝ f y) x := contDiffAt_pi.2 fun _ => hc.fderiv_right (by simp)
  have hG := (M.contDiff.comp_contDiffAt x hL).clm_apply hA
  have h : ContDiffAt ℝ ∞ (fun y => fun σ : Fin n → Fin (Module.finrank ℝ E) =>
      M (fun _ => fderiv ℝ f y) (o (f y)).toContinuousMultilinearMap (fun i => b (σ i))) x :=
    contDiffAt_pi.2 fun σ => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F _).contDiff.comp_contDiffAt x hG
  convert (LinearMap.toContinuousLinearMap g).contDiff.comp_contDiffAt x h using 1
  funext y
  refine (LinearMap.congr_fun hg _).symm.trans ?_
  simp [M, Φ]
  rfl

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ)

def ell (x : X.H) : ℝ := ∑ σ, (hm (x σ)).trace.re

theorem ell_lin (r s : ℝ) (x y : X.H) : ell X (r • x + s • y) = r * ell X x + s * ell X y := by
  simp only [ell, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, ArtinGaloisProofs.DeRhamCocycleStokes.hermitianMatrix_smul_add_smul,
    Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]

def traceFunctionalCLM : X.H →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := ell X
    map_add' := fun x y => by simpa using ell_lin X 1 1 x y
    map_smul' := fun r x => by simpa using ell_lin X r 0 x 0 }

theorem phi_ne : Nonempty X.Φ := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  by_cases h : σ ∈ X.Φ
  · exact ⟨⟨σ, h⟩⟩
  · exact ⟨⟨(starRingEnd ℂ).comp σ, by_contra fun h' => h ((X.typ σ).2 h')⟩⟩

theorem ell_pos {x : X.H} (hx : x ∈ X.cone) : 0 < ell X x := by
  have := phi_ne X
  have : Nonempty (Fin N) := ⟨⟨0, X.pos⟩⟩
  exact Finset.sum_pos (fun σ _ => (Complex.pos_iff.1 (hx σ).trace_pos).1) Finset.univ_nonempty

def lam (a : FiniteAdelicGeneralLinear₂ K N) (x : X.H) : ℝ := ∑ᶠ g, φ g x a ^ 2 * traceFunctionalCLM X (ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM X g⁻¹ x)

def sec (a : FiniteAdelicGeneralLinear₂ K N) (x : X.H) : X.H := (lam X φ a x)⁻¹ • x

variable {X φ} (hP : EquivariantPartitionOfUnity₂ X φ)

theorem lam_fin {a : FiniteAdelicGeneralLinear₂ K N} {y : X.H} {T : Finset (GL (Fin N) K)} (hT : ∀ g, g ∉ T → φ g y a = 0) :
    lam X φ a y = ∑ g ∈ T, φ g y a ^ 2 * traceFunctionalCLM X (ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM X g⁻¹ y) :=
  finsum_eq_sum_of_support_subset _ fun g hg => by
    by_contra h
    exact hg (by simp [hT g h])

include hP

theorem lam_pos (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) : 0 < lam X φ a x := by
  obtain ⟨T, hT⟩ := part_sum hP a hx
  rw [lam_fin hT.self_of_nhds.2]
  have hpos : ∀ g : GL (Fin N) K, 0 < traceFunctionalCLM X (ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM X g⁻¹ x) := fun g => ell_pos X (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g⁻¹ hx)
  have hne : ∃ g ∈ T, φ g x a ≠ 0 := by
    by_contra h
    push Not at h
    have := hP.sum x hx a
    rw [finsum_eq_zero_of_forall_eq_zero fun g => by
      by_cases hg : g ∈ T
      · exact h g hg
      · exact hT.self_of_nhds.2 g hg] at this
    exact one_ne_zero this.symm
  obtain ⟨g, hg, hne⟩ := hne
  exact Finset.sum_pos' (fun c _ => mul_nonneg (sq_nonneg _) (hpos c).le)
    ⟨g, hg, mul_pos (by positivity) (hpos g)⟩

theorem lam_smooth (a : FiniteAdelicGeneralLinear₂ K N) : ContDiffOn ℝ ∞ (lam X φ a) X.cone := fun x hx => by
  obtain ⟨T, hT⟩ := part_sum hP a hx
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hT.mono fun y hy => lam_fin hy.2)
  exact ContDiffAt.sum fun g _ =>
    (((hP.smooth g a).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)).pow 2).mul
      ((traceFunctionalCLM X).comp (ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM X g⁻¹)).contDiff.contDiffAt

theorem lam_eqv (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) :
    lam X φ (iK K N g * a) (X.act g x) = lam X φ a x := by
  unfold lam
  rw [← finsum_comp_equiv (Equiv.mulLeft g)]
  refine finsum_congr fun c => ?_
  rw [Equiv.coe_mulLeft]
  dsimp only
  rw [hP.eqv g c x hx a, ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM_apply, ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM_apply, ← ArtinGaloisProofs.StabilizerFiniteness.act_mul, _root_.mul_inv_rev,
    inv_mul_cancel_right]

theorem lam_scale {r : ℝ} (hr : 0 < r) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) :
    lam X φ a (r • x) = r * lam X φ a x := by
  obtain ⟨T, hT⟩ := part_sum hP a hx
  rw [lam_fin hT.self_of_nhds.2, lam_fin fun g hg => (hP.scale r hr g x hx a).trans (hT.self_of_nhds.2 g hg),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [hP.scale r hr g x hx a, map_smul, map_smul, smul_eq_mul]; ring

theorem sec_cone (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) : sec X φ a x ∈ X.cone :=
  ArtinGaloisProofs.WhitneyFormSplit.smul_cone (inv_pos.2 (lam_pos hP a hx)) hx

theorem sec_smooth (a : FiniteAdelicGeneralLinear₂ K N) : ContDiffOn ℝ ∞ (sec X φ a) X.cone :=
  ((lam_smooth hP a).inv fun _ hx => (lam_pos hP a hx).ne').smul contDiffOn_id

theorem sec_fderiv (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) (v : X.H) :
    fderiv ℝ (sec X φ a) x v = (lam X φ a x)⁻¹ • v + fderiv ℝ (fun y => (lam X φ a y)⁻¹) x v • x :=
  slice_fderiv (f := fun y => (lam X φ a y)⁻¹)
    ((((lam_smooth hP a).inv fun _ hx => (lam_pos hP a hx).ne').differentiableOn (by simp)).differentiableAt
      ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)) v

theorem sec_diff (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) : DifferentiableAt ℝ (sec X φ a) x :=
  ((sec_smooth hP a).differentiableOn (by simp)).differentiableAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)

theorem sec_fderiv_eqv (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) (v : X.H) :
    fderiv ℝ (sec X φ (iK K N g * a)) (X.act g x) (X.act g v) = X.act g (fderiv ℝ (sec X φ a) x v) := by
  let A := ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM X g
  have e : (fun y => sec X φ (iK K N g * a) (A y)) =ᶠ[𝓝 x] fun y => A (sec X φ a y) := by
    filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy
    simp only [sec, A, map_smul]
    rw [ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM_apply, lam_eqv hP g a hy]
  have h1 := ((sec_diff hP (iK K N g * a) (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hx)).hasFDerivAt).comp x A.hasFDerivAt
  have h2 := A.hasFDerivAt.comp x (sec_diff hP a hx).hasFDerivAt
  exact congrArg (fun L : X.H →L[ℝ] X.H => L v) ((h1.congr_of_eventuallyEq e.symm).unique h2)

theorem sec_scale {r : ℝ} (hr : 0 < r) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) : sec X φ a (r • x) = sec X φ a x := by
  rw [sec, lam_scale hP hr a hx, sec, smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

theorem sec_fderiv_scale {r : ℝ} (hr : 0 < r) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) (v : X.H) :
    fderiv ℝ (sec X φ a) (r • x) (r • v) = fderiv ℝ (sec X φ a) x v := by
  let A : X.H →L[ℝ] X.H := r • ContinuousLinearMap.id ℝ X.H
  have e : (fun y => sec X φ a (A y)) =ᶠ[𝓝 x] sec X φ a := by
    filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy using sec_scale hP hr a hy
  have h1 := ((sec_diff hP a (ArtinGaloisProofs.WhitneyFormSplit.smul_cone hr hx)).hasFDerivAt).comp x (A.hasFDerivAt (x := x))
  exact congrArg (fun L : X.H →L[ℝ] X.H => L v) ((h1.congr_of_eventuallyEq e.symm).unique (sec_diff hP a hx).hasFDerivAt)

theorem sec_euler (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) : fderiv ℝ (sec X φ a) x x = 0 := by
  have hl : HasDerivAt (fun r : ℝ => r • x) x 1 := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasFDerivAt (sec X φ a) (fderiv ℝ (sec X φ a) x) ((1 : ℝ) • x) := by
    rw [one_smul]; exact (sec_diff hP a hx).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (1 : ℝ) hl
  have e : (sec X φ a ∘ fun r : ℝ => r • x) =ᶠ[𝓝 1] fun _ => sec X φ a x := by
    filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with r hr using sec_scale hP hr a hx
  exact (h2.congr_of_eventuallyEq e.symm).unique (hasDerivAt_const _ _)

theorem slice {m : ℕ} {w : X.ValuedDifferentialForm (m + 1)} (hw : X.Closed0 false w) {β₀ : X.ValuedDifferentialForm m}
    (hs : ∀ a, ContDiffOn ℝ ∞ (β₀ · a) X.cone)
    (he : ∀ g, ∀ x ∈ X.cone, ∀ a v, β₀ (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = X.ρ false g *ᵥ β₀ x a v)
    (hl : ∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, β₀ x (a * u) = β₀ x a) (hd : ∀ a, ∀ x ∈ X.cone, extDeriv (β₀ · a) x = w x a) :
    ∃ β : X.ValuedDifferentialForm m, IsSmoothInvariantForm X false β ∧ ∀ a, ∀ x ∈ X.cone, extDeriv (β · a) x = w x a := by
  refine ⟨fun x a => (β₀ (sec X φ a x) a).compContinuousLinearMap (fderiv ℝ (sec X φ a) x),
    ⟨fun a => ?_, fun g x hx a v => ?_, fun u hu x hx a => ?_, fun r hr x hx a v => ?_, fun x hx a v i hi => ?_⟩,
    fun a x hx => ?_⟩
  · exact pull_smooth (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (hs a) (sec_smooth hP a) fun x hx => sec_cone hP a hx
  · simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, sec_fderiv_eqv hP g a hx]
    have e : sec X φ (iK K N g * a) (X.act g x) = X.act g (sec X φ a x) := by
      rw [sec, lam_eqv hP g a hx, sec, ← ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM_apply, ← ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM_apply, map_smul]
    rw [e]
    exact he g _ (sec_cone hP a hx) a _
  · have e : sec X φ (a * u) = sec X φ a := by funext y; simp only [sec, lam, hP.lev u hu]
    simp only [e, hl u hu _ (sec_cone hP a hx) a]
  · simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, Pi.smul_apply,
      sec_scale hP hr a hx, sec_fderiv_scale hP hr a hx]
  · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact ContinuousAlternatingMap.map_coord_zero _ i (by simp [hi, sec_euler hP a hx])
  · rw [extDeriv_pullback (r := 2)
      (((hs a).differentiableOn (by simp)).differentiableAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds (sec_cone hP a hx)))
      (((sec_smooth hP a).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)).of_le
        (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))) (by simp), hd a _ (sec_cone hP a hx)]
    ext1 v
    have hr := inv_pos.2 (lam_pos hP a hx)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, sec_fderiv hP a hx]
    rw [alt_shift (w (sec X φ a x) a) x ?_ (fun i => (lam X φ a x)⁻¹ • v i)
      (fun i => fderiv ℝ (fun y => (lam X φ a y)⁻¹) x (v i))]
    · exact hw.scale _ hr x hx a v
    · intro u i hi
      have h0 := hw.basic _ (sec_cone hP a hx) a (Function.update u i (sec X φ a x)) i (by simp)
      have e : Function.update u i x = u := by rw [← hi, Function.update_eq_self]
      have hr' := hr.ne'
      generalize hc : w (sec X φ a x) a = f at h0 ⊢
      rw [sec, ContinuousAlternatingMap.map_update_smul, e] at h0
      exact (smul_eq_zero.1 h0).resolve_left hr'

end ArtinGaloisProofs.DeRhamInjectivity
