import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.IsobaricSums

open Matrix Filter Topology RamanujanSelberg
open scoped Classical ContDiff

noncomputable section
namespace GeneralLinearForms.InfinitesimalCharacterComparison

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H)

abbrev Mx (n : ℕ) (𝕜 : Type) : Type := Fin n → Fin n → 𝕜
def InvertibleMatrixSet₂ (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Set (Mx n 𝕜) := {x | (Matrix.of x).det ≠ 0}
def ex (φ : H → ℂ) (g : H) (x : Mx n 𝕜) : ℂ := if h : x ∈ InvertibleMatrixSet₂ n 𝕜 then φ (g * j (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) h)) else 0
def vl (h : GL (Fin n) 𝕜) : Mx n 𝕜 := h.val
def mulL (a : Matrix (Fin n) (Fin n) 𝕜) : Mx n 𝕜 →L[ℝ] Mx n 𝕜 := LinearMap.toContinuousLinearMap
  { toFun := fun x => (a * Matrix.of x : Matrix _ _ 𝕜)
    map_add' := fun x y => Matrix.mul_add a (Matrix.of x) (Matrix.of y)
    map_smul' := fun c x => Matrix.mul_smul a c (Matrix.of x) }

theorem contDiff_det₃ {m : WithTop ℕ∞} {f : Mx n 𝕜 → Matrix (Fin n) (Fin n) 𝕜} (h : ∀ a b, ContDiff ℝ m fun x => f x a b) : ContDiff ℝ m fun x => (f x).det := by
  simp only [det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)
theorem contDiff_entry₂ {m : WithTop ℕ∞} (a b : Fin n) : ContDiff ℝ m fun x : Mx n 𝕜 => x a b := contDiff_apply_apply ℝ 𝕜 a b
theorem isOpen_Un : IsOpen (InvertibleMatrixSet₂ n 𝕜) := isOpen_ne_fun (contDiff_det₃ (m := 0) (f := fun x => Matrix.of x) contDiff_entry₂).continuous continuous_const
theorem vl_mem_Un (h : GL (Fin n) 𝕜) : vl h ∈ InvertibleMatrixSet₂ n 𝕜 := h.det_ne_zero
theorem exists_eq_vl_of_mem_Un {x : Mx n 𝕜} (h : x ∈ InvertibleMatrixSet₂ n 𝕜) : ∃ g, x = vl g := ⟨GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) h, rfl⟩
theorem extension_apply_val (φ : H → ℂ) (g : H) (h : GL (Fin n) 𝕜) : ex j φ g (vl h) = φ (g * j h) :=
  (dif_pos (vl_mem_Un h)).trans (congrArg (fun x => φ (g * j x)) (Units.ext rfl))
theorem contDiffOn_inv_entry {m : WithTop ℕ∞} (a b : Fin n) : ContDiffOn ℝ m (fun x : Mx n 𝕜 => (Matrix.of x)⁻¹ a b) (InvertibleMatrixSet₂ n 𝕜) := by
  simp only [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((contDiff_det₃ (f := fun x => Matrix.of x) contDiff_entry₂).contDiffOn.inv fun _ h => h).mul (contDiff_det₃ fun c d => ?_).contDiffOn
  simp only [updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact contDiff_entry₂ c d
theorem smooth_iff {φ : H → ℂ} : SmoothAt j φ ↔ ∀ g, ContDiffOn ℝ ∞ (ex j φ g) (InvertibleMatrixSet₂ n 𝕜) :=
  forall_congr' fun g => ⟨fun ⟨_, p, q⟩ => p.congr fun _ h => (dif_pos h).trans (q _), fun p => ⟨_, p, fun h => (extension_apply_val j φ g h).symm⟩⟩

theorem exp_entry (X : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp ((t : 𝕜) • X)) a b) (X a b) 0 := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) 𝕜) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) 𝕜) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  let L : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] 𝕜 := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 a b)
  have := L.hasFDerivAt.comp_hasDerivAt 0 h
  have e : (fun t : ℝ => (NormedSpace.exp ((t : 𝕜) • X)) a b) = L ∘ fun u : ℝ => NormedSpace.exp (u • X) := by
    ext t
    rw [← RCLike.real_smul_eq_coe_smul]; rfl
  rw [e]; exact this

theorem lie_eq {φ : H → ℂ} {g : H} {L : Mx n 𝕜 →L[ℝ] ℂ} (h : HasFDerivAt (ex j φ g) L (vl 1)) (X : Matrix (Fin n) (Fin n) 𝕜) : lie j X φ g = L X := by
  have h1 : HasDerivAt (fun t : ℝ => vl (Matrix.isUnit_exp ((t : 𝕜) • X)).unit) (X : Mx n 𝕜) 0 :=
    hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => exp_entry X a b
  have e : vl 1 = vl (Matrix.isUnit_exp (((0 : ℝ) : 𝕜) • X)).unit := congrArg vl (Units.ext (by simp))
  exact (congrArg (deriv · 0) (funext fun t => (extension_apply_val j φ g _).symm)).trans (h.comp_hasDerivAt_of_eq (0 : ℝ) h1 e).deriv

theorem shift {φ : H → ℂ} {g : H} {x : GL (Fin n) 𝕜} (a : GL (Fin n) 𝕜) {L : Mx n 𝕜 →L[ℝ] ℂ} (h : HasFDerivAt (ex j φ g) L (vl (a * x))) :
    HasFDerivAt (ex j φ (g * j a)) (L.comp (mulL a.val)) (vl x) := by
  refine (HasFDerivAt.comp (vl x) (g := ex j φ g) h (mulL a.val).hasFDerivAt).congr_of_eventuallyEq (mem_of_superset (isOpen_Un.mem_nhds (vl_mem_Un x)) fun y hy => ?_)
  obtain ⟨y, rfl⟩ := exists_eq_vl_of_mem_Un hy
  exact (extension_apply_val j φ _ y).trans ((congrArg φ (by rw [map_mul, mul_assoc])).trans (extension_apply_val j φ g (a * y)).symm)

theorem SmoothAt.has {φ : H → ℂ} (h : SmoothAt j φ) (g : H) (x : GL (Fin n) 𝕜) : HasFDerivAt (ex j φ g) (fderiv ℝ (ex j φ g) (vl x)) (vl x) :=
  ((((smooth_iff j).1 h g).contDiffAt (isOpen_Un.mem_nhds (vl_mem_Un x))).differentiableAt (by simp)).hasFDerivAt

theorem smooth_lie {φ : H → ℂ} (h : SmoothAt j φ) (X : Matrix (Fin n) (Fin n) 𝕜) : SmoothAt j (lie j X φ) := by
  intro g
  refine ⟨fun x => fderiv ℝ (ex j φ g) x (fun a c => ∑ b, x a b * X b c), ?_, fun x => ?_⟩
  · refine ContDiffOn.clm_apply ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_Un).1 ((smooth_iff j).1 h g)).2 (ContDiff.contDiffOn ?_)
    exact contDiff_pi.2 fun a => contDiff_pi.2 fun c => ContDiff.sum fun b _ => (contDiff_entry₂ a b).mul contDiff_const
  · have := SmoothAt.has j h g x
    rw [← mul_one x] at this
    rw [lie_eq j (shift j x this), mul_one]
    rfl

theorem smooth_comb {φ ψ χ : H → ℂ} (h : SmoothAt j φ) (k : SmoothAt j ψ) (l : SmoothAt j χ) (x y z : ℂ) : SmoothAt j fun g => x * φ g + y * ψ g + z * χ g := by
  intro g
  obtain ⟨a, a1, a2⟩ := h g
  obtain ⟨b, b1, b2⟩ := k g
  obtain ⟨c, c1, c2⟩ := l g
  exact ⟨_, ((contDiffOn_const.mul a1).add (contDiffOn_const.mul b1)).add (contDiffOn_const.mul c1), fun u => by simp only [a2, b2, c2]; rfl⟩

theorem dec (L : Mx n 𝕜 →L[ℝ] ℂ) (y z : Mx n ℝ) : L (fun a b => y a b + z a b * RCLike.I) =
    ∑ a, ∑ b, (y a b * L (single a b 1 : Matrix _ _ 𝕜) + z a b * L (single a b RCLike.I : Matrix _ _ 𝕜)) := by
  have e : (fun a b => y a b + z a b * RCLike.I : Mx n 𝕜) = ∑ a, ∑ b, (y a b • Matrix.of.symm (single a b 1) + z a b • Matrix.of.symm (single a b RCLike.I)) := by
    funext c d
    simp [Finset.sum_apply, single, ite_and, RCLike.real_smul_eq_coe_mul, Finset.sum_add_distrib]
  simp only [e, map_sum, map_add, map_smul, Complex.real_smul]
  rfl

theorem smooth_of (S : (H → ℂ) → Prop) (h : ∀ φ, S φ → (∀ g, ∃ L : Mx n 𝕜 →L[ℝ] ℂ, HasFDerivAt (ex j φ g) L (vl 1)) ∧
    ∀ a b, S (lie j (single a b 1) φ) ∧ S (lie j (single a b RCLike.I) φ)) {φ : H → ℂ} (p : S φ) : SmoothAt j φ := by
  have d (φ : H → ℂ) (p : S φ) (g : H) (x : GL (Fin n) 𝕜) : ∃ L : Mx n 𝕜 →L[ℝ] ℂ, HasFDerivAt (ex j φ (g * j x)) L (vl 1) ∧
      HasFDerivAt (ex j φ g) (L.comp (mulL x⁻¹.val)) (vl x) := by
    obtain ⟨L, q⟩ := (h φ p).1 (g * j x)
    refine ⟨L, q, ?_⟩
    rw [← inv_mul_cancel x] at q
    simpa only [map_inv, mul_inv_cancel_right] using shift j x⁻¹ q
  have df (φ : H → ℂ) (p : S φ) (g : H) : DifferentiableOn ℝ (ex j φ g) (InvertibleMatrixSet₂ n 𝕜) := fun x hx => by
    obtain ⟨x, rfl⟩ := exists_eq_vl_of_mem_Un hx
    exact (d φ p g x).choose_spec.2.differentiableAt.differentiableWithinAt
  refine (smooth_iff j).2 fun g => contDiffOn_infty.2 fun m => ?_
  induction m generalizing φ with
  | zero => exact contDiffOn_zero.2 (df φ p g).continuousOn
  | succ m ih =>
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Un).2 ⟨df φ p g, by simp, contDiffOn_clm_apply.2 fun y => ?_⟩
    have c (a b : Fin n) : ContDiffOn ℝ m (fun x : Mx n 𝕜 => ((Matrix.of x)⁻¹ * Matrix.of y) a b) (InvertibleMatrixSet₂ n 𝕜) :=
      ContDiffOn.sum (s := Finset.univ) (f := fun c (x : Mx n 𝕜) => (Matrix.of x)⁻¹ a c * y c b) fun c _ => (contDiffOn_inv_entry a c).mul contDiffOn_const
    refine ContDiffOn.congr (ContDiffOn.sum (s := Finset.univ) fun a _ => ContDiffOn.sum (s := Finset.univ) fun b _ =>
      (((Complex.ofRealCLM.comp RCLike.reCLM).contDiff.comp_contDiffOn (c a b)).mul (ih ((h φ p).2 a b).1)).add
      (((Complex.ofRealCLM.comp RCLike.imCLM).contDiff.comp_contDiffOn (c a b)).mul (ih ((h φ p).2 a b).2))) fun x hx => ?_
    obtain ⟨x, rfl⟩ := exists_eq_vl_of_mem_Un hx
    obtain ⟨L, q, r⟩ := d φ p g x
    simp only [r.fderiv, extension_apply_val, lie_eq j q]
    refine Eq.trans (congrArg L ?_) (dec L _ _)
    funext a b
    exact (congrArg (fun u => (u * Matrix.of y) a b) (Matrix.coe_units_inv x)).trans (RCLike.re_add_im _).symm

end GeneralLinearForms.InfinitesimalCharacterComparison
