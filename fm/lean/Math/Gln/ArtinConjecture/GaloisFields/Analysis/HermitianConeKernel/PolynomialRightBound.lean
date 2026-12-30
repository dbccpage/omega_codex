import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.RightDerivativeBound
set_option autoImplicit false
open Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

theorem norm_deriv_inv_pow_le (w : ℂ) (hw : w ≠ 0) (n : ℕ) : ‖-(↑n * w ^ (n - 1)) / (w ^ n) ^ 2‖ ≤ n * ‖w⁻¹‖ ^ (n + 1) := by
  rcases n with _ | m
  · simp
  · have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    simp only [norm_div, norm_neg, norm_mul, norm_pow, norm_inv, Nat.add_sub_cancel, Complex.norm_natCast]
    apply le_of_eq
    rw [inv_pow]
    field_simp
    ring

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem Q_bd2 {n : ℕ} {R : ∀ σ : X.Φ, Fin (X.d σ) → Fin (X.d σ) → MvPolynomial (Fin N × Fin N) ℂ}
    (hQ : ∀ x ∈ X.cone, ∀ x' ∈ X.cone, ∀ a b : X.δ, X.Q x x' 1 a b =
      ((∏ σ : X.Φ, (hm (x' σ)).det) ^ n)⁻¹ * ((∏ σ : X.Φ, ((hm (x σ)).det ^ n *
        MvPolynomial.eval (fun q => (hm (x' σ) * (hm (x σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ)))) *
        ∏ σ ∈ Finset.univ.filter (fun σ => σ ∉ X.Φ), (1 : Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (a σ) (b σ)))
    {Dd : ℕ} (hDd : EvP X (ArtinGaloisProofs.GindikinIntegralSplit.detPolynomial N) Dd)
    {D2 : ∀ σ : X.Φ, Fin (X.d σ) → Fin (X.d σ) → ℕ} (hD2 : ∀ σ b a, EvP X (R σ b a) (D2 σ b a))
    {B₀ : Set X.H} (hB : IsCompact B₀) (hBc : B₀ ⊆ X.cone) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ B₀, ∀ x' ∈ X.cone, ∀ a b : X.δ,
      ‖fderiv ℝ (fun y' => X.Q x y' 1 a b) x'‖ ≤
        C * X.sz x' ^ (N * Fintype.card X.Φ * (n + 1) + ∑ _σ : X.Φ, Dd + ∑ σ, ∑ b, ∑ a, D2 σ b a) := by
  have hU := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  have hUu : IsOpen (univ : Set X.H) := isOpen_univ
  have hBU : ({0} : Set X.H) ⊆ univ := subset_univ _
  obtain ⟨-, hmul, hdetb⟩ := translation_parameter_bounds X hB hBc
  have h1 : ∀ p ∈ B₀ ×ˢ (univ : Set X.H), (1 : ℝ) ≤ 1 + ‖p.2‖ := fun p _ => wt_one X p.2
  obtain ⟨Cd, hCd, bd⟩ := norm_fderiv_dete_le_one_add_norm_pow X hDd hB hBc
  have hG : ∀ a b : X.δ, IsWeightedSmooth (univ : Set X.H) {0} (B₀ ×ˢ univ)
      (fun p : X.H × X.H => (1 + ‖p.2‖) ^ (∑ σ, D2 σ (b σ) (a σ)))
      (fun z p => ∏ σ : X.Φ, ((hm (p.1 σ)).det ^ n *
        MvPolynomial.eval (fun q => (hm ((z + p.2) σ) * (hm (p.1 σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ)))) := by
    intro a b
    refine cl_prod hUu hBU h1 _ _ (fun σ _ => ?_)
    obtain ⟨A, hA⟩ := hdetb n σ
    have e1 := hD2 σ (b σ) (a σ) univ {0} (B₀ ×ˢ univ) (fun p => 1 + ‖p.2‖)
      (fun q z p => (hm ((z + p.2) σ) * (hm (p.1 σ))⁻¹) q.1 q.2) hUu hBU h1 (fun q => hmul σ q.1 q.2)
    have e2 : IsWeightedSmooth (univ : Set X.H) {0} (B₀ ×ˢ (univ : Set X.H)) (fun _ : X.H × X.H => (1 : ℝ))
        (fun _ p => (hm (p.1 σ)).det ^ n) :=
      cl_par (U := univ) (B := {0}) (S := B₀ ×ˢ (univ : Set X.H)) (wt := fun _ => (1 : ℝ))
        (fun _ _ => zero_le_one) (fun p => (hm (p.1 σ)).det ^ n) A (fun p hp => by
          calc ‖(hm (p.1 σ)).det ^ n‖ ≤ A := hA p hp
            _ = A * 1 := (mul_one A).symm)
    exact cl_mono (cl_mul hUu hBU (fun _ _ => zero_le_one) e2 e1) (fun p _ => by rw [one_mul])
  have hw0 : ∀ (e : ℕ), ∀ p ∈ B₀ ×ˢ (univ : Set X.H), (0 : ℝ) ≤ (1 + ‖p.2‖) ^ e :=
    fun e p hp => pow_nonneg (zero_le_one.trans (h1 p hp)) e
  choose CG hCG bG using fun (a b : X.δ) => tr_fd (hw0 _) (hG a b)
  set CS : ℝ := ∑ a, ∑ b, CG a b
  have hCS : 0 ≤ CS := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hCG a b
  set F : ℝ := (N.factorial : ℝ) ^ Fintype.card X.Φ
  have hF : 0 ≤ F := by positivity
  refine ⟨F ^ n * CS + CS * (n * (F ^ (n + 1) * Cd)), by positivity, fun x hx x' hx' a b => ?_⟩
  have hxc := hBc hx
  set Dc : X.H → ℂ := fun y => ∏ σ : X.Φ, (hm (y σ)).det with hDcdef
  set Gt : X.H → ℂ := fun y => ∏ σ : X.Φ, ((hm (x σ)).det ^ n *
    MvPolynomial.eval (fun q => (hm (y σ) * (hm (x σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ))) with hGtdef
  set cst : ℂ := ∏ σ ∈ Finset.univ.filter (fun σ => σ ∉ X.Φ),
    (1 : Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (a σ) (b σ) with hcst
  have heq : (fun y' => X.Q x y' 1 a b) =ᶠ[𝓝 x'] (fun y' => (Dc y' ^ n)⁻¹ * (cst * Gt y')) :=
    Filter.eventually_of_mem (hU.mem_nhds hx') (fun y hy => by
      simp only; rw [hQ x hxc y hy a b]; ring)
  have hGb := bG a b (x, x') ⟨hx, mem_univ _⟩ Gt x' (fun z => rfl)
  have hGd : DifferentiableAt ℝ Gt x' := by
    have hc : ContDiff ℝ ∞ (fun z => Gt (z + x')) := by
      rw [← contDiffOn_univ]; exact (hG a b).1 (x, x') ⟨hx, mem_univ _⟩
    have h2 : DifferentiableAt ℝ (fun y => (fun z => Gt (z + x')) (y - x')) x' :=
      (hc.differentiable (by simp) _).comp x' ((differentiableAt_id).sub_const x')
    simpa using h2
  have hDcc : ContDiff ℝ ∞ Dc := contDiff_prod fun σ _ => contDiff_det_hm X σ
  have hDcd : HasFDerivAt Dc (fderiv ℝ Dc x') x' := (hDcc.differentiable (by simp) x').hasFDerivAt
  have hD0 : Dc x' ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ _ => det_ne X hx' σ
  have hg := ((hasDerivAt_pow n (Dc x')).inv (pow_ne_zero n hD0)).comp_hasFDerivAt x' hDcd
  have hRd : HasFDerivAt (fun y => (Dc y ^ n)⁻¹)
      ((-(↑n * Dc x' ^ (n - 1)) / (Dc x' ^ n) ^ 2) • fderiv ℝ Dc x') x' := hg
  rw [heq.fderiv_eq, fderiv_fun_mul hRd.differentiableAt ((hGd.const_mul cst)), fderiv_const_mul hGd, hRd.fderiv]
  have hinv : ‖(Dc x')⁻¹‖ ≤ F * X.sz x' ^ (N * Fintype.card X.Φ) := inv_det_bd X x'
  set Z : ℝ := X.sz x' ^ (N * Fintype.card X.Φ)
  have hZ : 1 ≤ Z := one_le_pow₀ (one_le_sz X x')
  set W : ℝ := 1 + ‖x'‖
  have hW : 1 ≤ W := wt_one X x'
  have hR1 : ‖(Dc x' ^ n)⁻¹‖ ≤ (F * Z) ^ n := by
    rw [← inv_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hinv n
  have hR2 : ‖(-(↑n * Dc x' ^ (n - 1)) / (Dc x' ^ n) ^ 2) • fderiv ℝ Dc x'‖ ≤
      n * (F * Z) ^ (n + 1) * (Cd * W ^ (∑ _σ : X.Φ, Dd)) := by
    rw [norm_smul]
    exact mul_le_mul ((norm_deriv_inv_pow_le _ hD0 n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hinv _) (Nat.cast_nonneg n))) ((bd x hx x').1) (norm_nonneg _) (by positivity)
  have hc1 : ‖cst‖ ≤ 1 := cst_le X a b
  set e : ℕ := ∑ σ, D2 σ (b σ) (a σ)
  have hCG1 : CG a b ≤ CS :=
    (sum_bound (fun b => CG a b) b (hCG a)).trans (sum_bound (fun a => ∑ b, CG a b) a
      (fun a => Finset.sum_nonneg fun b _ => hCG a b))
  have hG1 : ‖Gt x'‖ ≤ CS * W ^ e := hGb.1.trans (mul_le_mul_of_nonneg_right hCG1 (by positivity))
  have hG2 : ‖fderiv ℝ Gt x'‖ ≤ CS * W ^ e := hGb.2.trans (mul_le_mul_of_nonneg_right hCG1 (by positivity))
  have he : e ≤ ∑ σ, ∑ b, ∑ a, D2 σ b a :=
    Finset.sum_le_sum fun σ _ => (Finset.single_le_sum (f := fun a => D2 σ (b σ) a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (a σ))).trans (Finset.single_le_sum (f := fun b => ∑ a, D2 σ b a)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (b σ)))
  set Dd' : ℕ := ∑ _σ : X.Φ, Dd
  set Dall : ℕ := ∑ σ, ∑ b, ∑ a, D2 σ b a
  have hWS : W ^ (e + Dd') ≤ X.sz x' ^ (Dd' + Dall) :=
    (pow_le_pow_left₀ (zero_le_one.trans hW) (le_sz X x') _).trans
      (pow_le_pow_right₀ (one_le_sz X x') (by omega))
  have hZn : Z ^ n ≤ Z ^ (n + 1) := pow_le_pow_right₀ hZ (Nat.le_succ n)
  have hWe : W ^ e ≤ W ^ (e + Dd') := pow_le_pow_right₀ hW (Nat.le_add_right e Dd')
  have hfin : X.sz x' ^ (N * Fintype.card X.Φ * (n + 1) + Dd' + Dall) = Z ^ (n + 1) * X.sz x' ^ (Dd' + Dall) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [hfin]
  calc ‖(Dc x' ^ n)⁻¹ • (cst • fderiv ℝ Gt x') +
        (cst * Gt x') • ((-(↑n * Dc x' ^ (n - 1)) / (Dc x' ^ n) ^ 2) • fderiv ℝ Dc x')‖
      ≤ ‖(Dc x' ^ n)⁻¹‖ * (‖cst‖ * ‖fderiv ℝ Gt x'‖) + (‖cst‖ * ‖Gt x'‖) *
          ‖(-(↑n * Dc x' ^ (n - 1)) / (Dc x' ^ n) ^ 2) • fderiv ℝ Dc x'‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_smul, norm_mul]
    _ ≤ (F * Z) ^ n * (1 * (CS * W ^ e)) + (1 * (CS * W ^ e)) * (n * (F * Z) ^ (n + 1) * (Cd * W ^ Dd')) := by
        gcongr
    _ = F ^ n * CS * (Z ^ n * W ^ e) + CS * (n * (F ^ (n + 1) * Cd)) * (Z ^ (n + 1) * (W ^ e * W ^ Dd')) := by
        ring
    _ ≤ F ^ n * CS * (Z ^ (n + 1) * W ^ (e + Dd')) + CS * (n * (F ^ (n + 1) * Cd)) * (Z ^ (n + 1) * W ^ (e + Dd')) := by
        rw [← pow_add]
        gcongr
    _ ≤ (F ^ n * CS + CS * (n * (F ^ (n + 1) * Cd))) * (Z ^ (n + 1) * X.sz x' ^ (Dd' + Dall)) := by
        rw [← add_mul]
        gcongr
    _ = _ := by ring

end ArtinGaloisProofs.z6ker
