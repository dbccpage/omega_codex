import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.TraceEquivariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology
open scoped Classical ContDiff ComplexOrder Kronecker
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma ten_mul_ten (X : Setup K N) (y y' : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (hy : ∀ σ, (y σ).det ≠ 0)
    (hy' : ∀ σ, (y' σ).det ≠ 0) : X.tensorRepMatrix y * X.tensorRepMatrix y' = X.tensorRepMatrix (fun σ => y σ * y' σ) := by
  have hyy : ∀ σ, (y σ * y' σ).det ≠ 0 := fun σ => by rw [Matrix.det_mul]; exact mul_ne_zero (hy σ) (hy' σ)
  ext a b
  simp only [Setup.tensorRepMatrix, Matrix.mul_apply, Matrix.of_apply, dif_pos (hy _), dif_pos (hy' _), dif_pos (hyy _)]
  have hmk : ∀ σ, GeneralLinearGroup.mkOfDetNeZero (y σ * y' σ) (hyy σ) =
      GeneralLinearGroup.mkOfDetNeZero (y σ) (hy σ) * GeneralLinearGroup.mkOfDetNeZero (y' σ) (hy' σ) := by
    intro σ; ext : 1; rfl
  simp only [hmk, map_mul, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma Q_act (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) :
    X.Q x (X.act g x') 1 * X.ρ false g = (∏ σ : X.Φ, (g.val.map σ.1).det ^ (-(N : ℤ))) • X.Q x x' g := by
  have hg : ∀ σ : K →+* ℂ, (g.val.map σ).det ≠ 0 := fun σ => by
    rw [det_map]; exact (map_ne_zero σ).mpr (g.isUnit.map Matrix.detMonoidHom).ne_zero
  have hu1 : ∀ σ : X.Φ, (X.u x (X.act g x') 1 σ).det ≠ 0 := fun σ =>
    u_det_ne X x (X.act g x') hx (coneAct K N X g x' hx').1 1 σ
  unfold Setup.Q Setup.ρ
  simp only [Bool.false_eq_true, if_false]
  rw [Matrix.smul_mul, ten_mul_ten X _ _ (fun σ => ?_) hg, smul_smul]
  · congr 1
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [u_act, Matrix.det_mul, mul_zpow]
    · congr 1
      funext σ
      by_cases h : σ ∈ X.Φ
      · simp only [dif_pos h]
        rw [u_act, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((hg σ).isUnit), Matrix.mul_one]
      · simp only [dif_neg h, Units.val_one, Matrix.map_one σ σ.map_zero σ.map_one, Matrix.one_mul]
  · by_cases h : σ ∈ X.Φ
    · simp only [dif_pos h]; exact det_ne_inv _ (hu1 ⟨σ, h⟩)
    · simp only [dif_neg h, Units.val_one, Matrix.map_one σ σ.map_zero σ.map_one, Matrix.det_one]; exact one_ne_zero

lemma det_T (X : Setup K N) (G : X.Φ → Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.of fun k j : X.ι => if k.1 = j.1 ∧ k.2.2 = j.2.2 then G j.1 j.2.1 k.2.1 else 0).det =
      ∏ σ, (G σ).det ^ N := by
  let e : X.ι ≃ (Fin N × Fin N) × X.Φ := Equiv.prodComm _ _
  have h : (Matrix.of fun k j : X.ι => if k.1 = j.1 ∧ k.2.2 = j.2.2 then G j.1 j.2.1 k.2.1 else 0) =
      Matrix.reindex e.symm e.symm (Matrix.blockDiagonal fun σ => (G σ)ᵀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    ext k j
    obtain ⟨σ', c, b'⟩ := k
    obtain ⟨σ, a, b⟩ := j
    simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, Matrix.one_apply]
    by_cases h1 : σ' = σ
    · subst h1
      by_cases h2 : b' = b
      · subst h2; simp
      · simp [h2]
    · simp [h1]
  rw [h, Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [Matrix.det_kronecker, Matrix.det_transpose, Matrix.det_one, one_pow, mul_one, Fintype.card_fin]

lemma det_rows (X : Setup K N) (G : X.Φ → Matrix (Fin N) (Fin N) ℂ) (D : X.ι → X.Φ → Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.of fun i j : X.ι => (G j.1 * D i j.1) j.2.1 j.2.2).det =
      (∏ σ, (G σ).det ^ N) * (Matrix.of fun i j : X.ι => D i j.1 j.2.1 j.2.2).det := by
  have h : (Matrix.of fun i j : X.ι => (G j.1 * D i j.1) j.2.1 j.2.2) =
      (Matrix.of fun i j : X.ι => D i j.1 j.2.1 j.2.2) *
        (Matrix.of fun k j : X.ι => if k.1 = j.1 ∧ k.2.2 = j.2.2 then G j.1 j.2.1 k.2.1 else 0) := by
    ext i j
    obtain ⟨σ, a, b⟩ := j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single σ]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [and_self, if_true]
        ring
      · intro b' _ hb'
        simp [hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro σ' _ hσ'
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hσ']
    · intro h; exact absurd (Finset.mem_univ σ) h
  rw [h, Matrix.det_mul, det_T, mul_comm]

def Lmap (X : Setup K N) (g : GL (Fin N) K) : (X.H × X.H) →ₗ[ℝ] (X.H × X.H) :=
  LinearMap.prodMap LinearMap.id (actLin X g⁻¹)

lemma Lmap_apply (X : Setup K N) (g : GL (Fin N) K) (v : X.H × X.H) :
    Lmap X g v = (v.1, X.act g⁻¹ v.2) := rfl

lemma Gf_act_right_eq_Gf_Lmap (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone)
    (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β β' : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (hβ : ∀ v, β' (fun i => X.act g (v i)) = X.ρ false g *ᵥ β v) (w : TraceArgumentIndex X → X.H × X.H) :
    KernelAlternationSource X x (X.act g x') 1 α β' w = KernelAlternationSource X x x' g α β (fun j => Lmap X g (w j)) := by
  unfold KernelAlternationSource
  simp only [Lmap_apply]
  have hrows : (Matrix.of fun i j : X.ι => X.du x (X.act g x') 1 (w (jD X i)) j.1 j.2.1 j.2.2) =
      Matrix.of fun i j : X.ι => (g.val.map j.1.1 * X.du x x' g ((w (jD X i)).1, X.act g⁻¹ (w (jD X i)).2) j.1) j.2.1 j.2.2 := by
    ext i j; simp only [Matrix.of_apply, matrixDifferential_act]
  have hβ' : β' (fun i => (w (lastBlockInclusion X i)).2) = X.ρ false g *ᵥ β (fun i => X.act g⁻¹ (w (lastBlockInclusion X i)).2) := by
    rw [← hβ]; congr 1; funext i; rw [act_act_inv]
  rw [hrows, det_rows X (fun σ => g.val.map σ.1)
    (fun i σ => X.du x x' g ((w (jD X i)).1, X.act g⁻¹ (w (jD X i)).2) σ), hβ', Matrix.mulVec_mulVec,
    Q_act X g x x' hx hx', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hP : (∏ σ : X.Φ, (g.val.map σ.1).det ^ N) * (∏ σ : X.Φ, (g.val.map σ.1).det ^ (-(N : ℤ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ _ => ?_
    have hd : (g.val.map σ.1).det ≠ 0 := by
      rw [det_map]; exact (map_ne_zero σ.1).mpr (g.isUnit.map Matrix.detMonoidHom).ne_zero
    rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hd)]
  calc _ = X.dlog x (w (Sum.inl ())).1 *
        (Matrix.of fun i j : X.ι => X.du x x' g ((w (jD X i)).1, X.act g⁻¹ (w (jD X i)).2) j.1 j.2.1 j.2.2).det *
        ((α fun i => (w (jA X i)).1) ⬝ᵥ X.Q x x' g *ᵥ β fun i => X.act g⁻¹ (w (lastBlockInclusion X i)).2) *
        ((∏ σ : X.Φ, (g.val.map σ.1).det ^ N) * (∏ σ : X.Φ, (g.val.map σ.1).det ^ (-(N : ℤ)))) := by ring
    _ = _ := by rw [hP, mul_one]

def DetAct : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (g : GL (Fin N) K),
  LinearMap.det (actLin X g) = |((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N

lemma Gm_apply (X : Setup K N) (x x' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (w : TraceArgumentIndex X → X.H × X.H) : TraceTermMultilinear X x x' l α β w = KernelAlternationSource X x x' l α β w := rfl

lemma alt_apply (X : Setup K N) (x x' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (v : TraceArgumentIndex X → X.H × X.H) :
    (TraceTermMultilinear X x x' l α β).alternatization v = ∑ τ : Equiv.Perm (TraceArgumentIndex X), ((Equiv.Perm.sign τ : ℤ) : ℂ) * KernelAlternationSource X x x' l α β (fun j => v (τ j)) := by
  rw [MultilinearMap.alternatization_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, Units.smul_def, zsmul_eq_mul, Gm_apply]

set_option maxHeartbeats 800000 in
lemma ker_alt (X : Setup K N) (x x'' : X.H) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β'' : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.ker x x'' l α β'' = ((X.q'.factorial * (Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
      cexp (-∑ σ : X.Φ, (X.u x x'' l σ * l.val.map σ.1).trace) *
      ((TraceTermMultilinear X x x'' l α β'').alternatization (bJ X)) := by
  rw [alt_apply]
  unfold Setup.ker
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
  unfold KernelAlternationSource
  simp only [productSlotBasis_apply, jA, lastBlockInclusion, jD]
  ring

set_option maxHeartbeats 800000 in
theorem dens_of (hDA : DetAct) : Dens := by
  intro K _ _ N X g x x' α β β' hx hx' hβ
  rw [ker_alt, ker_alt]
  have h1 : (TraceTermMultilinear X x (X.act g x') 1 α β').alternatization (bJ X) =
      (TraceTermMultilinear X x x' g α β).alternatization (fun j => Lmap X g (bJ X j)) := by
    rw [alt_apply, alt_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Gf_act_right_eq_Gf_Lmap X g x x' hx hx' α β β' hβ]
  rw [h1, alt_det, trace_act]
  have hdinv : (g⁻¹ : GL (Fin N) K).val.det = (g.val.det)⁻¹ := by
    rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hd : g.val.det ≠ 0 := (g.isUnit.map Matrix.detMonoidHom).ne_zero
  have hni : Algebra.norm ℚ (g.val.det)⁻¹ = (Algebra.norm ℚ g.val.det)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ hd, map_one])
  have hL : LinearMap.det (Lmap X g) = (|((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N)⁻¹ := by
    unfold Lmap
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, hDA K N X g⁻¹, hdinv, hni, Rat.cast_inv, abs_inv, inv_pow]
  rw [hL]
  have hn : |((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N ≠ 0 := by
    refine pow_ne_zero _ (abs_ne_zero.mpr ?_)
    exact_mod_cast (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hd
  have hc : (((|(Algebra.norm ℚ g.val.det : ℚ)| ^ N : ℚ) : ℂ)) = ((|((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N : ℝ) : ℂ) := by
    push_cast
    rw [← Rat.cast_abs, Complex.ofReal_ratCast]
  rw [hc]
  have hn' : ((|((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Complex.ofReal_inv]
  field_simp
end ArtinGaloisProofs.ThetaIntegralUnfolding
