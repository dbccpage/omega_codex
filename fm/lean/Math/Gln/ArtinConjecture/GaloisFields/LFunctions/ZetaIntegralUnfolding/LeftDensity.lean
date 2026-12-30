import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.AbsoluteConvergence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.InvariantDensity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder Kronecker
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma det_T2 (X : Setup K N) (G : X.Φ → Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.of fun k j : X.ι => if k.1 = j.1 ∧ k.2.1 = j.2.1 then G j.1 k.2.2 j.2.2 else 0).det =
      ∏ σ, (G σ).det ^ N := by
  let e : X.ι ≃ (Fin N × Fin N) × X.Φ := Equiv.prodComm _ _
  have h : (Matrix.of fun k j : X.ι => if k.1 = j.1 ∧ k.2.1 = j.2.1 then G j.1 k.2.2 j.2.2 else 0) =
      Matrix.reindex e.symm e.symm (Matrix.blockDiagonal fun σ => (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ G σ) := by
    ext k j
    obtain ⟨σ', a', c⟩ := k
    obtain ⟨σ, a, b⟩ := j
    simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    by_cases h1 : σ' = σ
    · subst h1
      by_cases h2 : a' = a
      · subst h2; simp
      · simp [h2]
    · simp [h1]
  rw [h, Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Fintype.card_fin]

lemma det_of_mul_rows_eq_prod_det_pow_mul (X : Setup K N) (G : X.Φ → Matrix (Fin N) (Fin N) ℂ) (D : X.ι → X.Φ → Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.of fun i j : X.ι => (D i j.1 * G j.1) j.2.1 j.2.2).det =
      (∏ σ, (G σ).det ^ N) * (Matrix.of fun i j : X.ι => D i j.1 j.2.1 j.2.2).det := by
  have h : (Matrix.of fun i j : X.ι => (D i j.1 * G j.1) j.2.1 j.2.2) =
      (Matrix.of fun i j : X.ι => D i j.1 j.2.1 j.2.2) *
        (Matrix.of fun k j : X.ι => if k.1 = j.1 ∧ k.2.1 = j.2.1 then G j.1 k.2.2 j.2.2 else 0) := by
    ext i j
    obtain ⟨σ, a, b⟩ := j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    symm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single σ]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'
        simp [ha']
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro σ' _ hσ'
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hσ']
    · intro h; exact absurd (Finset.mem_univ σ) h
  rw [h, Matrix.det_mul, det_T2, mul_comm]

lemma map_inv_eq (g : GL (Fin N) K) (σ : K →+* ℂ) : (g.val.map σ)⁻¹ = (g⁻¹).val.map σ :=
  Matrix.inv_eq_left_inv (map_inv_mul g σ)

lemma map_inv_inv' (g : GL (Fin N) K) (σ : K →+* ℂ) : ((g⁻¹).val.map σ)⁻¹ = g.val.map σ :=
  Matrix.inv_eq_left_inv (map_mul_inv g σ)

lemma map_gl_mul (a b : GL (Fin N) K) (σ : K →+* ℂ) : (a * b).val.map σ = a.val.map σ * b.val.map σ := by
  rw [Units.val_mul, Matrix.map_mul]

lemma hm_act_inv (X : Setup K N) (g : GL (Fin N) K) (x : X.H) (σ : X.Φ) :
    (hm (X.act g x σ))⁻¹ = ((g⁻¹).val.map σ.1)ᴴ * (hm (x σ))⁻¹ * (g⁻¹).val.map σ.1 := by
  rw [hermitianMatrix_act_eq_congruence, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.conjTranspose_nonsing_inv, map_inv_eq]
  simp only [Matrix.mul_assoc]

lemma u1 (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) (l : GL (Fin N) K) (σ : X.Φ) :
    X.u (X.act g x) x' l σ = X.u x x' (g⁻¹ * l) σ * (g⁻¹).val.map σ.1 := by
  unfold Setup.u
  rw [hm_act_inv, map_gl_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma du1 (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) (l : GL (Fin N) K) (w : X.H × X.H) (σ : X.Φ) :
    X.du (X.act g x) x' l w σ = X.du x x' (g⁻¹ * l) (X.act g⁻¹ w.1, w.2) σ * (g⁻¹).val.map σ.1 := by
  unfold Setup.du
  rw [u1, hm_act_inv, hermitianMatrix_act_eq_congruence, map_gl_mul, Matrix.conjTranspose_mul, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

lemma tr1 (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) (l : GL (Fin N) K) :
    (∑ σ : X.Φ, (X.u (X.act g x) x' l σ * l.val.map σ.1).trace) =
      ∑ σ : X.Φ, (X.u x x' (g⁻¹ * l) σ * (g⁻¹ * l).val.map σ.1).trace := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [u1, map_gl_mul, Matrix.mul_assoc]

lemma Q1 (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) (l : GL (Fin N) K) (hx : x ∈ X.cone)
    (hx' : x' ∈ X.cone) :
    X.Q (X.act g x) x' l = (∏ σ : X.Φ, ((g⁻¹).val.map σ.1).det ^ (-(N : ℤ))) • (X.ρ false g * X.Q x x' (g⁻¹ * l)) := by
  have hg : ∀ σ : K →+* ℂ, (g.val.map σ).det ≠ 0 := fun σ => by
    rw [det_map]; exact (map_ne_zero σ).mpr (g.isUnit.map Matrix.detMonoidHom).ne_zero
  have hu : ∀ σ : X.Φ, (X.u x x' (g⁻¹ * l) σ).det ≠ 0 := fun σ => u_det_ne X x x' hx hx' _ σ
  unfold Setup.Q Setup.ρ
  simp only [Bool.false_eq_true, if_false]
  rw [Matrix.mul_smul, ten_mul_ten X _ _ hg (fun σ => ?_), smul_smul]
  · congr 1
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [u1, Matrix.det_mul, mul_zpow, mul_comm]
    · congr 1
      funext σ
      by_cases h : σ ∈ X.Φ
      · simp only [dif_pos h]
        rw [u1, Matrix.mul_inv_rev, map_inv_inv']
      · simp only [dif_neg h]
        rw [map_gl_mul, ← Matrix.mul_assoc, map_mul_inv, Matrix.one_mul]
  · by_cases h : σ ∈ X.Φ
    · simp only [dif_pos h]; exact det_ne_inv _ (hu ⟨σ, h⟩)
    · simp only [dif_neg h]
      rw [det_map]; exact (map_ne_zero σ).mpr ((g⁻¹ * l).isUnit.map Matrix.detMonoidHom).ne_zero

def InvActFstLinearMap (X : Setup K N) (g : GL (Fin N) K) : (X.H × X.H) →ₗ[ℝ] (X.H × X.H) :=
  LinearMap.prodMap (actLin X g⁻¹) LinearMap.id

lemma invActFstLinearMap_apply (X : Setup K N) (g : GL (Fin N) K) (v : X.H × X.H) :
    InvActFstLinearMap X g v = (X.act g⁻¹ v.1, v.2) := rfl

lemma trace_term_left_equivariant (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (l : GL (Fin N) K)
    (α α' : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (hα : ∀ v, α' (fun i => X.act g (v i)) = X.ρ true g *ᵥ α v) (w : TraceArgumentIndex X → X.H × X.H) :
    KernelAlternationSource X (X.act g x) x' l α' β w = KernelAlternationSource X x x' (g⁻¹ * l) α β (fun j => InvActFstLinearMap X g (w j)) := by
  show KernelAlternationSource X (X.act g x) x' l α' β w = KernelAlternationSource X x x' (g⁻¹ * l) α β (fun j => (X.act g⁻¹ (w j).1, (w j).2))
  unfold KernelAlternationSource
  beta_reduce
  have hrows : (Matrix.of fun i j : X.ι => X.du (X.act g x) x' l (w (jD X i)) j.1 j.2.1 j.2.2) =
      Matrix.of fun i j : X.ι => (X.du x x' (g⁻¹ * l) (X.act g⁻¹ (w (jD X i)).1, (w (jD X i)).2) j.1 *
        (g⁻¹).val.map j.1.1) j.2.1 j.2.2 := by
    ext i j; simp only [Matrix.of_apply, du1]
  have hα' : α' (fun i => (w (jA X i)).1) = X.ρ true g *ᵥ α (fun i => X.act g⁻¹ (w (jA X i)).1) := by
    rw [← hα]; congr 1; funext i; rw [act_act_inv]
  have hdl : X.dlog (X.act g x) (w (Sum.inl ())).1 = X.dlog x (X.act g⁻¹ (w (Sum.inl ())).1) := by
    rw [← ArtinGaloisProofs.z6quo.dlog_act X g x (X.act g⁻¹ (w (Sum.inl ())).1), act_act_inv]
  have hdr := det_of_mul_rows_eq_prod_det_pow_mul X (fun σ => (g⁻¹).val.map σ.1)
    (fun i σ => X.du x x' (g⁻¹ * l) (X.act g⁻¹ (w (jD X i)).1, (w (jD X i)).2) σ)
  rw [hrows, hdr, hα', Q1 X g x x' l hx hx', hdl, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, ArtinGaloisProofs.z6quo.rho_dot]
  have hP : (∏ σ : X.Φ, ((g⁻¹).val.map σ.1).det ^ N) * (∏ σ : X.Φ, ((g⁻¹).val.map σ.1).det ^ (-(N : ℤ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ _ => ?_
    have hd : ((g⁻¹).val.map σ.1).det ≠ 0 := by
      rw [det_map]; exact (map_ne_zero σ.1).mpr ((g⁻¹).isUnit.map Matrix.detMonoidHom).ne_zero
    rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hd)]
  calc _ = X.dlog x (X.act g⁻¹ (w (Sum.inl ())).1) *
        (Matrix.of fun i j : X.ι => X.du x x' (g⁻¹ * l) (X.act g⁻¹ (w (jD X i)).1, (w (jD X i)).2) j.1 j.2.1 j.2.2).det *
        ((α fun i => X.act g⁻¹ (w (jA X i)).1) ⬝ᵥ X.Q x x' (g⁻¹ * l) *ᵥ β fun i => (w (lastBlockInclusion X i)).2) *
        ((∏ σ : X.Φ, ((g⁻¹).val.map σ.1).det ^ N) * (∏ σ : X.Φ, ((g⁻¹).val.map σ.1).det ^ (-(N : ℤ)))) := by ring
    _ = _ := by rw [hP, mul_one]

set_option maxHeartbeats 800000 in
lemma ker_act_left (hDA : DetAct) (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone)
    (l : GL (Fin N) K) (α α' : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (hα : ∀ v, α' (fun i => X.act g (v i)) = X.ρ true g *ᵥ α v) :
    X.ker (X.act g x) x' l α' β =
      (((|((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N)⁻¹ : ℝ) : ℂ) * X.ker x x' (g⁻¹ * l) α β := by
  rw [ker_alt, ker_alt, tr1]
  have h1 : (TraceTermMultilinear X (X.act g x) x' l α' β).alternatization (bJ X) =
      (TraceTermMultilinear X x x' (g⁻¹ * l) α β).alternatization (fun j => InvActFstLinearMap X g (bJ X j)) := by
    rw [alt_apply, alt_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [trace_term_left_equivariant X g x x' hx hx' l α α' β hα]
  rw [h1, alt_det]
  have hdinv : (g⁻¹ : GL (Fin N) K).val.det = (g.val.det)⁻¹ := by
    rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hd : g.val.det ≠ 0 := (g.isUnit.map Matrix.detMonoidHom).ne_zero
  have hni : Algebra.norm ℚ (g.val.det)⁻¹ = (Algebra.norm ℚ g.val.det)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ hd, map_one])
  have hL : LinearMap.det (InvActFstLinearMap X g) = (|((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N)⁻¹ := by
    unfold InvActFstLinearMap
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one, hDA K N X g⁻¹, hdinv, hni, Rat.cast_inv, abs_inv, inv_pow]
  rw [hL]
  ring

lemma termL (hDA : DetAct) (X : Setup K N) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η' : X.ValuedDifferentialForm X.q'}
    (hη' : X.Closed true η') (η : X.ValuedDifferentialForm X.q) (s : ℂ) (g l : GL (Fin N) K) (z z'' : X.Z) (hz : z.1 ∈ X.cone)
    (hz'' : z''.1 ∈ X.cone) :
    term X φ η' η s l ((X.act g z.1, iK K N g • z.2), z'') =
      (((|((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N)⁻¹ : ℝ) : ℂ) * term X φ η' η s (g⁻¹ * l) (z, z'') := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * z.2.out)
  have e2 : (iK K N g • z.2).out = iK K N g * z.2.out * u := by rw [smul_mk, hu]
  have hgx : X.act g z.1 ∈ X.cone := ArtinGaloisProofs.z6quo.act_cone X g hz
  have hm := m_T (det_modulus_invariant_of_adelicDetProperties adelicDetProperties_holds) adelicDetProperties_holds X g z hz
  have hphi : φ (((iK K N g • z.2).out)⁻¹ * iK K N l * z''.2.out).val = φ (z.2.out⁻¹ * iK K N (g⁻¹ * l) * z''.2.out).val := by
    have e3 : ((iK K N g • z.2).out)⁻¹ * iK K N l * z''.2.out = (u : FiniteAdelicGeneralLinear₂ K N)⁻¹ * (z.2.out⁻¹ * iK K N (g⁻¹ * l) * z''.2.out) := by
      rw [e2, map_mul, map_inv]; group
    rw [e3, Units.val_mul]
    exact (hφ.2.2 _ (X.U.inv_mem u.2) _).2
  have hη'e : η' (X.act g z.1) (iK K N g • z.2).out = η' (X.act g z.1) (iK K N g * z.2.out) := by
    rw [e2]; exact hη'.lev u u.2 _ hgx _
  unfold term
  dsimp only
  rw [hphi, hη'e, ker_act_left hDA X g z.1 z''.1 hz hz'' l (η' z.1 z.2.out) _ _ (fun v => hη'.eqv g z.1 hz z.2.out v)]
  have hmm : X.m (X.act g z.1, iK K N g • z.2) = X.m z := hm
  rw [hmm]
  ring

theorem left_density_of_det_act (hDA : DetAct) : TermNormSumLeftDensity := by
  intro K _ _ N X η' η hη' hη φ hφ s g z z'' hz hz''
  rw [← ENNReal.tsum_mul_left]
  conv_rhs => rw [← (Equiv.mulLeft g⁻¹).tsum_eq]
  refine tsum_congr fun l => ?_
  rw [Equiv.coe_mulLeft, termL hDA X hφ hη' η s g l z z'' hz hz'', enorm_mul, ← mul_assoc]
  have hd : g.val.det ≠ 0 := (g.isUnit.map Matrix.detMonoidHom).ne_zero
  have hpos : 0 < |((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N := by
    refine pow_pos (abs_pos.mpr ?_) _
    exact_mod_cast (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hd
  have h1 : ‖((((|((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N)⁻¹ : ℝ) : ℂ))‖ₑ =
      ENNReal.ofReal ((|((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N)⁻¹) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  have h2 : ENNReal.ofReal (|(Algebra.norm ℚ g.val.det : ℚ)| ^ N) =
      ENNReal.ofReal (|((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ^ N) := by
    push_cast; rfl
  rw [h1, h2, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

end ArtinGaloisProofs.ThetaIntegralUnfolding
