import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.Jacobian
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K IsDedekindDomain
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def fw (w : RamanujanSelberg.Pl K) : FiniteAdelicGeneralLinear₂ K N →* ℝ where
  toFun a := ‖(cpt w a).val.det‖
  map_one' := by simp
  map_mul' a b := by simp [Units.val_mul, det_mul]

def finiteAdeleEvalHom (w : RamanujanSelberg.Pl K) : FiniteAdeles₈ K →+* w.adicCompletion K where
  toFun x := x w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma localNormDet_apply (w : RamanujanSelberg.Pl K) (a : FiniteAdelicGeneralLinear₂ K N) : fw w a = ‖(a.val.det : FiniteAdeles₈ K) w‖ := by
  show ‖(cpt w a).val.det‖ = _
  have e : (cpt w a).val = (finiteAdeleEvalHom w).mapMatrix a.val := rfl
  rw [e, ← RingHom.map_det]
  rfl

lemma localNormDet_pos (w : RamanujanSelberg.Pl K) (a : FiniteAdelicGeneralLinear₂ K N) : 0 < fw w a := by
  show 0 < ‖(cpt w a).val.det‖
  refine norm_pos_iff.mpr ?_
  rw [← Matrix.GeneralLinearGroup.val_det_apply]
  exact Units.ne_zero _

lemma localNormDet_inv (w : RamanujanSelberg.Pl K) (a : FiniteAdelicGeneralLinear₂ K N) : fw w a⁻¹ = (fw w a)⁻¹ := by
  have h := congrArg (fw w) (inv_mul_cancel a)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_left h

lemma continuous_fw₃ (w : RamanujanSelberg.Pl K) : Continuous (fun a : FiniteAdelicGeneralLinear₂ K N => fw w a) := by
  simp only [localNormDet_apply]
  have h1 : Continuous fun a : FiniteAdelicGeneralLinear₂ K N => (a.val.det : FiniteAdeles₈ K) := Units.continuous_val.matrix_det
  have h2 : Continuous fun x : FiniteAdeles₈ K => x w := RestrictedProduct.continuous_eval w
  exact continuous_norm.comp (h2.comp h1)

lemma fw_eq_one_of_mem (X : Setup K N) (w : RamanujanSelberg.Pl K) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) : fw w u = 1 := by
  obtain ⟨C, hC⟩ := (X.cptU.image (continuous_fw₃ w)).bddAbove
  have hb : ∀ v ∈ X.U, ∀ n : ℕ, fw w v ^ n ≤ C := fun v hv n =>
    hC ⟨v ^ n, X.U.pow_mem hv n, by simp⟩
  have key : ∀ v ∈ X.U, fw w v ≤ 1 := fun v hv => by
    by_contra h
    push_neg at h
    obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt h).eventually_gt_atTop C |>.exists
    exact absurd hn (not_lt.2 (hb v hv n))
  have h1 := key u hu
  have h2 := key u⁻¹ (X.U.inv_mem hu)
  rw [localNormDet_inv] at h2
  have hp := localNormDet_pos w u
  have : 1 ≤ fw w u := by
    by_contra h; push_neg at h
    have := one_lt_inv_iff₀.mpr ⟨hp, h⟩
    linarith
  linarith

lemma finite_mulSupport_fw (a : FiniteAdelicGeneralLinear₂ K N) : (Function.mulSupport fun w : RamanujanSelberg.Pl K => fw w a).Finite := by
  set d : FiniteAdeles₈ K := a.val.det
  set d' : FiniteAdeles₈ K := (a⁻¹).val.det
  have hdd : ∀ w : RamanujanSelberg.Pl K, d w * d' w = 1 := fun w => by
    have : d * d' = 1 := by
      simp only [d, d', ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
    have h := congrArg (fun x : FiniteAdeles₈ K => x w) this
    exact h
  have hf := d.2.and d'.2
  refine (Filter.eventually_cofinite.mp hf).subset fun w hw => ?_
  intro h
  apply hw
  show fw w a = 1
  rw [localNormDet_apply]
  have n1 : ‖d w‖ ≤ 1 := (Valued.toNormedField.norm_le_one_iff).mpr h.1
  have n2 : ‖d' w‖ ≤ 1 := (Valued.toNormedField.norm_le_one_iff).mpr h.2
  have n3 : ‖d w‖ * ‖d' w‖ = 1 := by rw [← norm_mul, hdd, norm_one]
  nlinarith [norm_nonneg (d w), norm_nonneg (d' w)]

lemma pf {y : K} (hy : y ≠ 0) : ∏ᶠ w : RamanujanSelberg.Pl K, ‖(y : w.adicCompletion K)‖ = |(Algebra.norm ℚ y : ℝ)|⁻¹ := by
  have h := FinitePlace.prod_eq_inv_abs_norm hy
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at h
  simpa [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.embedding_apply] using h

lemma fw_iK_eq_norm_det (w : RamanujanSelberg.Pl K) (g : GL (Fin N) K) : fw w (iK K N g) = ‖(g.val.det : w.adicCompletion K)‖ := by
  rw [localNormDet_apply, show (iK K N g).val.det = algebraMap K (FiniteAdeles₈ K) g.val.det from
    (RingHom.map_det (algebraMap K (FiniteAdeles₈ K)) g.val).symm]
  rfl

end ArtinGaloisProofs.ThetaIntegralHolomorphy

namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma normPhi (y : K) : ∏ σ : X.Φ, ‖σ.1 y‖ ^ 2 = |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  have h1 : ((Algebra.norm ℚ y : ℚ) : ℂ) = ∏ σ : K →+* ℂ, σ y := by
    have h := Algebra.norm_eq_prod_embeddings ℚ ℂ y
    rw [← Equiv.prod_comp (RingHom.equivRatAlgHom K ℂ)] at h
    simpa using h
  have h2 : ∏ σ : K →+* ℂ, σ y = (∏ σ ∈ X.Φ, σ y) * ∏ σ ∈ X.Φ, starRingEnd ℂ (σ y) := by
    rw [← Finset.prod_mul_prod_compl X.Φ]
    congr 1
    symm
    refine Finset.prod_nbij' (fun σ => (starRingEnd ℂ).comp σ) (fun σ => (starRingEnd ℂ).comp σ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simpa using (X.typ σ).1 hσ
    · intro σ hσ
      have := X.typ ((starRingEnd ℂ).comp σ)
      have e : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ := RingHom.ext fun t => by simp
      rw [e] at this
      exact this.2 (by simpa using hσ)
    · intro σ _; exact RingHom.ext fun t => by simp
    · intro σ _; exact RingHom.ext fun t => by simp
    · intro σ _; rfl
  have h3 : ‖((Algebra.norm ℚ y : ℚ) : ℂ)‖ = |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [← h3, h1, h2, norm_mul, norm_prod, norm_prod, ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort X.Φ]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [Complex.norm_conj, sq]

lemma coneDeterminant_act (g : GL (Fin N) K) (x : X.H) :
    X.detProduct₂ (X.act g x) = (∏ σ : X.Φ, ‖σ.1 g.val.det‖ ^ 2) * X.detProduct₂ x := by
  simp only [Setup.detProduct₂, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [hermitianMatrix_act_eq₂, det_mul, det_mul, det_conjTranspose]
  have e : (g.val.map σ.1).det = σ.1 g.val.det := (RingHom.map_det σ.1 g.val).symm
  rw [e, mul_comm (σ.1 g.val.det) _, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.re_mul_ofReal]
  push_cast
  ring

lemma adet_iK_smul_out (g : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    Setup.adet (iK K N g • q).out = |((Algebra.norm ℚ g.val.det : ℚ) : ℝ)|⁻¹ * Setup.adet q.out := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * q.out)
  have hq : iK K N g • q = (QuotientGroup.mk (iK K N g * q.out) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [hq, hu]
  show ∏ᶠ w, fw w (iK K N g * q.out * (u : FiniteAdelicGeneralLinear₂ K N)) = _ * ∏ᶠ w, fw w q.out
  simp only [map_mul, fw_eq_one_of_mem X _ u.2, mul_one]
  rw [finprod_mul_distrib (finite_mulSupport_fw _) (finite_mulSupport_fw _)]
  congr 1
  simp only [fw_iK_eq_norm_det]
  have hd : g.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero
  rw [pf hd]

lemma m_mv (g : GL (Fin N) K) (z : X.Z) : X.m (mv X g z) = X.m z := by
  simp only [Setup.m, mv, coneDeterminant_act, adet_iK_smul_out, normPhi]
  have hd : g.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero
  have hn : |((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ≠ 0 := by
    rw [abs_ne_zero, Rat.cast_ne_zero]
    exact (Algebra.norm_ne_zero_iff).mpr hd
  field_simp

end ArtinGaloisProofs.ThetaIntegralHolomorphy
