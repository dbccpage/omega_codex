import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.FineChainCapProduct
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.LatticeLengthInvariance
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.InfinitePlaceTuples
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
set_option autoImplicit false
open NumberField Matrix ArtinGalois.Z IsDedekindDomain
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.FineMeshShortVectors
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem denom_inv (a : FiniteAdelicGeneralLinear₂ K N) : ∃ n : ℕ, n ≠ 0 ∧ ∀ v : Fin N → K, Setup.InLat a v →
    ∀ i, IsIntegral ℤ ((n : K) * v i) := by
  choose n hn0 hn using fun p : Fin N × Fin N => ArtinGaloisProofs.z4trunc.denom1 (a.val p.1 p.2)
  refine ⟨∏ p, n p, Finset.prod_ne_zero_iff.2 fun p _ => hn0 p, fun v hv i => ?_⟩
  have hw : ∀ w : RamanujanSelberg.Pl K, ‖algebraMap K (w.adicCompletion K) (((∏ p, n p : ℕ) : K) * v i)‖ ≤ 1 := by
    intro w
    have e : (fun j => algebraMap K (w.adicCompletion K) (((∏ p, n p : ℕ) : K) * v j)) =
        (((∏ p, n p : ℕ) : w.adicCompletion K) • (cpt w a).val) *ᵥ
          (((cpt w a)⁻¹).val *ᵥ fun j => algebraMap K (w.adicCompletion K) (v j)) := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
      funext j; simp
    rw [show algebraMap K (w.adicCompletion K) (((∏ p, n p : ℕ) : K) * v i) = _ from congrFun e i]
    refine ArtinGaloisProofs.z4trunc.mulVec_int (fun i j => ?_) (hv w) i
    show ‖((∏ p, n p : ℕ) : w.adicCompletion K) * (a.val i j) w‖ ≤ 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (i, j)), Nat.cast_mul,
      mul_comm ((n (i, j) : ℕ) : w.adicCompletion K), mul_assoc, norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) (hn (i, j) w)
    simpa using ArtinGaloisProofs.z4trunc.norm_int_alg w (isIntegral_algebraMap (R := ℤ) (A := K)
      (x := ((∏ p ∈ Finset.univ.erase (i, j), n p : ℕ) : ℤ)))
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K
    (((∏ p, n p : ℕ) : K) * v i) fun w => by
      have h := (SymplecticTransfer.mem_int_iff _).2 (hw w)
      rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h
      rwa [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w]
  rw [← hr]
  exact r.2

theorem one_le_emb (X : Setup K N) {x : K} (hx : IsIntegral ℤ x) (h0 : x ≠ 0) : ∃ σ : X.Φ, 1 ≤ ‖σ.1 x‖ := by
  by_contra h
  push Not at h
  have hne : Nonempty X.Φ := Fintype.card_pos_iff.1 (ArtinGaloisProofs.z4trunc.card_pos X)
  have h1 : (∏ σ : X.Φ, ‖σ.1 x‖ ^ 2 : ℝ) < ∏ _σ : X.Φ, 1 :=
    Finset.prod_lt_prod_of_nonempty₀ (fun σ _ => pow_pos (norm_pos_iff.2 (by simpa using h0)) 2)
      (fun σ _ => pow_lt_one₀ (norm_nonneg _) (h σ) (by norm_num)) Finset.univ_nonempty
  rw [ArtinGaloisProofs.z6quo.prod_Phi, Finset.prod_const_one] at h1
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y : K) = x := ⟨⟨x, hx⟩, rfl⟩
  have h3 : Algebra.norm ℤ y ≠ 0 :=
    Algebra.norm_ne_zero_iff.2 fun e => h0 (by rw [e]; simp)
  have h2 : (1 : ℚ) ≤ |Algebra.norm ℚ (y : K)| := by
    rw [← Algebra.coe_norm_int, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h3
  have h4 : ((1 : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ (y : K)| : ℚ) : ℝ) := Rat.cast_le.2 h2
  rw [Rat.cast_one] at h4
  exact absurd h1 (not_lt.2 h4)

theorem inv_lower (X : Setup K N) {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (σ : X.Φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C, ∀ v : Fin N → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (hm (x σ))⁻¹ *ᵥ v).re := by
  have hu : Continuous (un (N := N)) := continuous_pi fun a => continuous_pi fun b =>
    (Complex.continuous_re.comp (continuous_id.matrix_elem a b)).add
      (Complex.continuous_im.comp (continuous_id.matrix_elem a b))
  have hf : ContinuousOn (fun x : X.H => un (hm (x σ))⁻¹) C := fun x hx => by
    refine ((hu.continuousAt.comp ?_).continuousWithinAt)
    refine (continuousAt_matrix_inv _ ?_).comp (ArtinGaloisProofs.StabilizerFiniteness.hm_continuous₂.comp (continuous_apply σ)).continuousAt
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hCc hx σ).det_pos.ne'
  have hi : ∀ x ∈ C, hm (un (hm (x σ))⁻¹) = (hm (x σ))⁻¹ := fun x hx =>
    ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_realCoords_eq (hCc hx σ).inv.1
  obtain ⟨c, c0, hc⟩ := ArtinGaloisProofs.StabilizerFiniteness.lower (hC.image_of_continuousOn hf)
    (by rintro _ ⟨x, hx, rfl⟩; rw [hi x hx]; exact (hCc hx σ).inv)
  refine ⟨c, c0, fun x hx v => ?_⟩
  have h := hc _ ⟨x, hx, rfl⟩ v
  rwa [hi x hx] at h

theorem detProduct_pos_on_cone (X : Setup K N) {x : X.H} (hx : x ∈ X.cone) : 0 < X.detProduct₂ x :=
  Finset.prod_pos fun σ _ => (Complex.pos_iff.1 (hx σ).det_pos).1

theorem m_out (X : Setup K N) (x : X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : X.m (x, q) = X.detProduct₂ x * Setup.adet q.out := rfl

theorem scaleFreeLength_lower (X : Setup K N) {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ∀ v : Fin N → K, v ≠ 0 → Setup.InLat q.out v → ε ≤ X.scaleFreeLength (x, q) v := by
  obtain ⟨n, hn0, hn⟩ := denom_inv q.out
  choose c c0 hc using inv_lower X hC hCc
  have hne : Nonempty X.Φ := Fintype.card_pos_iff.1 (ArtinGaloisProofs.z4trunc.card_pos X)
  set d := Finset.univ.inf' Finset.univ_nonempty c
  have d0 : 0 < d := (Finset.lt_inf'_iff _).2 fun σ _ => c0 σ
  have hd : Continuous X.detProduct₂ := continuous_finsetProd _ fun σ _ =>
    Complex.continuous_re.comp (ArtinGaloisProofs.StabilizerFiniteness.hm_continuous₂.comp (continuous_apply σ)).matrix_det
  have ha : 0 < Setup.adet q.out := ArtinGaloisProofs.z6quo.adelicDet_pos₃ q.out
  have hp : ContinuousOn (fun x => X.m (x, q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ))) C :=
    ((hd.mul continuous_const).continuousOn).rpow_const fun x hx => Or.inl (mul_pos (detProduct_pos_on_cone X (hCc hx)) ha).ne'
  obtain ⟨μ, μ0, hμ⟩ := hC.exists_forall_le' hp (a := 0)
    fun x hx => Real.rpow_pos_of_pos (mul_pos (detProduct_pos_on_cone X (hCc hx)) ha) _
  refine ⟨d / (n : ℝ) ^ 2 * μ, by positivity, fun x hx v hv hl => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨σ, hσ⟩ := one_le_emb X (hn v hl i) (mul_ne_zero (Nat.cast_ne_zero.2 hn0) hi)
  have hterm : ∀ τ : X.Φ, 0 ≤ (star (fun j => τ.1 ((n : K) * v j)) ⬝ᵥ ((hm (x τ))⁻¹ *ᵥ fun j => τ.1 ((n : K) * v j))).re :=
    fun τ => le_trans (mul_nonneg (c0 τ).le (sq_nonneg _)) (hc τ x hx _)
  have h1 : d ≤ X.columnLength x (fun j => (n : K) * v j) := by
    refine le_trans ?_ (Finset.single_le_sum (fun τ _ => hterm τ) (Finset.mem_univ σ))
    refine le_trans ?_ (hc σ x hx _)
    calc d ≤ c σ * 1 := by rw [mul_one]; exact Finset.inf'_le _ (Finset.mem_univ σ)
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ (hσ.trans (norm_le_pi_norm (fun j => σ.1 ((n : K) * v j)) i))) (c0 σ).le
  rw [ArtinGaloisProofs.z4trunc.vector_length_natCast_mul, mul_comm] at h1
  exact mul_le_mul ((div_le_iff₀ (by positivity)).2 h1) (hμ x hx) μ0.le
    (nonneg_of_mul_nonneg_left (d0.le.trans h1) (by positivity))

theorem scaleFreeLength_smul₂ (X : Setup K N) {x : X.H} (hx : x ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {r : ℝ} (hr : 0 < r)
    (v : Fin N → K) : X.scaleFreeLength (r • x, q) v = X.scaleFreeLength (x, q) v := by
  have hh : ∀ σ : X.Φ, hm ((r • x) σ) = (r : ℂ) • hm (x σ) := fun σ => ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅ r (x σ)
  have hv : X.columnLength (r • x) v = r⁻¹ * X.columnLength x v := by
    rw [Setup.columnLength, Setup.columnLength, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hu : IsUnit (hm (x σ)).det := isUnit_iff_ne_zero.2 (hx σ).det_pos.ne'
    have e : (hm ((r • x) σ))⁻¹ = ((r⁻¹ : ℝ) : ℂ) • (hm (x σ))⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [hh, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.nonsing_inv_mul _ hu, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
    rw [e, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hm' : X.m (r • x, q) = r ^ (N * Fintype.card X.Φ) * X.m (x, q) := by
    rw [m_out, m_out, ← mul_assoc]
    congr 1
    rw [Setup.detProduct₂, Setup.detProduct₂, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [hh, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hne : N * Fintype.card X.Φ ≠ 0 := (Nat.mul_pos X.pos (ArtinGaloisProofs.z4trunc.card_pos X)).ne'
  have hm0 : 0 ≤ X.m (x, q) := (mul_pos (detProduct_pos_on_cone X hx) (ArtinGaloisProofs.z6quo.adelicDet_pos₃ q.out)).le
  rw [Setup.scaleFreeLength, Setup.scaleFreeLength, hv, hm', Real.mul_rpow (by positivity) hm0, one_div, ← Nat.cast_mul,
    Real.pow_rpow_inv_natCast hr.le hne]
  field_simp

theorem short_back (X : Setup K N) (hS : X.Std) {c : ℝ} (g : GL (Fin N) K) {x : X.H} (hx : x ∈ X.cone)
    (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {r : ℝ} (hr : 0 < r) (h : X.Short c (r • X.act g x, iK K N g • q)) : X.Short c (x, q) := by
  obtain ⟨v, hv, hl, hlt⟩ := h
  rw [scaleFreeLength_smul₂ X (ArtinGaloisProofs.z6quo.act_cone X g hx) _ hr] at hlt
  have hgv : g.val *ᵥ ((g⁻¹).val *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  refine ⟨(g⁻¹).val *ᵥ v, fun e => hv (by rw [← hgv, e, Matrix.mulVec_zero]), ?_, ?_⟩
  · obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * q.out)
    have e0 : iK K N g • q = ((iK K N g * q.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have h' : Setup.InLat (iK K N g • q).out v := hl
    rw [e0, hu] at h'
    have h2 := ArtinGaloisProofs.z4trunc.inLattice_global_mul_mulVec g⁻¹ (ArtinGaloisProofs.z4trunc.inLat_mul hS (inv_mem u.2) h')
    rwa [mul_inv_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h2
  · have e : X.scaleFreeLength (X.act g x, iK K N g • q) v = X.scaleFreeLength (x, q) ((g⁻¹).val *ᵥ v) := by
      conv_lhs => rw [← hgv]
      show X.columnLength (X.act g x) _ * X.m (ArtinGaloisProofs.z6quo.T X g (x, q)) ^ _ = _
      rw [ArtinGaloisProofs.z4trunc.vector_length_act_mulVec, ArtinGaloisProofs.z6quo.m_T]
      rfl
    rwa [← e]

theorem vanish (X : Setup K N) (hS : X.Std) {n : ℕ} (ϑ : X.ValuedDifferentialForm n) (h : X.Closed false ϑ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, c ≤ ε → ∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → ϑ x a = 0 := by
  obtain ⟨C, A, hC, hCc, hA⟩ := h.cpt
  choose e e0 he using fun a : FiniteAdelicGeneralLinear₂ K N => scaleFreeLength_lower X hC hCc (QuotientGroup.mk a)
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ A, ε ≤ e a := by
    by_cases hA0 : A.Nonempty
    · exact ⟨A.inf' hA0 e, (Finset.lt_inf'_iff _).2 fun a _ => e0 a, fun a ha => Finset.inf'_le _ ha⟩
    · exact ⟨1, one_pos, fun a ha => absurd ⟨a, ha⟩ hA0⟩
  refine ⟨ε, ε0, fun c hc x hx a hs => ?_⟩
  by_contra hne
  obtain ⟨g, r, hr, x₀, hx₀, a₀, ha₀, u, hu, rfl, rfl⟩ := hA x hx a hne
  rw [QuotientGroup.mk_mul_of_mem _ hu] at hs
  obtain ⟨v, hv, hl, hlt⟩ := short_back X hS g (hCc hx₀) (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) hr hs
  linarith [he a₀ x₀ hx₀ v hv hl, hε a₀ ha₀]

end ArtinGaloisProofs.FineMeshShortVectors

theorem ArtinGalois.FineFundamentalChainCap.fineFundJ_holds : ArtinGalois.FineFundamentalChainCap.FineFundJ := by
  unfold ArtinGalois.FineFundamentalChainCap.FineFundJ
  intro hG hC hO hT hR hU
  unfold ArtinGalois.FineFundamentalChainCap.FineFund
  intro K _ _ N X o ϑ hS hϑ c hc
  obtain ⟨c₀, hc0, H⟩ := hG hT K N X o hS
  obtain ⟨ε, ε0, hv⟩ := ArtinGaloisProofs.FineMeshShortVectors.vanish X hS ϑ hϑ
  set c₁ := min c (min (c₀ / 2) ε)
  have h1 : 0 < c₁ := lt_min hc (lt_min (by linarith) ε0)
  have h1c : c₁ < c₀ := by have := (min_le_right c (min (c₀ / 2) ε)).trans (min_le_left _ _); linarith
  obtain ⟨T, R, hd⟩ := H c₁ h1 h1c
  obtain ⟨ch, hsub, hs, hf, hcov⟩ := hC hO K N X o c₁ T R hS h1 hd
  refine ⟨c₁, ch, h1, min_le_left _ _, ⟨hs, hR K N X c₁ ch hf, hU K N X o c₁ ch hS h1 hs hcov⟩, fun σ hσ => ?_,
    hv c₁ ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨-, hRT, -, -, -, -, hsm, -⟩ := hd
  exact hsm σ (hRT (hsub hσ))
