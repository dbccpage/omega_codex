import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.Lemmas
import Gln.ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4mahler
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

abbrev toK (X : Matrix (Fin N) (Fin N) (𝓞 K)) : Matrix (Fin N) (Fin N) K := X.map (algebraMap (𝓞 K) K)

omit [NumberField K] in
lemma det_map_ringOfIntegers (X : Matrix (Fin N) (Fin N) (𝓞 K)) : (toK X).det = algebraMap (𝓞 K) K X.det :=
  (RingHom.map_det _ _).symm

def nrm (X : Matrix (Fin N) (Fin N) (𝓞 K)) : ℕ := (Algebra.norm ℤ X.det).natAbs

def inv' (m : ℕ) (X : Matrix (Fin N) (Fin N) (𝓞 K)) : Set (Fin N → 𝓞 K ⧸ Ideal.span {(m : 𝓞 K)}) :=
  Set.range fun v => fun j => Ideal.Quotient.mk _ ((v ᵥ* X) j)

lemma finite_quot {m : ℕ} (hm : m ≠ 0) : Finite (𝓞 K ⧸ Ideal.span {(m : 𝓞 K)}) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa [Ideal.span_singleton_eq_bot] using hm)

omit [NumberField K] in
lemma exists_left {m : ℕ} {X X' : Matrix (Fin N) (Fin N) (𝓞 K)} (hX : X.det ∣ (m : 𝓞 K))
    (h : inv' m X' ⊆ inv' m X) : ∃ G, X' = G * X := by
  obtain ⟨q, hq⟩ := hX
  have hZ : (q • X.adjugate) * X = (m : 𝓞 K) • (1 : Matrix _ _ _) := by
    rw [smul_mul, adjugate_mul, smul_smul, hq, mul_comm q]
  have hrow : ∀ i, ∃ u, u ᵥ* X = X' i := fun i => by
    obtain ⟨v, hv⟩ := h ⟨Pi.single i 1, rfl⟩
    have : ∀ j, ∃ w, X' i j - (v ᵥ* X) j = (m : 𝓞 K) * w := fun j => by
      have := congrFun hv j
      simp only [single_one_vecMul, row_apply] at this
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp this.symm)
    choose w hw using this
    refine ⟨v + w ᵥ* (q • X.adjugate), ?_⟩
    rw [add_vecMul, vecMul_vecMul, hZ, vecMul_smul, vecMul_one]
    funext j
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hw j]
    ring
  choose G hG using hrow
  refine ⟨Matrix.of G, ?_⟩
  ext i j
  rw [← hG i]
  rfl

lemma det_dvd_factorial {b : ℕ} {X : Matrix (Fin N) (Fin N) (𝓞 K)} (h0 : X.det ≠ 0) (h : nrm X ≤ b) :
    X.det ∣ (b.factorial : 𝓞 K) := by
  have h1 : X.det ∣ (nrm X : 𝓞 K) := by
    have := Ideal.absNorm_mem (Ideal.span {X.det})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at this
    exact this
  have h2 : 0 < nrm X := Int.natAbs_pos.mpr (by simpa [Algebra.norm_eq_zero_iff] using h0)
  exact h1.trans (Nat.cast_dvd_cast (Nat.dvd_factorial h2 h))

lemma exists_integralGL_mul_eq {b : ℕ} {X X' : Matrix (Fin N) (Fin N) (𝓞 K)} (h0 : X.det ≠ 0) (hb : nrm X ≤ b)
    (h0' : X'.det ≠ 0) (hb' : nrm X' ≤ b) (h : inv' b.factorial X' = inv' b.factorial X) :
    ∃ g, ArtinGalois.HadamardMahlerCover.IsIntegralGL g ∧ toK X' = g * toK X := by
  obtain ⟨G, hG⟩ := exists_left (det_dvd_factorial h0 hb) h.subset
  obtain ⟨G', hG'⟩ := exists_left (det_dvd_factorial h0' hb') h.symm.subset
  have hX : IsUnit (toK X).det := isUnit_iff_ne_zero.mpr (by
    rw [det_map_ringOfIntegers]
    simpa using h0)
  have e1 : toK X' = toK G * toK X := by rw [hG, toK, Matrix.map_mul]
  have e2 : toK X = toK G' * toK X' := by rw [hG', toK, Matrix.map_mul]
  have e3 : toK G' * toK G = 1 := by
    have e : (toK G' * toK G) * toK X = toK X := by rw [Matrix.mul_assoc, ← e1, ← e2]
    calc toK G' * toK G = (toK G' * toK G) * toK X * (toK X)⁻¹ := (mul_nonsing_inv_cancel_right _ _ hX).symm
      _ = 1 := by rw [e, mul_nonsing_inv _ hX]
  refine ⟨toK G, ⟨fun a c => RingOfIntegers.isIntegral_coe _, isUnit_det_of_left_inverse e3, fun a c => ?_⟩, e1⟩
  rw [inv_eq_left_inv e3]
  exact RingOfIntegers.isIntegral_coe _

def piece (L : ℝ) (X : Matrix (Fin N) (Fin N) K) : Set (InfinitePlace K → Matrix (Fin N) (Fin N) ℂ) :=
  (fun Y w => (ArtinGalois.HadamardMahlerCover.at' w X * (Y w)⁻¹) * (ArtinGalois.HadamardMahlerCover.at' w X * (Y w)⁻¹)ᴴ) ''
    ({Y : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ | ∀ w a c, ‖Y w a c‖ ≤ L} ∩
      {Y : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ | ∏ w, ‖(Y w).det‖ = ∏ w, ‖(ArtinGalois.HadamardMahlerCover.at' w X).det‖})

omit [NumberField K] in
lemma det_at' (w : InfinitePlace K) (X : Matrix (Fin N) (Fin N) K) :
    (ArtinGalois.HadamardMahlerCover.at' w X).det = w.embedding X.det := (RingHom.map_det w.embedding X).symm

lemma piece_det_ne {L : ℝ} {X : Matrix (Fin N) (Fin N) K} (hX : X.det ≠ 0)
    {Y : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ}
    (hY : Y ∈ {Y : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ | ∀ w a c, ‖Y w a c‖ ≤ L} ∩
      {Y : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ | ∏ w, ‖(Y w).det‖ = ∏ w, ‖(ArtinGalois.HadamardMahlerCover.at' w X).det‖}) (w : InfinitePlace K) : (Y w).det ≠ 0 := by
  intro h
  have h2 := hY.2
  simp only [Set.mem_ofPred_eq] at h2
  rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h, norm_zero])] at h2
  obtain ⟨v, -, hv⟩ := Finset.prod_eq_zero_iff.mp h2.symm
  simp [det_at', hX] at hv

lemma piece_compact (L : ℝ) {X : Matrix (Fin N) (Fin N) K} (hX : X.det ≠ 0) : IsCompact (piece L X) := by
  have h1 : IsCompact {Y : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ | ∀ w a c, ‖Y w a c‖ ≤ L} := by
    have := isCompact_univ_pi fun _ : InfinitePlace K => isCompact_univ_pi fun _ : Fin N =>
      isCompact_univ_pi fun _ : Fin N => isCompact_closedBall (0 : ℂ) L
    convert! this using 1
    ext Y
    exact ⟨fun h w _ a _ c _ => mem_closedBall_zero_iff.mpr (h w a c),
      fun h w a c => mem_closedBall_zero_iff.mp (h w trivial a trivial c trivial)⟩
  refine (h1.inter_right ?_).image_of_continuousOn ?_
  · exact isClosed_eq (continuous_finsetProd _ fun w _ => (continuous_apply w).matrix_det.norm) continuous_const
  · intro Y hY
    refine ContinuousAt.continuousWithinAt (continuousAt_pi.mpr fun w => ?_)
    have hi : ContinuousAt (fun Z : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ => (Z w)⁻¹) Y :=
      (continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (piece_det_ne hX hY w))).comp (continuous_apply w).continuousAt
    exact ContinuousAt.comp (g := fun Q : Matrix (Fin N) (Fin N) ℂ => (ArtinGalois.HadamardMahlerCover.at' w X * Q) * (ArtinGalois.HadamardMahlerCover.at' w X * Q)ᴴ)
      (by fun_prop) hi

lemma piece_subset (L : ℝ) {X : Matrix (Fin N) (Fin N) K} (hX : X.det ≠ 0) : piece L X ⊆ ArtinGalois.HadamardMahlerCover.X1 K N := by
  rintro _ ⟨Y, hY, rfl⟩
  refine ⟨fun w => PosDef.mul_conjTranspose_self _ ?_, ?_⟩
  · rw [vecMul_injective_iff_isUnit, isUnit_iff_isUnit_det, det_mul, det_nonsing_inv, Ring.inverse_eq_inv',
      isUnit_iff_ne_zero]
    exact mul_ne_zero (by simp [det_at', hX]) (inv_ne_zero (piece_det_ne hX hY w))
  · simp only [det_mul, det_conjTranspose, det_nonsing_inv, Ring.inverse_eq_inv']
    have key : ∀ w, (ArtinGalois.HadamardMahlerCover.at' w X).det * (Y w).det⁻¹ * star ((ArtinGalois.HadamardMahlerCover.at' w X).det * (Y w).det⁻¹)
        = (((‖(ArtinGalois.HadamardMahlerCover.at' w X).det‖ / ‖(Y w).det‖) ^ 2 : ℝ) : ℂ) := fun w => by
      rw [Complex.star_def, Complex.mul_conj', norm_mul, norm_inv, ← div_eq_mul_inv]
      push_cast
      rfl
    simp only [key]
    rw [← Complex.ofReal_prod, Finset.prod_pow, Finset.prod_div_distrib, hY.2, div_self, one_pow,
      Complex.ofReal_one]
    exact Finset.prod_ne_zero_iff.mpr fun w _ => by simp [det_at', hX]

theorem mahler [IsTotallyComplex K] (c : ℝ) (hc : 0 < c) :
  ∃ C : Set (InfinitePlace K → Matrix (Fin N) (Fin N) ℂ), IsCompact C ∧ C ⊆ ArtinGalois.HadamardMahlerCover.X1 K N ∧
    ∀ h ∈ ArtinGalois.HadamardMahlerCover.X1 K N, (∀ x : Fin N → K, ArtinGalois.HadamardMahlerCover.Int x → x ≠ 0 → c ≤ ArtinGalois.HadamardMahlerCover.len h x) →
      ∃ g, ArtinGalois.HadamardMahlerCover.IsIntegralGL g ∧ ArtinGalois.HadamardMahlerCover.act g h ∈ C := by
  classical
  obtain ⟨L, hL⟩ := short_vector (K := K) (N := N) c hc
  set b : ℕ := ⌈((∏ _w : InfinitePlace K, (N.factorial : ℝ) * L ^ N)) ^ 2⌉₊
  let Good := {X : Matrix (Fin N) (Fin N) (𝓞 K) // X.det ≠ 0 ∧ nrm X ≤ b}
  let f : Good → Set (Fin N → 𝓞 K ⧸ Ideal.span {(b.factorial : 𝓞 K)}) := fun X => inv' b.factorial X.1
  have := finite_quot (K := K) b.factorial_ne_zero
  have hne : ∀ X : Good, (toK X.1).det ≠ 0 := fun X => by
    rw [det_map_ringOfIntegers]
    simpa using X.2.1
  refine ⟨⋃ s : Set.range f, piece L (toK (Set.rangeSplitting f s).1),
    isCompact_iUnion fun s => piece_compact L (hne _),
    Set.iUnion_subset fun s => piece_subset L (hne _), fun h hh hmin => ?_⟩
  obtain ⟨B, hB, hBu, hBd⟩ := exists_factors hh
  set G : Set (Fin N → K) := {x | ArtinGalois.HadamardMahlerCover.Int x ∧ ∀ w i, ‖(B w *ᵥ emb w x) i‖ ≤ L}
  have hspan : Submodule.span K G = ⊤ := by
    by_contra hne'
    obtain ⟨φ, hφ, hφG⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne') inferInstance
    set a : Fin N → K := fun i => φ (Pi.single i 1) with ha
    have hφa : ∀ x, φ x = a ⬝ᵥ x := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [ha, dotProduct, mul_comm]
    obtain ⟨x, hx, hax, hxL⟩ := hL B hBu hBd (fun x hx hx0 => len_eq hB x ▸ hmin x hx hx0) a (fun h0 =>
      hφ (LinearMap.ext fun x => by rw [hφa, h0, zero_dotProduct]; rfl))
    apply hax
    rw [← hφa]
    have : φ x ∈ (Submodule.span K G).map φ := Submodule.mem_map_of_mem (Submodule.subset_span ⟨hx, hxL⟩)
    rw [hφG] at this
    exact (Submodule.mem_bot K).mp this
  obtain ⟨t, htG, ht, hli⟩ := exists_linearIndependent K G
  rw [hspan] at ht
  let bt := Module.Basis.mk hli (by rw [Subtype.range_coe, ht])
  let e : t ≃ Fin N := bt.indexEquiv (Pi.basisFun K (Fin N))
  have hG : ∀ i, (e.symm i).1 ∈ G := fun i => htG (e.symm i).2
  let X₀ : Matrix (Fin N) (Fin N) (𝓞 K) := Matrix.of fun a i => ⟨(e.symm i).1 a, (hG i).1 a⟩
  have hX₀ : toK X₀ = Matrix.of fun a i => (e.symm i).1 a := rfl
  have hu : IsUnit (toK X₀) := by
    rw [← linearIndependent_cols_iff_isUnit, hX₀]
    exact hli.comp e.symm e.symm.injective
  have hd0 : (toK X₀).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hdet : (toK X₀).det = algebraMap (𝓞 K) K X₀.det := det_map_ringOfIntegers X₀
  set Y : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ := fun w => B w * ArtinGalois.HadamardMahlerCover.at' w (toK X₀) with hY
  have hYL : ∀ w a i, ‖Y w a i‖ ≤ L := fun w a i => (hG i).2 w a
  have hYd : ∏ w, ‖(Y w).det‖ = ∏ w, ‖(ArtinGalois.HadamardMahlerCover.at' w (toK X₀)).det‖ := by
    simp only [hY, det_mul, norm_mul, Finset.prod_mul_distrib, hBd, one_mul]
  have hb : nrm X₀ ≤ b := by
    refine Nat.cast_le.mp (le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (Finset.prod_nonneg fun w _ => norm_nonneg _)
      (Finset.prod_le_prod₀ (fun w _ => norm_nonneg ((Y w).det)) fun w _ => ?_) 2).trans (Nat.le_ceil _)))
    · have hn : (Algebra.norm ℚ (toK X₀).det) = (Algebra.norm ℤ X₀.det : ℚ) := by
        rw [hdet, Algebra.coe_norm_int]
      have := InfinitePlace.prod_eq_abs_norm (toK X₀).det
      simp only [InfinitePlace.mult, InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex _),
        if_false] at this
      rw [Finset.prod_pow] at this
      rw [hYd]
      simp only [det_at', InfinitePlace.norm_embedding_eq]
      rw [this, hn, nrm, ← Int.cast_abs, Nat.cast_natAbs]
      push_cast
      rfl
    · have := det_le (abv := NormedField.toAbsoluteValue ℂ) (hYL w)
      rw [Fintype.card_fin, nsmul_eq_mul] at this
      exact this
  let X : Good := ⟨X₀, fun h0 => hd0 (by rw [hdet, h0, map_zero]), hb⟩
  obtain ⟨g, hg, hgX⟩ := exists_integralGL_mul_eq X.2.1 X.2.2 (Set.rangeSplitting f ⟨f X, X, rfl⟩).2.1
    (Set.rangeSplitting f ⟨f X, X, rfl⟩).2.2 (Set.apply_rangeSplitting f ⟨f X, X, rfl⟩)
  refine ⟨g, hg, Set.mem_iUnion.mpr ⟨⟨f X, X, rfl⟩, Y, ⟨hYL, ?_⟩, ?_⟩⟩
  · change _ = _
    have hgd : ∏ w, ‖(ArtinGalois.HadamardMahlerCover.at' w g).det‖ = 1 := by
      have hint : ∀ (M : Matrix (Fin N) (Fin N) K), (∀ a c, IsIntegral ℤ (M a c)) → IsIntegral ℤ M.det :=
        fun M hM => IsIntegral.det hM
      let u : 𝓞 K := ⟨g.det, hint g hg.1⟩
      have hu : IsUnit u := IsUnit.of_mul_eq_one (⟨(g⁻¹).det, hint _ hg.2.2⟩ : 𝓞 K) (Subtype.ext (by
        change g.det * (g⁻¹).det = 1
        rw [← det_mul, mul_nonsing_inv _ hg.2.1, det_one]))
      have := InfinitePlace.prod_eq_abs_norm g.det
      rw [show g.det = (u : K) from rfl, ← RingOfIntegers.coe_norm, (isUnit_iff_norm.mp hu),
        Rat.cast_one] at this
      simp only [InfinitePlace.mult, InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex _),
        if_false] at this
      rw [Finset.prod_pow] at this
      simp only [det_at', InfinitePlace.norm_embedding_eq]
      exact (pow_eq_one_iff_of_nonneg (Finset.prod_nonneg fun w _ => apply_nonneg _ _) two_ne_zero).mp this
    rw [hYd, hgX]
    simp only [det_at', det_mul, map_mul, norm_mul, Finset.prod_mul_distrib] at hgd ⊢
    rw [hgd, one_mul]
  · funext w
    have hXu : IsUnit (ArtinGalois.HadamardMahlerCover.at' w (toK X₀)).det := by
      rw [det_at']
      exact isUnit_iff_ne_zero.mpr (by simpa using hd0)
    have e1 : ArtinGalois.HadamardMahlerCover.at' w (toK (Set.rangeSplitting f ⟨f X, X, rfl⟩).1) * (Y w)⁻¹
        = ArtinGalois.HadamardMahlerCover.at' w g * (B w)⁻¹ := by
      rw [hgX, hY]
      simp only [ArtinGalois.HadamardMahlerCover.at', Matrix.map_mul, Matrix.mul_inv_rev]
      change _ * ((toK X₀).map _) * (((toK X₀).map _)⁻¹ * _) = _
      rw [Matrix.mul_assoc]
      exact congrArg _ (mul_nonsing_inv_cancel_left _ _ hXu)
    have e2 : h w = (B w)⁻¹ * ((B w)⁻¹)ᴴ := by
      rw [← nonsing_inv_nonsing_inv (h w) ((isUnit_iff_isUnit_det _).mp (hh.1 w).isUnit), hB w, Matrix.mul_inv_rev,
        conjTranspose_nonsing_inv]
    change (_ * _) * (_ * _)ᴴ = _
    rw [e1, ArtinGalois.HadamardMahlerCover.act, e2, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

end ArtinGaloisProofs.z4mahler

namespace ArtinGalois.HadamardMahlerCover

theorem mahlerX_holds : MahlerX := fun _ _ _ _ _ c hc => ArtinGaloisProofs.z4mahler.mahler c hc

end ArtinGalois.HadamardMahlerCover
