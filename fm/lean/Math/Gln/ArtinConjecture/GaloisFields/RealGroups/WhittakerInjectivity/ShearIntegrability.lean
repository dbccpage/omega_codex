import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.PositivityInjectivity
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5_l2i

theorem shear {ι : Type} [Fintype ι] (rk : ι → ℕ) (P : (ι → ℝ) → ι → ℝ) (hP : Continuous P)
    (hdep : ∀ (p : ι) (b b' : ι → ℝ), (∀ q, rk q < rk p → b q = b' q) → P b p = P b' p) :
    MeasurePreserving (fun b : ι → ℝ => b + P b) := by
  classical
  have step : ∀ d : ℕ, MeasurePreserving
      (fun b : ι → ℝ => fun p => if rk p = d then b p + P b p else b p) := by
    intro d
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun p => rk p ≠ d)
    have he : MeasurePreserving e := volume_preserving_piEquivPiSubtypeProd _ _
    let z : ({p : ι // rk p ≠ d} → ℝ) → ι → ℝ := fun y p => if h : rk p ≠ d then y ⟨p, h⟩ else 0
    let g : ({p : ι // rk p ≠ d} → ℝ) → ({p : ι // ¬ rk p ≠ d} → ℝ) := fun y p => P (z y) p.1
    have hz : Continuous z := by
      refine continuous_pi fun p => ?_
      by_cases h : rk p ≠ d
      · simp only [z, dif_pos h]; exact continuous_apply _
      · simp only [z, dif_neg h]; exact continuous_const
    have hg : Continuous g := continuous_pi fun p => (continuous_apply p.1).comp (hP.comp hz)
    have hk : MeasurePreserving
        (fun w : ({p : ι // rk p ≠ d} → ℝ) × ({p : ι // ¬ rk p ≠ d} → ℝ) => (w.1, w.2 + g w.1))
        (volume.prod volume) (volume.prod volume) := by
      refine (MeasurePreserving.id volume).skew_product (g := fun y x => x + g y) ?_ ?_
      · exact measurable_snd.add (hg.measurable.comp measurable_fst)
      · exact Filter.Eventually.of_forall fun y => (measurePreserving_add_right volume (g y)).map_eq
    have := (he.symm e).comp (hk.comp he)
    refine Eq.subst (motive := fun f => MeasurePreserving f volume volume) (funext fun b => funext fun p => ?_) this
    by_cases h : rk p = d
    · have h2 : P (fun q => if hq : rk q ≠ d then b q else 0) p = P b p :=
        hdep p _ _ fun q hq => by simp [show rk q ≠ d by omega]
      simp [e, g, z, h, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
      simpa using h2
    · simp [e, g, z, h, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  have main : ∀ k d : ℕ, (∀ p, rk p < d + k) → MeasurePreserving
      (fun b : ι → ℝ => fun p => if d ≤ rk p then b p + P b p else b p) := by
    intro k
    induction k with
    | zero =>
      intro d h
      have : (fun b : ι → ℝ => fun p => if d ≤ rk p then b p + P b p else b p) = id := by
        funext b p; have := h p; simp [show ¬ d ≤ rk p by omega]
      rw [this]; exact MeasurePreserving.id volume
    | succ k ih =>
      intro d h
      have := (step d).comp (ih (d + 1) (fun p => by have := h p; omega))
      refine Eq.subst (motive := fun f => MeasurePreserving f volume volume) (funext fun b => funext fun p => ?_) this
      rcases lt_trichotomy (rk p) d with h1 | h1 | h1
      · simp only [Function.comp_apply, if_neg h1.ne, if_neg (show ¬ d ≤ rk p by omega),
          if_neg (show ¬ d + 1 ≤ rk p by omega)]
      · simp only [Function.comp_apply, if_pos h1, if_neg (show ¬ d + 1 ≤ rk p by omega),
          if_pos (show d ≤ rk p by omega)]
        congr 1
        exact hdep p _ _ fun q hq => by simp [show ¬ d + 1 ≤ rk q by omega]
      · simp only [Function.comp_apply, if_neg h1.ne', if_pos (show d ≤ rk p by omega),
          if_pos (show d + 1 ≤ rk p by omega)]
  have := main ((Finset.univ.sup rk) + 1) 0 (fun p => by
    have := Finset.le_sup (f := rk) (Finset.mem_univ p); omega)
  simp only [Nat.zero_le, if_true] at this
  exact this

variable {N : ℕ}

abbrev Idx (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

theorem blockTriangular_uB (b : Idx N → ℝ) : (ArtinGalois.EllipticWhittakerLocal.uB b).BlockTriangular id := by
  intro i j (h : j < i)
  simp [ArtinGalois.EllipticWhittakerLocal.uB, h.ne', not_lt.2 h.le]

theorem det_uB_eq_one (b : Idx N → ℝ) : (ArtinGalois.EllipticWhittakerLocal.uB b).det = 1 := by
  rw [det_of_isUpperTriangular (blockTriangular_uB b)]
  simp [ArtinGalois.EllipticWhittakerLocal.uB]

theorem isUnit_det_unipotent (b : Idx N → ℝ) : IsUnit (ArtinGalois.EllipticWhittakerLocal.uB b).det := by simp [det_uB_eq_one]

theorem uB_add_map_conj_eq_two_smul_one (b : Idx N → ℝ) :
    ArtinGalois.EllipticWhittakerLocal.uB b + (ArtinGalois.EllipticWhittakerLocal.uB b).map conj = (2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h; norm_num [ArtinGalois.EllipticWhittakerLocal.uB]
  · by_cases h2 : i < j <;> simp [ArtinGalois.EllipticWhittakerLocal.uB, h, h2]

theorem inv_tri (b : Idx N → ℝ) {i j : Fin N} (h : j < i) : (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ i j = 0 := by
  have := (ArtinGalois.EllipticWhittakerLocal.uB b).invertibleOfIsUnitDet (isUnit_det_unipotent b)
  exact blockTriangular_inv_of_blockTriangular (blockTriangular_uB b) h

theorem inv_diag (b : Idx N → ℝ) (i : Fin N) : (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ i i = 1 := by
  have h := congrFun (congrFun (nonsing_inv_mul _ (isUnit_det_unipotent b)) i) i
  rw [mul_apply, Finset.sum_eq_single i] at h
  · simpa [ArtinGalois.EllipticWhittakerLocal.uB] using h
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h1 | h1
    · simp [inv_tri b h1]
    · simp [ArtinGalois.EllipticWhittakerLocal.uB, hk, not_lt.2 h1.le]
  · simp

theorem inv_rec (b : Idx N → ℝ) {i j : Fin N} (hij : i < j) :
    (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ i j = - (Complex.I * (b ⟨(i, j), hij⟩ : ℂ)) -
      ∑ k, if h : i < k ∧ k < j then (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ i k * (Complex.I * (b ⟨(k, j), h.2⟩ : ℂ)) else 0 := by
  have h := congrFun (congrFun (nonsing_inv_mul _ (isUnit_det_unipotent b)) i) j
  rw [mul_apply, one_apply_ne hij.ne] at h
  have key : ∀ k, (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ i k * ArtinGalois.EllipticWhittakerLocal.uB b k j =
      (if k = i then Complex.I * (b ⟨(i, j), hij⟩ : ℂ) else 0) + (if k = j then (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ i j else 0) +
      (if h : i < k ∧ k < j then (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ i k * (Complex.I * (b ⟨(k, j), h.2⟩ : ℂ)) else 0) := by
    intro k
    rcases lt_trichotomy k i with h1 | h1 | h1
    · simp [inv_tri b h1, h1.ne, (h1.trans hij).ne, not_lt.2 h1.le]
    · subst h1; rw [inv_diag]; simp [ArtinGalois.EllipticWhittakerLocal.uB, hij, hij.ne]
    · rcases lt_trichotomy k j with h2 | h2 | h2
      · simp [ArtinGalois.EllipticWhittakerLocal.uB, h1, h2, h1.ne', h2.ne]
      · subst h2; simp [ArtinGalois.EllipticWhittakerLocal.uB, h1.ne']
      · simp [ArtinGalois.EllipticWhittakerLocal.uB, h1.ne', h2.ne', not_lt.2 h2.le]
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  linear_combination h

theorem inv_dep (b b' : Idx N → ℝ) : ∀ (d : ℕ) (i j : Fin N), j.val - i.val ≤ d →
    (∀ q : Idx N, q.1.2.val - q.1.1.val ≤ d → b q = b' q) →
    (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ i j = (ArtinGalois.EllipticWhittakerLocal.uB b')⁻¹ i j := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i j hd hb
    rcases lt_trichotomy j i with h | h | h
    · rw [inv_tri b h, inv_tri b' h]
    · subst h; rw [inv_diag, inv_diag]
    · rw [inv_rec b h, inv_rec b' h, hb ⟨(i, j), h⟩ hd]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · have h1 : i.val < k.val := hk.1
        have h2 : k.val < j.val := hk.2
        rw [hb ⟨(k, j), hk.2⟩ (by simp; omega),
          ih (k.val - i.val) (by omega) i k le_rfl (fun q hq => hb q (by omega))]
      · rfl

theorem continuous_unipotent₂ : Continuous (fun b : Idx N → ℝ => ArtinGalois.EllipticWhittakerLocal.uB b) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : i = j
  · simp [ArtinGalois.EllipticWhittakerLocal.uB, h]; exact continuous_const
  · by_cases h2 : i < j
    · simp only [ArtinGalois.EllipticWhittakerLocal.uB, of_apply, if_neg h, dif_pos h2]; fun_prop
    · simp [ArtinGalois.EllipticWhittakerLocal.uB, h, h2]; exact continuous_const

theorem cont_inv : Continuous (fun b : Idx N → ℝ => (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹) := by
  have : (fun b : Idx N → ℝ => (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹) = fun b => (ArtinGalois.EllipticWhittakerLocal.uB b).adjugate := by
    funext b; simp [Matrix.inv_def, det_uB_eq_one]
  rw [this]; exact continuous_unipotent₂.matrix_adjugate

def shearedCoordinates (b : Idx N → ℝ) : Idx N → ℝ := fun p => - ((ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ p.1.1 p.1.2).im

theorem cont_triangularCoords : Continuous (shearedCoordinates (N := N)) :=
  continuous_pi fun p => (Complex.continuous_im.comp (cont_inv.matrix_elem p.1.1 p.1.2)).neg

theorem triangularCoords_pres : MeasurePreserving (shearedCoordinates (N := N)) := by
  have h := shear (fun q : Idx N => q.1.2.val - q.1.1.val) (fun b => shearedCoordinates b - b)
    (cont_triangularCoords.sub continuous_id) ?_
  · simpa using h
  · intro p b b' hb
    have hp : p.1.1.val < p.1.2.val := p.2
    simp only [Pi.sub_apply, shearedCoordinates, inv_rec b p.2, inv_rec b' p.2]
    have : (∑ k, if h : p.1.1 < k ∧ k < p.1.2 then (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ p.1.1 k * (Complex.I * (b ⟨(k, p.1.2), h.2⟩ : ℂ)) else 0) =
        ∑ k, if h : p.1.1 < k ∧ k < p.1.2 then (ArtinGalois.EllipticWhittakerLocal.uB b')⁻¹ p.1.1 k * (Complex.I * (b' ⟨(k, p.1.2), h.2⟩ : ℂ)) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · have h1 : p.1.1.val < k.val := hk.1
        have h2 : k.val < p.1.2.val := hk.2
        rw [hb ⟨(k, p.1.2), hk.2⟩ (by simp; omega),
          inv_dep b b' (k.val - p.1.1.val) p.1.1 k le_rfl (fun q hq => hb q (by omega))]
      · rfl
    rw [this]; simp

theorem mnorm_mul (A B : Matrix (Fin N) (Fin N) ℂ) :
    ArtinGalois.KA.entrywiseNorm (A * B) ≤ ArtinGalois.KA.entrywiseNorm A * ArtinGalois.KA.entrywiseNorm B := by
  unfold ArtinGalois.KA.entrywiseNorm
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  calc ∑ j, ‖(A * B) i j‖ ≤ ∑ j, ∑ k, ‖A i k‖ * ‖B k j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_apply]; exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ = ∑ k, ‖A i k‖ * ∑ j, ‖B k j‖ := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun k => ∑ j, ‖B k j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ k)) (norm_nonneg _)

theorem mnorm_nonneg (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ ArtinGalois.KA.entrywiseNorm A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem entry_le (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ‖A i j‖ ≤ ArtinGalois.KA.entrywiseNorm A :=
  (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

theorem mid_eq (b : Idx N → ℝ) :
    (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ * (ArtinGalois.EllipticWhittakerLocal.uB b).map conj = (2 : ℂ) • (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ - 1 := by
  rw [eq_sub_of_add_eq' (uB_add_map_conj_eq_two_smul_one b), mul_sub, mul_smul_comm, mul_one, nonsing_inv_mul _ (isUnit_det_unipotent b)]

theorem low (hN : 0 < N) (b : Idx N → ℝ) :
    1 + ‖shearedCoordinates b‖ ≤ 2 * ArtinGalois.KA.entrywiseNorm ((ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ * (ArtinGalois.EllipticWhittakerLocal.uB b).map conj) := by
  rw [mid_eq b]
  set M := (2 : ℂ) • (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ - 1 with hM
  have h1 : (1 : ℝ) ≤ ArtinGalois.KA.entrywiseNorm M := by
    refine le_trans (le_of_eq ?_) (entry_le M ⟨0, hN⟩ ⟨0, hN⟩)
    norm_num [hM, inv_diag]
  have h2 : ‖shearedCoordinates b‖ ≤ ArtinGalois.KA.entrywiseNorm M := by
    refine (pi_norm_le_iff_of_nonneg (mnorm_nonneg M)).2 fun p => le_trans ?_ (entry_le M p.1.1 p.1.2)
    have e : M p.1.1 p.1.2 = 2 * (ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ p.1.1 p.1.2 := by simp [hM, one_apply_ne p.2.ne]
    rw [e, norm_mul, shearedCoordinates, norm_neg, Real.norm_eq_abs]
    have := Complex.abs_im_le_norm ((ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ p.1.1 p.1.2)
    norm_num
    linarith [abs_nonneg ((ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ p.1.1 p.1.2).im]
  linarith

end ArtinGaloisProofs.a5_l2i

theorem ArtinGalois.EllipticWhittakerLocal.l2I_holds : ArtinGalois.EllipticWhittakerLocal.L2I := by
  unfold ArtinGalois.EllipticWhittakerLocal.L2I ArtinGalois.EllipticWhittakerLocal.UnipotentOrbitIntegrableOfDecay
  intro N κ Φ C hN hκ hΦ hC a ha
  have hmap : ∀ A B : Matrix (Fin N) (Fin N) ℂ, (A * B).map conj = A.map conj * B.map conj :=
    fun A B => Matrix.map_mul
  have hone : (1 : Matrix (Fin N) (Fin N) ℂ).map conj = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have hcc : ∀ A : Matrix (Fin N) (Fin N) ℂ, (A.map conj).map conj = A := fun A => by ext i j; simp
  have ha1 : a.map conj * a⁻¹.map conj = 1 := by rw [← hmap, mul_nonsing_inv _ ha, hone]
  let K := ArtinGalois.KA.entrywiseNorm a * ArtinGalois.KA.entrywiseNorm (a⁻¹.map conj)
  let C₀ := max C 0 * (2 * K) ^ (κ : ℝ)
  have hint : Integrable (fun b => C₀ * (1 + ‖ArtinGaloisProofs.a5_l2i.shearedCoordinates (N := N) b‖) ^ (-(κ : ℝ))) := by
    refine Integrable.const_mul ?_ _
    refine ArtinGaloisProofs.a5_l2i.triangularCoords_pres.integrable_comp_of_integrable (integrable_one_add_norm ?_)
    rw [Module.finrank_fintype_fun_eq_card]
    have : Fintype.card (ArtinGaloisProofs.a5_l2i.Idx N) ≤ N * N :=
      (Fintype.card_subtype_le _).trans (le_of_eq (by simp))
    exact_mod_cast lt_of_le_of_lt this hκ
  refine hint.mono' ?_ (Filter.Eventually.of_forall fun b => ?_)
  · refine (hΦ.comp ?_).aestronglyMeasurable
    exact (continuous_const.matrix_mul (ArtinGaloisProofs.a5_l2i.cont_inv.matrix_mul
      (ArtinGaloisProofs.a5_l2i.continuous_unipotent₂.matrix_map Complex.continuous_conj))).matrix_mul continuous_const
  · set u := ArtinGalois.EllipticWhittakerLocal.uB b with hu'
    have huu : IsUnit u.det := ArtinGaloisProofs.a5_l2i.isUnit_det_unipotent b
    set s := a⁻¹ * (u⁻¹ * u.map conj) * a.map conj with hs
    have hss : s * s.map conj = 1 := by
      rw [hs]; simp only [hmap, hcc, mul_assoc]
      rw [← mul_assoc (a.map conj), ha1, one_mul, ← mul_assoc (u.map conj), ← hmap,
        mul_nonsing_inv _ huu, hone, one_mul, ← mul_assoc u⁻¹, nonsing_inv_mul _ huu, one_mul,
        nonsing_inv_mul _ ha]
    refine (hC s hss).trans ?_
    have hrec : u⁻¹ * u.map conj = a * s * a⁻¹.map conj := by
      simp only [hs, mul_assoc, ha1, mul_one]
      rw [← mul_assoc, mul_nonsing_inv _ ha, one_mul]
    have hle : 1 + ‖ArtinGaloisProofs.a5_l2i.shearedCoordinates b‖ ≤ 2 * K * ArtinGalois.KA.entrywiseNorm s := by
      refine (ArtinGaloisProofs.a5_l2i.low hN b).trans ?_
      rw [hrec, mul_assoc 2 K]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      calc _ ≤ ArtinGalois.KA.entrywiseNorm (a * s) * ArtinGalois.KA.entrywiseNorm (a⁻¹.map conj) := ArtinGaloisProofs.a5_l2i.mnorm_mul _ _
        _ ≤ ArtinGalois.KA.entrywiseNorm a * ArtinGalois.KA.entrywiseNorm s * ArtinGalois.KA.entrywiseNorm (a⁻¹.map conj) :=
            mul_le_mul_of_nonneg_right (ArtinGaloisProofs.a5_l2i.mnorm_mul _ _) (ArtinGaloisProofs.a5_l2i.mnorm_nonneg _)
        _ = _ := by ring
    have ht : 0 < 1 + ‖ArtinGaloisProofs.a5_l2i.shearedCoordinates b‖ := by positivity
    have hs0 : 0 < ArtinGalois.KA.entrywiseNorm s := by
      rcases (ArtinGaloisProofs.a5_l2i.mnorm_nonneg s).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hle; linarith
    have hK : 0 < 2 * K := pos_of_mul_pos_left (ht.trans_le hle) hs0.le
    have h3 : (2 * K * ArtinGalois.KA.entrywiseNorm s) ^ (-(κ : ℝ)) ≤ (1 + ‖ArtinGaloisProofs.a5_l2i.shearedCoordinates b‖) ^ (-(κ : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht hle (neg_nonpos.2 (Nat.cast_nonneg κ))
    calc C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)) ≤ max C 0 * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs0.le _)
      _ = C₀ * (2 * K * ArtinGalois.KA.entrywiseNorm s) ^ (-(κ : ℝ)) := by
          simp only [C₀, Real.mul_rpow hK.le hs0.le]
          rw [mul_assoc, ← mul_assoc ((2 * K) ^ (κ : ℝ)), ← Real.rpow_add hK, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hK.le _))
