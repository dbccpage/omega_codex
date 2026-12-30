import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Branches
import Gln.ZilberPink.Siegel.WeaklySpecial.SliceChart

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {g : ℕ}

namespace Disc
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_tripotent {M : Pt g} (hM : M.PosDef) {L : Submodule ℂ (Pt g)} (hL : L ≠ ⊥)
    (cube : ∀ B ∈ L, B * M * Bᴴ * M * B ∈ L) : ∃ B ∈ L, B ≠ 0 ∧ B * M * Bᴴ * M * B = B := by
  obtain ⟨B, ⟨hB, h0⟩, hmax⟩ := (InvImage.wf (fun B : Pt g => LinearMap.ker B.mulVecLin)
    wellFounded_gt).has_min {B | B ∈ L ∧ B ≠ 0} (L.ne_bot_iff.1 hL)
  have : Nontrivial (LinearMap.range B.mulVecLin) := Submodule.nontrivial_iff_ne_bot.2 fun h =>
    h0 (toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 h))
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((B * M * Bᴴ * M).mulVecLin.restrict
    (p := LinearMap.range B.mulVecLin) (q := LinearMap.range B.mulVecLin)
    fun w _ => ⟨(M * Bᴴ * M) *ᵥ w, by simp only [mulVecLin_apply, mulVec_mulVec, mul_assoc]⟩)
  obtain ⟨⟨_, v, rfl⟩, hv⟩ := hc.exists_hasEigenvector
  have hv0 : B *ᵥ v ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hv1 : (B * M * Bᴴ * M) *ᵥ B *ᵥ v = c • B *ᵥ v := congrArg Subtype.val hv.apply_eq_smul
  have he : B * M * Bᴴ * M * B = c • B := by
    by_contra hne
    refine hmax _ ⟨L.sub_mem (cube B hB) (L.smul_mem c hB), sub_ne_zero.2 hne⟩
      (SetLike.lt_iff_le_and_exists.2 ⟨fun w (hw : B *ᵥ w = 0) => ?_, v, ?_, hv0⟩)
    · change _ *ᵥ w = 0
      rw [sub_mulVec, ← mulVec_mulVec, smul_mulVec, hw]; simp
    · change _ *ᵥ v = 0
      rw [sub_mulVec, ← mulVec_mulVec, smul_mulVec, hv1, sub_self]
  have h1 := hM.dotProduct_mulVec_pos hv0
  have h2 := hM.dotProduct_mulVec_pos (x := Bᴴ *ᵥ M *ᵥ B *ᵥ v) fun h => h1.ne' (by
    rw [star_mulVec, ← dotProduct_mulVec, h, dotProduct_zero])
  have h3 : star (Bᴴ *ᵥ M *ᵥ B *ᵥ v) ⬝ᵥ M *ᵥ Bᴴ *ᵥ M *ᵥ B *ᵥ v = c * (star (B *ᵥ v) ⬝ᵥ M *ᵥ B *ᵥ v) := by
    simp only [← mulVec_mulVec] at hv1
    rw [star_mulVec, ← dotProduct_mulVec, star_mulVec, ← dotProduct_mulVec, conjTranspose_conjTranspose,
      hv1, hM.1.eq, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hpos : 0 < c := by
    have := div_pos h2 h1
    rwa [h3, mul_div_cancel_right₀ _ h1.ne'] at this
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ c = (r : ℂ) ^ 2 := by
    obtain ⟨a, b⟩ := Complex.pos_iff.1 hpos
    refine ⟨√c.re, Real.sqrt_pos.2 a, ?_⟩
    rw [← Complex.ofReal_pow, Real.sq_sqrt a.le]
    exact Complex.ext rfl b.symm
  have hr' : (r : ℂ) ≠ 0 := mod_cast hr.ne'
  refine ⟨(r : ℂ)⁻¹ • B, L.smul_mem _ hB, smul_ne_zero (inv_ne_zero hr') h0, ?_⟩
  simp only [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, he, smul_smul, star_inv₀,
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  field_simp

def gram (τ : Pt g) : Pt g := (2 : ℂ) • (τ.map Complex.im).map Complex.ofReal

theorem sub_bar (τ : Pt g) : τ - bar τ = Complex.I • gram τ := by
  ext i j
  simp [bar, gram, Complex.sub_conj, mul_comm]

open scoped MatrixOrder in
theorem posDef_gram {τ : Pt g} (h : τ ∈ siegel g) : (gram τ).PosDef := by
  refine PosDef.smul ?_ two_pos
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.2.posSemidef.nonneg
  have : ((τ.map Complex.im).map Complex.ofReal).PosSemidef := by
    convert posSemidef_conjTranspose_mul_self (A.map Complex.ofReal) using 1
    rw [hA]; ext; simp [mul_apply]
  exact this.posDef_iff_isUnit.2 (h.2.isUnit.map Complex.ofRealHom.mapMatrix)

theorem periodLeft_mul_periodRight (σ τ : Pt g) : omL σ * omR τ = τ - σ := by
  simp [omL, omR, fromCols_mul_fromRows, sub_eq_add_neg]

theorem periodLeft_bar (τ : Pt g) : omL (bar τ) = (omL τ).map (starRingEnd ℂ) := by
  ext i (j | j) <;> simp [omL, bar, one_apply]

theorem periodRight_bar (τ : Pt g) : omR (bar τ) = (omR τ).map (starRingEnd ℂ) := by
  ext (i | i) j <;> simp [omR, bar, one_apply]

theorem conjTranspose_eq {B : Pt g} (h : B.IsSymm) : Bᴴ = B.map (starRingEnd ℂ) := by
  rw [conjTranspose, h.eq]; rfl

theorem conj_mem_cs {𝔩 : Lie g} {A : Mat g ℂ} (h : A ∈ cs 𝔩) : A.map (starRingEnd ℂ) ∈ cs 𝔩 := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨A, hA, rfl⟩ := h
    exact Submodule.subset_span ⟨A, hA, by ext; simp [toC]⟩
  | zero => simp
  | add A B _ _ hA hB => rw [Matrix.map_add _ (map_add _)]; exact add_mem hA hB
  | smul c A _ hA =>
    convert (cs 𝔩).smul_mem (starRingEnd ℂ c) hA using 1
    ext; simp

theorem lie_mem_cs {𝔩 : Lie g} {A B : Mat g ℂ} (hA : A ∈ cs 𝔩) (hB : B ∈ cs 𝔩) : A * B - B * A ∈ cs 𝔩 := by
  change ⁅A, B⁆ ∈ cs 𝔩
  induction hA, hB using Submodule.span_induction₂ with
  | mem_mem A B hA hB =>
    obtain ⟨A, hA, rfl⟩ := hA
    obtain ⟨B, hB, rfl⟩ := hB
    exact Submodule.subset_span ⟨⁅A, B⁆, 𝔩.lie_mem hA hB, by ext; simp [toC, toR, Ring.lie_def, mul_apply]⟩
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h h' => rw [add_lie]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [lie_add]; exact add_mem h h'
  | smul_left c _ _ _ _ h => rw [smul_lie]; exact (cs 𝔩).smul_mem c h
  | smul_right c _ _ _ _ h => rw [lie_smul]; exact (cs 𝔩).smul_mem c h

theorem mem_slice {𝔩 : Lie g} {τ B : Pt g} (h : Nor 𝔩 τ) : B ∈ slice 𝔩 τ ↔ B.IsSymm ∧ xi τ B ∈ cs 𝔩 :=
  ((L7_holds g τ h.1).2.2.2 𝔩 h).2.1 B

theorem cube_mem_slice {𝔩 : Lie g} {τ B : Pt g} (h : Nor 𝔩 τ) (hB : B ∈ slice 𝔩 τ) :
    B * gram τ * Bᴴ * gram τ * B ∈ slice 𝔩 τ := by
  obtain ⟨hs, hx⟩ := (mem_slice h).1 hB
  have hg : (gram τ).IsSymm := ((h.1.1.map _).map _).smul _
  refine (mem_slice h).2 ⟨by simp only [Matrix.IsSymm, transpose_mul, hs.eq, hg.eq,
    hs.conjTranspose.eq, mul_assoc], ?_⟩
  have hb : bar (bar τ) = τ := by ext; simp [bar]
  have hc : (xi τ B).map (starRingEnd ℂ) = omR τ * Bᴴ * omL τ := by
    simp only [xi, Matrix.map_mul, ← periodLeft_bar, ← periodRight_bar, hb, conjTranspose_eq hs]
  have key : ∀ (σ σ' : Pt g) (Z : Matrix (Fin g) (SymplecticIndex g) ℂ), omL σ * (omR σ' * Z) = (σ' - σ) * Z :=
    fun σ σ' Z => by rw [← Matrix.mul_assoc, periodLeft_mul_periodRight]
  convert (cs 𝔩).smul_mem (2⁻¹ : ℂ) (lie_mem_cs (lie_mem_cs hx (conj_mem_cs hx)) hx) using 1
  rw [hc, sub_mul, mul_sub]
  simp only [xi, Matrix.mul_assoc, key, sub_self, ← neg_sub τ (bar τ), sub_bar, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_neg, Complex.I_mul_I]
  module

theorem smul_mem_disc {τ B : Pt g} (h : τ ∈ siegel g) (hs : B.IsSymm)
    (hB : B * gram τ * Bᴴ * gram τ * B = B) {s : ℂ} (h1 : ‖s‖ < 1) : s • B ∈ disc τ := by
  have hM := posDef_gram h
  have hu := (isUnit_iff_isUnit_det _).1 hM.isUnit
  have hN : ((gram τ)⁻¹ - Bᴴ * gram τ * B).PosSemidef := by
    convert hM.posSemidef.conjTranspose_mul_mul_same ((gram τ)⁻¹ - Bᴴ * gram τ * B) using 1
    simp only [mul_assoc] at hB
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hM.1.eq, hM.inv.1.eq,
      sub_mul, mul_sub, mul_assoc, hB, nonsing_inv_mul _ hu, mul_nonsing_inv _ hu, one_mul, mul_one,
      sub_self, sub_zero]
  have hi : (gram τ)⁻¹ = (2⁻¹ : ℂ) • ((τ.map Complex.im)⁻¹).map Complex.ofReal := by
    refine inv_eq_right_inv ?_
    have := congrArg Complex.ofRealHom.mapMatrix
      (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h.2.isUnit))
    rw [map_mul, map_one] at this
    rw [gram, smul_mul_smul_comm, mul_inv_cancel₀ two_ne_zero, one_smul]
    exact this
  refine ⟨hs.smul s, ?_⟩
  convert (hM.inv.smul (Complex.zero_lt_real.2 (show 0 < (1 - ‖s‖ ^ 2) / 2 by
    nlinarith [norm_nonneg s]))).add_posSemidef
      (hN.smul (Complex.zero_le_real.2 (show 0 ≤ ‖s‖ ^ 2 / 2 by positivity))) using 1
  rw [hi]
  push_cast
  simp only [gram, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, ← Complex.mul_conj',
    Complex.star_def]
  module

theorem periodLeft_add_mul_periodRight_eq_zero {τ B : Pt g} (h : τ ∈ siegel g) (hB : B ∈ disc τ) :
    (omL τ + (τ - bar τ) * B * omL (bar τ)) * omR (siegelChartInverse τ B) = 0 := by
  have hu := ((L6_holds g τ h).2.1 B hB).2.2.isUnit
  have hD : IsUnit (τ - bar τ).det := by
    rw [sub_bar, det_smul]
    exact (Complex.I_ne_zero.isUnit.pow _).mul ((isUnit_iff_isUnit_det _).1 (posDef_gram h).isUnit)
  have := mul_nonsing_inv_cancel_right _ (τ - bar τ) hu
  rw [mul_add, mul_nonsing_inv _ hD, add_mul, one_mul] at this
  rw [Matrix.add_mul, Matrix.mul_assoc, periodLeft_mul_periodRight, periodLeft_mul_periodRight, siegelChartInverse, add_sub_cancel_left,
    eq_sub_of_add_eq' this]
  abel

theorem star_vecMul_eq {m : Type} (c : Fin g → ℂ) (A : Matrix (Fin g) m ℂ) :
    star (c ᵥ* A) = star c ᵥ* A.map (starRingEnd ℂ) := by
  ext; simp [vecMul, dotProduct]

end Disc

theorem HasBlock.vecMul_apply {g₁ : ℕ} {e : Fin g₁ ↪ Fin g} {τ : Pt g} (h : HasBlock e τ) (hs : τ.IsSymm)
    (c : Fin g → ℂ) (i : Fin g₁) : (c ᵥ* τ) (e i) = ((c ∘ e) ᵥ* τ.submatrix e e) i :=
  (Fintype.sum_of_injective e e.injective _ (fun j => c j * τ j (e i))
    (fun j hj => by rw [hs.apply, h i j hj, mul_zero]) fun _ => rfl).symm

theorem vecMul_periodRight (a : SymplecticIndex g → ℂ) (τ : Pt g) : a ᵥ* omR τ = (a ∘ .inl) ᵥ* τ + a ∘ .inr := by
  simp [omR, vecMul_fromRows]

theorem analyticAt_siegelChartInverse {τ B : Pt g} (h : τ ∈ siegel g) (hB : B ∈ disc τ) : AnalyticAt ℂ (siegelChartInverse τ) B :=
  analyticAt_const.add (analyticAt_inv (A := fun B => (τ - bar τ)⁻¹ + B)
    (analyticAt_const.add analyticAt_id) ((L6_holds g τ h).2.1 B hB).2.2)

open Disc in
theorem geodesicDisc : GeodesicDisc := by
  intro g g₁ e 𝔩 τ h hd hblock
  obtain ⟨B, hL, h0, hB⟩ := exists_tripotent (posDef_gram h.1) (L := slice 𝔩 τ)
    (fun hb => hd.ne' (by rw [← ((L7_holds g τ h.1).2.2.2 𝔩 h).2.2.1, hb, finrank_bot]))
    fun B => cube_mem_slice h
  have hs := ((mem_slice h).1 hL).1
  have hdisc : ∀ s ∈ ball (0 : ℂ) 1, s • B ∈ disc τ := fun s h1 =>
    smul_mem_disc h.1 hs hB (mem_ball_zero_iff.1 h1)
  have h6 := fun s h1 => (L6_holds g τ h.1).2.1 _ (hdisc s h1)
  have hws : ∀ s ∈ ball (0 : ℂ) 1, siegelChartInverse τ (s • B) ∈ ws 𝔩 τ := fun s h1 =>
    (L8_holds g 𝔩 τ h _ (h6 s h1).1).2 (by rw [(h6 s h1).2.1]; exact Submodule.smul_mem _ _ hL)
  refine ⟨fun s => siegelChartInverse τ (s • B), fun s h1 => (analyticAt_siegelChartInverse h.1 (hdisc s h1)).comp
    (f := fun s : ℂ => s • B) (analyticAt_id.smul analyticAt_const), hws, fun s h1 t h2 he =>
    smul_left_injective ℂ h0 ((h6 s h1).2.1.symm.trans ((congrArg (co τ) he).trans (h6 t h2).2.1)), ?_⟩
  rw [or_iff_not_imp_right]
  intro hno
  obtain ⟨K, hK⟩ : ∃ K, K = (τ - bar τ) * B := ⟨_, rfl⟩
  have hKK : K * K.map (starRingEnd ℂ) * K = K := by
    have : (τ - bar τ).map (starRingEnd ℂ) = -(τ - bar τ) := by ext; simp [bar]
    simp only [mul_assoc] at hB
    rw [hK, Matrix.map_mul, this, ← conjTranspose_eq hs, sub_bar]
    simp only [mul_assoc, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, hB, smul_smul, smul_neg,
      Complex.I_mul_I]
    module
  have hF : ∀ s ∈ ball (0 : ℂ) 1, (omL τ + s • K * omL (bar τ)) * omR (siegelChartInverse τ (s • B)) = 0 :=
    fun s h1 => by simpa only [hK, mul_smul_comm] using periodLeft_add_mul_periodRight_eq_zero h.1 (hdisc s h1)
  have hfix : ∀ c, c ᵥ* K = star c → ∀ i, c (e i) = 0 := by
    intro c hc i
    by_contra hi
    refine hno ⟨(c ᵥ* omL τ) ∘ Sum.map e e, fun h => hi ?_, fun s h1 => ?_⟩
    · simpa [omL] using congrFun h (.inl i)
    have := congrArg (c ᵥ* ·) (hF s h1)
    simp only [← vecMul_vecMul, vecMul_add, vecMul_smul, smul_vecMul, hc, periodLeft_bar, ← star_vecMul_eq,
      vecMul_zero] at this
    ext j
    have := congrFun this (e j)
    rw [vecMul_periodRight, Pi.add_apply] at this ⊢
    rwa [(hblock _ (hws s h1)).vecMul_apply (h6 s h1).1.1] at this
  have hcol : ∀ v i, (v ᵥ* K) (e i) = 0 := by
    have hb : (K.map (starRingEnd ℂ)).map (starRingEnd ℂ) = K := by ext; simp
    have := fun v => hfix (star (v ᵥ* K) + v ᵥ* K ᵥ* K.map (starRingEnd ℂ)) (by
      rw [star_add, star_star, star_vecMul_eq (v ᵥ* K), hb, add_vecMul, add_comm]
      simp only [vecMul_vecMul, hKK])
    intro v i
    have h1 := this v i
    have h2 := this (Complex.I • v) i
    simp only [smul_vecMul, Pi.add_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def,
      map_mul, Complex.conj_I] at h1 h2
    have : 2 * Complex.I * starRingEnd ℂ ((v ᵥ* K) (e i)) = 0 := by linear_combination Complex.I * h1 - h2
    simpa using this
  intro s h1
  ext i j
  have := hF s h1
  rw [Matrix.add_mul, Matrix.mul_assoc, periodLeft_mul_periodRight, periodLeft_mul_periodRight, smul_mul_assoc] at this
  have hb : HasBlock e (siegelChartInverse τ (s • B) - bar τ) := fun i j hj => by
    simp [bar, hblock _ (hws s h1) i j hj, hblock τ ⟨h.1, by simp⟩ i j hj]
  have hz : (K * (siegelChartInverse τ (s • B) - bar τ)) (e i) (e j) = 0 := by
    refine (hb.vecMul_apply ((h6 s h1).1.1.sub (h.1.1.map _)) (K (e i)) j).trans ?_
    rw [show K (e i) ∘ e = 0 from funext fun k => by simpa using hcol (Pi.single (e i) 1) k]
    simp
  simpa [hz, sub_eq_zero] using congrFun₂ this (e i) (e j)

end MainClauses.AnabelianReciprocity.Forms.Hecke
