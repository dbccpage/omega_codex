import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MajorantNorms
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace SemidefiniteMonodromy

def hC (x y : RankFourIndex → ℂ) : ℂ := star x ⬝ᵥ (Sfm ℂ *ᵥ y)

theorem hC_add_l (x x' y : RankFourIndex → ℂ) : hC (x + x') y = hC x y + hC x' y := by
  simp [hC, star_add, add_dotProduct]
theorem hC_add_r (x y y' : RankFourIndex → ℂ) : hC x (y + y') = hC x y + hC x y' := by
  simp [hC, mulVec_add, dotProduct_add]
theorem hC_smul_l (c : ℂ) (x y : RankFourIndex → ℂ) : hC (c • x) y = star c * hC x y := by
  simp [hC, star_smul, smul_dotProduct]
theorem hC_smul_r (c : ℂ) (x y : RankFourIndex → ℂ) : hC x (c • y) = c * hC x y := by
  simp [hC, mulVec_smul, dotProduct_smul]

theorem splitForm_conjTranspose₃ : (Sfm ℂ)ᴴ = Sfm ℂ := by
  unfold Sfm; simp [fromBlocks_conjTranspose]
theorem splitForm_mul_splitForm : Sfm ℂ * Sfm ℂ = 1 := by
  unfold Sfm; simp [fromBlocks_multiply, fromBlocks_one]

theorem hC_star (x y : RankFourIndex → ℂ) : star (hC x y) = hC y x := by
  unfold hC
  rw [star_dotProduct, star_star, star_mulVec, splitForm_conjTranspose₃, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

theorem hC_E {E : Matrix RankFourIndex RankFourIndex ℂ} (hs : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (x y : RankFourIndex → ℂ) :
    hC (E *ᵥ x) y = -hC x (E *ᵥ y) := by
  unfold hC
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hs, neg_mulVec, dotProduct_neg, mulVec_mulVec]

theorem form_entry {n : Type} [Fintype n] (Z : Matrix RankFourIndex n ℂ) (i j : n) :
    (Zᴴ * Sfm ℂ * Z) i j = hC (fun a => Z a i) (fun a => Z a j) := by
  unfold hC
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_apply]
  simp [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply]

theorem skew_of {E : Matrix RankFourIndex RankFourIndex ℂ} (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hq : E * E = 0) :
    Eᴴ * Sfm ℂ = -(Sfm ℂ * E) := by
  rw [conjTranspose_add, conjTranspose_one] at hU
  have h1 : Eᴴ * Sfm ℂ + Sfm ℂ * E + Eᴴ * Sfm ℂ * E = 0 := by
    have e : Eᴴ * Sfm ℂ + Sfm ℂ * E + Eᴴ * Sfm ℂ * E = (1 + Eᴴ) * Sfm ℂ * (1 + E) - Sfm ℂ := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * Sfm ℂ * E = 0 := by
    have := congrArg (· * E) h1
    simp only [add_mul, Matrix.zero_mul, Matrix.mul_assoc, hq, Matrix.mul_zero, add_zero, zero_add] at this
    simpa [Matrix.mul_assoc] using this
  rw [h2, add_zero] at h1
  exact eq_neg_of_add_eq_zero_left h1

theorem hC_expand (x y : RankFourIndex → ℂ) : hC x y = star (x (Sum.inl 0)) * y (Sum.inr 0) + star (x (Sum.inl 1)) * y (Sum.inr 1) +
    star (x (Sum.inr 0)) * y (Sum.inl 0) + star (x (Sum.inr 1)) * y (Sum.inl 1) := by
  simp [hC, dotProduct, mulVec, Sfm, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks, one_apply]
  ring

theorem exists_partner (n : RankFourIndex → ℂ) : ∃ m : RankFourIndex → ℂ, (hC m m).re < 0 ∧ hC n m = 0 := by
  set m0 : RankFourIndex → ℂ := Sum.elim ![1, 0] ![-1, 0] with hm0
  set m1 : RankFourIndex → ℂ := Sum.elim ![0, 1] ![0, -1] with hm1
  have e00 : hC m0 m0 = -2 := by
    rw [hC_expand]; simp [hm0]; norm_num
  have e11 : hC m1 m1 = -2 := by
    rw [hC_expand]; simp [hm1]; norm_num
  have e01 : hC m0 m1 = 0 := by
    rw [hC_expand]; simp [hm0, hm1]
  have e10 : hC m1 m0 = 0 := by
    rw [hC_expand]; simp [hm0, hm1]
  by_cases ha : hC n m0 = 0
  · exact ⟨m0, by simp [e00], ha⟩
  · set a := hC n m0 with hae
    set b := hC n m1 with hbe
    refine ⟨b • m0 + (-a) • m1, ?_, ?_⟩
    · have : hC (b • m0 + (-a) • m1) (b • m0 + (-a) • m1) = -2 * ((star b * b) + star a * a) := by
        simp only [hC_add_l, hC_add_r, hC_smul_l, hC_smul_r, e00, e11, e01, e10, star_neg]; ring
      rw [this]
      have h1 : (star a * a).re = ‖a‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have h2 : (star b * b).re = ‖b‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have h3 : 0 < ‖a‖ := norm_pos_iff.mpr ha
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, h1, h2]
      norm_num
      nlinarith [sq_nonneg ‖b‖, pow_pos h3 2]
    · simp only [hC_add_r, hC_smul_r, ← hae, ← hbe]; ring

theorem exists_frame (n : RankFourIndex → ℂ) (hn : (hC n n).re < 0) :
    ∃ z : Matrix RankFourIndex (Fin 2) ℂ, (-(zᴴ * Sfm ℂ * z)).PosDef ∧ ∀ a, z a 0 = n a := by
  obtain ⟨m, hm, hnm⟩ := exists_partner n
  have hmn : hC m n = 0 := by rw [← hC_star, hnm]; simp
  have hnn : ((hC n n).im) = 0 := by
    have := hC_star n n
    have := congrArg Complex.im this
    simp at this; linarith
  have hmm : ((hC m m).im) = 0 := by
    have := hC_star m m
    have := congrArg Complex.im this
    simp at this; linarith
  refine ⟨Matrix.of fun a j => if j = 0 then n a else m a, ?_, fun a => by simp⟩
  have e : -((Matrix.of fun a j => if j = 0 then n a else m a : Matrix RankFourIndex (Fin 2) ℂ)ᴴ * Sfm ℂ *
      (Matrix.of fun a j => if j = 0 then n a else m a)) =
      diagonal (fun j => (((if j = 0 then -(hC n n).re else -(hC m m).re : ℝ)) : ℂ)) := by
    ext i j
    rw [neg_apply, form_entry]
    fin_cases i <;> fin_cases j
    · simp; apply Complex.ext <;> simp [hnn]
    · simpa using hnm
    · simpa using hmn
    · simp; apply Complex.ext <;> simp [hmm]
  rw [e]
  refine Matrix.PosDef.diagonal ?_
  intro j
  by_cases hj : j = 0
  · simp only [hj, if_true]
    exact Complex.zero_lt_real.mpr (by linarith)
  · simp only [hj, if_false]
    exact Complex.zero_lt_real.mpr (by linarith)

section Mon
variable {E : Matrix RankFourIndex RankFourIndex ℂ}

theorem im_form (hs : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (x : RankFourIndex → ℂ) : (hC x (E *ᵥ x)).re = 0 := by
  have h := hC_star x (E *ᵥ x)
  rw [hC_E hs] at h
  have := congrArg Complex.re h
  simp at this; linarith

theorem E_E (hs : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (hq : E * E = 0) (x : RankFourIndex → ℂ) :
    hC (E *ᵥ x) (E *ᵥ x) = 0 := by
  rw [hC_E hs, mulVec_mulVec, hq]; simp [hC]

theorem line_form (hs : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (hq : E * E = 0) (x : RankFourIndex → ℂ) (y : ℝ) :
    (hC (x + ((y : ℂ) * Complex.I) • (E *ᵥ x)) (x + ((y : ℂ) * Complex.I) • (E *ᵥ x))).re =
      (hC x x).re - 2 * y * (hC x (E *ᵥ x)).im := by
  have e1 : hC (E *ᵥ x) x = -hC x (E *ᵥ x) := by
    have := hC_E hs x x; exact this
  simp only [hC_add_l, hC_add_r, hC_smul_l, hC_smul_r, E_E hs hq, e1]
  have hr := im_form hs x
  simp [Complex.add_re, Complex.mul_re, Complex.mul_im, hr]
  ring

theorem posDef_re_apply_zero_zero_pos {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.PosDef) : 0 < (M 0 0).re := by
  have := h.diag_pos (i := 0)
  exact (Complex.lt_def.1 this).1

theorem pos_vec (hs : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (hq : E * E = 0)
    (hn : ∀ s : ℂ, 0 ≤ s.im → ∀ z : Matrix RankFourIndex (Fin 2) ℂ, (-(zᴴ * Sfm ℂ * z)).PosDef →
      (-(((1 + s • E) * z)ᴴ * Sfm ℂ * ((1 + s • E) * z))).PosDef)
    (n : RankFourIndex → ℂ) (hnn : (hC n n).re < 0) : 0 ≤ (hC n (E *ᵥ n)).im := by
  by_contra hb
  push Not at hb
  obtain ⟨z, hz, hc⟩ := exists_frame n hnn
  set b := (hC n (E *ᵥ n)).im with hbd
  set y : ℝ := (hC n n).re / (2 * b) with hy
  have hy0 : 0 < y := div_pos_of_neg_of_neg hnn (by linarith)
  set s : ℂ := (y : ℂ) * Complex.I with hsd
  have hP := posDef_re_apply_zero_zero_pos (hn s (by simp [hsd, hy0.le]) z hz)
  have he : ((1 + s • E) * z) = z + s • (E * z) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hcol : (fun a => ((1 + s • E) * z : Matrix RankFourIndex (Fin 2) ℂ) a 0) = n + s • (E *ᵥ n) := by
    funext a
    have : (E * z) a 0 = (E *ᵥ n) a := by
      simp [Matrix.mul_apply, mulVec, dotProduct, hc]
    rw [he]; simp [this, hc]
  rw [Matrix.neg_apply, form_entry, hcol] at hP
  have h1 := line_form hs hq n y
  simp only [Complex.neg_re] at hP
  have hbn : b ≠ 0 := hb.ne
  have h2 : 2 * y * b = (hC n n).re := by
    rw [hy]; field_simp
  rw [← hsd, ← hbd] at h1
  linarith

theorem ker_of (hs : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (hq : E * E = 0)
    (hn : ∀ s : ℂ, 0 ≤ s.im → ∀ z : Matrix RankFourIndex (Fin 2) ℂ, (-(zᴴ * Sfm ℂ * z)).PosDef →
      (-(((1 + s • E) * z)ᴴ * Sfm ℂ * ((1 + s • E) * z))).PosDef)
    (t : RankFourIndex → ℂ) (ht : hC t (E *ᵥ t) = 0) : E *ᵥ t = 0 := by
  by_contra hu
  set u := E *ᵥ t with hud
  set v := Sfm ℂ *ᵥ u with hvd
  set N : ℝ := ∑ i, ‖u i‖ ^ 2 with hN
  have hN0 : 0 < N := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, by
      have : 0 < ‖u i‖ := norm_pos_iff.mpr (by simpa using hi)
      positivity⟩
  have hvu : hC v u = N := by
    unfold hC
    rw [hvd, star_mulVec, splitForm_conjTranspose₃, ← dotProduct_mulVec, mulVec_mulVec, splitForm_mul_splitForm, one_mulVec, hN]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  have huv : hC u v = N := by rw [← hC_star, hvu]; simp
  have htv : hC t (E *ᵥ v) = -N := by
    have := hC_E hs t v
    rw [← hud, huv] at this
    linear_combination this
  set β := (hC v (E *ᵥ v)).im with hβ
  set r : ℝ := N / (1 + |β|) with hr
  have hd : 0 < 1 + |β| := by positivity
  have hr0 : 0 < r := div_pos hN0 hd
  have hrb : r * β ≤ N := by
    have : r * (1 + |β|) = N := by rw [hr]; field_simp
    nlinarith [le_abs_self β]
  set x : RankFourIndex → ℂ := t + ((r : ℂ) * Complex.I) • v with hx
  have hEx : E *ᵥ x = u + ((r : ℂ) * Complex.I) • (E *ᵥ v) := by
    rw [hx, mulVec_add, mulVec_smul]
  have hb : (hC x (E *ᵥ x)).im ≤ - (r * N) := by
    rw [hEx, hx]
    simp only [hC_add_l, hC_add_r, hC_smul_l, hC_smul_r, ht, htv, hvu]
    have h5 := mul_le_mul_of_nonneg_left hrb hr0.le
    simp [Complex.add_im, Complex.mul_im, Complex.mul_re, ← hβ]
    nlinarith
  have hb0 : (hC x (E *ᵥ x)).im < 0 := by nlinarith [mul_pos hr0 hN0]
  set b := (hC x (E *ᵥ x)).im with hbd
  have hbn : b ≠ 0 := hb0.ne
  set y : ℝ := ((hC x x).re + 1) / (2 * b) with hy
  have h1 := line_form hs hq x y
  have h2 : 2 * y * b = (hC x x).re + 1 := by rw [hy]; field_simp
  set n := x + ((y : ℂ) * Complex.I) • (E *ᵥ x) with hnd
  have hEn : E *ᵥ n = E *ᵥ x := by
    rw [hnd, mulVec_add, mulVec_smul, mulVec_mulVec, hq]; simp
  have h3 : hC n (E *ᵥ n) = hC x (E *ᵥ x) := by
    rw [hEn, hnd, hC_add_l, hC_smul_l, E_E hs hq]; simp
  have := pos_vec hs hq hn n (by rw [h1, ← hbd]; linarith)
  rw [h3] at this
  linarith

end Mon

end SemidefiniteMonodromy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace SemidefiniteMonodromy
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

structure IsUnitaryMonodromy₂ (E : Matrix RankFourIndex RankFourIndex F) : Prop where
  mon : IsMon E
  uni : ∀ w : InfinitePlace F, (1 + E.map w.embedding)ᴴ * Sfm ℂ * (1 + E.map w.embedding) = Sfm ℂ

theorem map_one_add (E : Matrix RankFourIndex RankFourIndex F) (w : InfinitePlace F) :
    (1 + E).map w.embedding = 1 + E.map w.embedding := by
  rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]

theorem isUnitaryMonodromy_of_unitary₂ {E : Matrix RankFourIndex RankFourIndex F} (hE : IsMon E) {γ : GL RankFourIndex F} (hγ : IsUni γ) (e : γ.val = 1 + E) : IsUnitaryMonodromy₂ E :=
  ⟨hE, fun w => by rw [← map_one_add, ← e]; exact MajorantStandardSequence.uni_place hγ w⟩

theorem neg_const {z : Matrix RankFourIndex (Fin 2) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    IsNeg (fun _ => z : Frame₃ F) := fun _ => hz

theorem IsUnitaryMonodromy₂.sq {E : Matrix RankFourIndex RankFourIndex F} (h : IsUnitaryMonodromy₂ E) (w : InfinitePlace F) :
    E.map w.embedding * E.map w.embedding = 0 := by
  rw [← Matrix.map_mul, h.mon.2.1]; simp

theorem IsUnitaryMonodromy₂.skew {E : Matrix RankFourIndex RankFourIndex F} (h : IsUnitaryMonodromy₂ E) (w : InfinitePlace F) :
    (E.map w.embedding)ᴴ * Sfm ℂ = -(Sfm ℂ * E.map w.embedding) := skew_of (h.uni w) (h.sq w)

theorem IsUnitaryMonodromy₂.neg {E : Matrix RankFourIndex RankFourIndex F} (h : IsUnitaryMonodromy₂ E) (w : InfinitePlace F) (s : ℂ) (hs : 0 ≤ s.im)
    (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    (-(((1 + s • E.map w.embedding) * z)ᴴ * Sfm ℂ * ((1 + s • E.map w.embedding) * z))).PosDef :=
  h.mon.2.2 s hs (fun _ => z) (neg_const hz) w

theorem IsUnitaryMonodromy₂.ker {E : Matrix RankFourIndex RankFourIndex F} (h : IsUnitaryMonodromy₂ E) (w : InfinitePlace F) (t : RankFourIndex → F)
    (ht : hC (embedVector₂ w t) (embedVector₂ w (E *ᵥ t)) = 0) : E *ᵥ t = 0 := by
  refine eq_zero_of_embedVector_eq_zero w ?_
  rw [embedVector_mulVec] at ht ⊢
  exact ker_of (h.skew w) (h.sq w) (h.neg w) _ ht

theorem IsUnitaryMonodromy₂.dual {E : Matrix RankFourIndex RankFourIndex F} (h : IsUnitaryMonodromy₂ E) (w : InfinitePlace F) (b v : RankFourIndex → F) :
    hC (embedVector₂ w b) (embedVector₂ w (E *ᵥ v)) = -hC (embedVector₂ w (E *ᵥ b)) (embedVector₂ w v) := by
  rw [embedVector_mulVec, embedVector_mulVec, hC_E (h.skew w), neg_neg]

theorem IsUnitaryMonodromy₂.conj {E : Matrix RankFourIndex RankFourIndex F} (h : IsUnitaryMonodromy₂ E) {P : GL RankFourIndex F} (hP : IsUni P) :
    IsUnitaryMonodromy₂ (P⁻¹.val * E * P.val) := by
  have h1 : P.val * P⁻¹.val = 1 := val_mul_inv P
  have h2 : P⁻¹.val * P.val = 1 := val_inv_mul P
  have hsq : (P⁻¹.val * E * P.val) * (P⁻¹.val * E * P.val) = 0 := by
    calc _ = P⁻¹.val * E * (P.val * P⁻¹.val) * E * P.val := by simp only [Matrix.mul_assoc]
      _ = P⁻¹.val * (E * E) * P.val := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = 0 := by rw [h.mon.2.1]; simp
  have hw : ∀ (w : InfinitePlace F) (s : ℂ), 1 + s • (P⁻¹.val * E * P.val).map w.embedding =
      P⁻¹.val.map w.embedding * (1 + s • E.map w.embedding) * P.val.map w.embedding := by
    intro w s
    have h2' : P⁻¹.val.map w.embedding * P.val.map w.embedding = 1 := by
      rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h2', Matrix.map_mul, Matrix.map_mul]
    simp [Matrix.mul_assoc]
  refine ⟨⟨?_, hsq, ?_⟩, ?_⟩
  · intro h0
    apply h.mon.1
    calc E = (P.val * P⁻¹.val) * E * (P.val * P⁻¹.val) := by rw [h1]; simp
      _ = P.val * (P⁻¹.val * E * P.val) * P⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0]; simp
  · intro s hs Z hZ
    have e : complexFrameAction₂ (unipotentAtPlaces (P⁻¹.val * E * P.val) s) Z = actF P⁻¹.val (complexFrameAction₂ (unipotentAtPlaces E s) (actF P.val Z)) := by
      funext w
      simp only [complexFrameAction₂, unipotentAtPlaces, actF]
      rw [hw w s]; simp only [Matrix.mul_assoc]
    rw [e]
    exact act_neg (uni_inverse hP) (h.mon.2.2 s hs _ (act_neg hP hZ))
  · intro w
    have := hw w 1
    simp only [one_smul] at this
    rw [this]
    have a1 := MajorantStandardSequence.uni_place hP w
    have a2 := MajorantStandardSequence.uni_place (uni_inverse hP) w
    rw [conjTranspose_mul, conjTranspose_mul]
    calc _ = (P.val.map w.embedding)ᴴ * ((1 + E.map w.embedding)ᴴ * ((P⁻¹.val.map w.embedding)ᴴ * Sfm ℂ *
          P⁻¹.val.map w.embedding) * (1 + E.map w.embedding)) * P.val.map w.embedding := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [a2, h.uni w, a1]

def bas (i : RankFourIndex) : RankFourIndex → F := Pi.single i 1

theorem hC_bas_inl (w : InfinitePlace F) (i : Fin 2) (y : RankFourIndex → ℂ) : hC (embedVector₂ w (bas (Sum.inl i))) y = y (Sum.inr i) := by
  rw [hC_expand]; fin_cases i <;> simp [embedVector₂, bas, Pi.single_apply]
theorem hC_bas_inr (w : InfinitePlace F) (i : Fin 2) (y : RankFourIndex → ℂ) : hC (embedVector₂ w (bas (Sum.inr i))) y = y (Sum.inl i) := by
  rw [hC_expand]; fin_cases i <;> simp [embedVector₂, bas, Pi.single_apply]

theorem mem_low {one : Bool} {y : RankFourIndex → F} (h : y ∈ standardIsotropicSubspace₂ F one) : y (Sum.inr 0) = 0 ∧ y (Sum.inr 1) = 0 := by
  cases one
  · exact (mem_two y).1 h
  · exact ((mem_one y).1 h).2

theorem emb_zero (w : InfinitePlace F) {x : F} (h : embedVector₂ w (fun _ : RankFourIndex => x) (Sum.inl 0) = 0) : x = 0 := by
  simpa [embedVector₂] using h

theorem embedVector_zero (w : InfinitePlace F) : embedVector₂ w (0 : RankFourIndex → F) = 0 := by
  funext i; simp [embedVector₂]

theorem IsUnitaryMonodromy₂.wide {E : Matrix RankFourIndex RankFourIndex F} (h : IsUnitaryMonodromy₂ E) (w : InfinitePlace F) (one : Bool)
    (h0 : E *ᵥ bas (Sum.inl 0) ∈ standardIsotropicSubspace₂ F one) (h1 : E *ᵥ bas (Sum.inl 1) ∈ standardIsotropicSubspace₂ F one)
    (h2 : one = true → E *ᵥ bas (Sum.inr 1) ∈ standardIsotropicSubspace₂ F one) (v : RankFourIndex → F) : E *ᵥ v ∈ standardIsotropicSubspace₂ F one := by
  have k0 : E *ᵥ bas (Sum.inl 0) = 0 := h.ker w _ (by
    rw [hC_bas_inl]; simp [embedVector₂, (mem_low h0).1])
  have k1 : E *ᵥ bas (Sum.inl 1) = 0 := h.ker w _ (by
    rw [hC_bas_inl]; simp [embedVector₂, (mem_low h1).2])
  have c0 : (E *ᵥ v) (Sum.inr 0) = 0 := by
    have := h.dual w (bas (Sum.inl 0)) v
    rw [k0, hC_bas_inl] at this
    have e : hC (embedVector₂ w (0 : RankFourIndex → F)) (embedVector₂ w v) = 0 := by rw [embedVector_zero]; simp [hC]
    rw [e] at this
    simpa [embedVector₂] using this
  have c1 : (E *ᵥ v) (Sum.inr 1) = 0 := by
    have := h.dual w (bas (Sum.inl 1)) v
    rw [k1, hC_bas_inl] at this
    have e : hC (embedVector₂ w (0 : RankFourIndex → F)) (embedVector₂ w v) = 0 := by rw [embedVector_zero]; simp [hC]
    rw [e] at this
    simpa [embedVector₂] using this
  cases one
  · exact (mem_two _).2 ⟨c0, c1⟩
  · have h2' := h2 rfl
    have k2 : E *ᵥ bas (Sum.inr 1) = 0 := h.ker w _ (by
      rw [hC_bas_inr]; simp [embedVector₂, ((mem_one _).1 h2').1])
    have c2 : (E *ᵥ v) (Sum.inl 1) = 0 := by
      have := h.dual w (bas (Sum.inr 1)) v
      rw [k2, hC_bas_inr] at this
      have e : hC (embedVector₂ w (0 : RankFourIndex → F)) (embedVector₂ w v) = 0 := by rw [embedVector_zero]; simp [hC]
      rw [e] at this
      simpa [embedVector₂] using this
    exact (mem_one _).2 ⟨c2, c0, c1⟩

end SemidefiniteMonodromy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace SemidefiniteMonodromy
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def hermitianOfSkewBlock₂ (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I) • B

theorem quad_cont (β : Matrix (Fin 2) (Fin 2) ℂ) : Continuous fun x => quadFormTwo β x := by
  unfold quadFormTwo
  exact Complex.continuous_re.comp (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id))

theorem quad_scale (β : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (x : Fin 2 → ℂ) :
    quadFormTwo β ((t : ℂ) • x) = t ^ 2 * quadFormTwo β x := by
  unfold quadFormTwo
  rw [mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct]
  simp [smul_eq_mul, pow_two, mul_assoc, Complex.re_ofReal_mul]

theorem pos_low (β : Matrix (Fin 2) (Fin 2) ℂ) (hp : ∀ x, x ≠ 0 → 0 < quadFormTwo β x) :
    ∃ l : ℝ, 0 < l ∧ ∀ x, l * euclideanNormSqTwo x ≤ quadFormTwo β x := by
  have hK : IsCompact (Metric.sphere (0 : Fin 2 → ℂ) 1) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : Fin 2 → ℂ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (quad_cont β).continuousOn
  have hx0 : x₀ ≠ 0 := by
    intro h0
    simp [h0] at hx₀
  have hc := hp _ hx0
  refine ⟨quadFormTwo β x₀ / 2, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, euclideanNormSqTwo, quadFormTwo]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ Metric.sphere (0 : Fin 2 → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul]
    simp [hn]
  have h1 : quadFormTwo β x₀ ≤ quadFormTwo β (((‖x‖⁻¹ : ℝ) : ℂ) • x) := hmin hu
  rw [quad_scale] at h1
  have h2 : ‖x‖ ^ 2 * quadFormTwo β x₀ ≤ quadFormTwo β x := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ‖x‖ ^ 2)
    have e : ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * quadFormTwo β x) = quadFormTwo β x := by field_simp
    rwa [e] at this
  have h3 : euclideanNormSqTwo x ≤ 2 * ‖x‖ ^ 2 := by
    have a0 := norm_le_pi_norm x 0
    have a1 := norm_le_pi_norm x 1
    unfold euclideanNormSqTwo
    nlinarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg x]
  nlinarith

theorem shift_form (ζ B : Matrix (Fin 2) (Fin 2) ℂ) (hB : Bᴴ = -B) (u : ℂ) :
    -((ζ + u • B) + (ζ + u • B)ᴴ) = -(ζ + ζᴴ) + ((2 * u.im : ℝ) : ℂ) • hermitianOfSkewBlock₂ B := by
  have hu : u - star u = 2 * u.im * Complex.I := by
    apply Complex.ext <;> simp
    ring
  rw [conjTranspose_add, conjTranspose_smul, hB]
  ext i j
  simp only [hermitianOfSkewBlock₂, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply]
  push_cast
  linear_combination (-(B i j)) * hu

theorem shift_skew (ζ B : Matrix (Fin 2) (Fin 2) ℂ) (hB : Bᴴ = -B) (u : ℂ) :
    (ζ + u • B) - (ζ + u • B)ᴴ = (ζ - ζᴴ) + ((2 * u.re : ℝ) : ℂ) • B := by
  have hu : u + star u = 2 * u.re := by
    apply Complex.ext <;> simp
    ring
  rw [conjTranspose_add, conjTranspose_smul, hB]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply]
  push_cast
  linear_combination (B i j) * hu

theorem quad_add (A B : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) : quadFormTwo (A + B) x = quadFormTwo A x + quadFormTwo B x := by
  unfold quadFormTwo
  rw [add_mulVec, dotProduct_add, Complex.add_re]

theorem beta_herm {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : Bᴴ = -B) : (hermitianOfSkewBlock₂ B).IsHermitian := by
  unfold hermitianOfSkewBlock₂ IsHermitian
  rw [conjTranspose_smul, hB]
  simp

structure UpperRightBlockData (B : Matrix (Fin 2) (Fin 2) F) (one : Bool) : Prop where
  skew : ∀ w : InfinitePlace F, (B.map w.embedding)ᴴ = -B.map w.embedding
  pos : ∀ (w : InfinitePlace F) x, 0 ≤ quadFormTwo (hermitianOfSkewBlock₂ (B.map w.embedding)) x
  low : one = false → ∀ w : InfinitePlace F, ∃ l : ℝ, 0 < l ∧ ∀ x, l * euclideanNormSqTwo x ≤ quadFormTwo (hermitianOfSkewBlock₂ (B.map w.embedding)) x
  kl : one = true → B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 1 1 = 0 ∧ B 0 0 ≠ 0

def translateByMatrix (ζ : PlacewiseMatrixTwo F) (B : Matrix (Fin 2) (Fin 2) F) (u : ℂ) : PlacewiseMatrixTwo F := fun w => ζ w + u • B.map w.embedding

theorem translate_mem_domain_of_im_nonneg {B : Matrix (Fin 2) (Fin 2) F} {one : Bool} (h : UpperRightBlockData B one) {ζ : PlacewiseMatrixTwo F} (hζ : InDom ζ) {u : ℂ}
    (hu : 0 ≤ u.im) : InDom (translateByMatrix ζ B u) := by
  intro w
  unfold translateByMatrix
  rw [shift_form _ _ (h.skew w)]
  have hQ := hζ w
  refine posdef_of_quad (hQ.isHermitian.add ?_) fun x hx => ?_
  · unfold IsHermitian
    rw [conjTranspose_smul, (beta_herm (h.skew w)).eq]
    simp
  · rw [quad_add, quad_smul]
    have a := (quadFormTwo_pos hQ hx)
    have b := h.pos w x
    have : 0 ≤ 2 * u.im * quadFormTwo (hermitianOfSkewBlock₂ (B.map w.embedding)) x := by positivity
    linarith

theorem diag_neg {ζ : PlacewiseMatrixTwo F} (hζ : InDom ζ) (w : InfinitePlace F) (i : Fin 2) : (ζ w i i).re < 0 := by
  have := (hζ w).diag_pos (i := i)
  have h2 := (Complex.lt_def.1 this).1
  have h3 := diag_re (ζ w) i
  simp only [Complex.zero_re] at h2
  linarith

theorem std_two {B : Matrix (Fin 2) (Fin 2) F} (h : UpperRightBlockData B false) {ζ : PlacewiseMatrixTwo F} (hζ : InDom ζ) (u : ℕ → ℂ) (R : ℝ)
    (hp : ∀ m, 0 ≤ (u m).im) (hR : ∀ m, |(u m).re| ≤ R) (ht : Tendsto (fun m => (u m).im) atTop atTop) :
    IsSiegelStandardSeq (fun m => translateByMatrix ζ B (u m)) := by
  refine ⟨fun m => translate_mem_domain_of_im_nonneg h hζ (hp m), ?_, ?_⟩
  · obtain ⟨C, hC⟩ := finite_bound (F := F) fun w => ∑ i, ∑ j, (‖(ζ w - (ζ w)ᴴ) i j‖ + 2 * R * ‖B.map w.embedding i j‖)
    refine ⟨C, fun m w i j => le_trans ?_ (hC w)⟩
    unfold translateByMatrix
    rw [shift_skew _ _ (h.skew w)]
    have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR m)
    have h1 : ‖((ζ w - (ζ w)ᴴ) + ((2 * (u m).re : ℝ) : ℂ) • B.map w.embedding) i j‖ ≤
        ‖(ζ w - (ζ w)ᴴ) i j‖ + 2 * R * ‖B.map w.embedding i j‖ := by
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have : |(2 : ℝ)| * |(u m).re| ≤ 2 * R := by simpa using mul_le_mul_of_nonneg_left (hR m) (by norm_num : (0 : ℝ) ≤ 2)
      gcongr
    refine h1.trans ?_
    have nn : ∀ a b : Fin 2, 0 ≤ ‖(ζ w - (ζ w)ᴴ) a b‖ + 2 * R * ‖B.map w.embedding a b‖ := fun a b => by positivity
    calc _ ≤ ∑ j, (‖(ζ w - (ζ w)ᴴ) i j‖ + 2 * R * ‖B.map w.embedding i j‖) :=
          Finset.single_le_sum (f := fun j => ‖(ζ w - (ζ w)ᴴ) i j‖ + 2 * R * ‖B.map w.embedding i j‖)
            (fun b _ => nn i b) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, (‖(ζ w - (ζ w)ᴴ) i j‖ + 2 * R * ‖B.map w.embedding i j‖))
            (fun a _ => Finset.sum_nonneg fun b _ => nn a b) (Finset.mem_univ i)
  · intro w R'
    obtain ⟨l, hl, hlq⟩ := h.low rfl w
    have : ∀ᶠ m in atTop, R' ≤ 2 * (u m).im * l := by
      have := (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const hl
      exact this.eventually_ge_atTop R'
    filter_upwards [this] with m hm
    unfold translateByMatrix
    rw [shift_form _ _ (h.skew w)]
    have hQ := hζ w
    have hH : (-(ζ w + (ζ w)ᴴ) + ((2 * (u m).im : ℝ) : ℂ) • hermitianOfSkewBlock₂ (B.map w.embedding)).IsHermitian := by
      refine hQ.isHermitian.add ?_
      unfold IsHermitian
      rw [conjTranspose_smul, (beta_herm (h.skew w)).eq]
      simp
    refine posdef_of_quad (herm_sub_smul hH _) fun x hx => ?_
    rw [quad_sub_smul, quad_add, quad_smul]
    have a := quadFormTwo_pos hQ hx
    have b := hlq x
    have hn : 0 ≤ euclideanNormSqTwo x := by unfold euclideanNormSqTwo; positivity
    have hy := hp m
    have c1 : 2 * (u m).im * (l * euclideanNormSqTwo x) ≤ 2 * (u m).im * quadFormTwo (hermitianOfSkewBlock₂ (B.map w.embedding)) x :=
      mul_le_mul_of_nonneg_left b (by positivity)
    have c2 : R' * euclideanNormSqTwo x ≤ 2 * (u m).im * l * euclideanNormSqTwo x := mul_le_mul_of_nonneg_right hm hn
    nlinarith

theorem kl_place {B : Matrix (Fin 2) (Fin 2) F} (h : UpperRightBlockData B true) (w : InfinitePlace F) :
    (w.embedding (B 0 0)).re = 0 ∧ 0 < (w.embedding (B 0 0)).im := by
  obtain ⟨-, -, -, h0⟩ := h.kl rfl
  set b := w.embedding (B 0 0) with hb
  have hb0 : b ≠ 0 := by rw [hb]; simpa using h0
  have h1 : (B.map w.embedding)ᴴ 0 0 = (-B.map w.embedding) 0 0 := by rw [h.skew w]
  have hre : b.re = 0 := by
    simp only [conjTranspose_apply, Matrix.neg_apply, Matrix.map_apply, ← hb] at h1
    have := congrArg Complex.re h1
    simp at this
    linarith
  have hq := h.pos w ![1, 0]
  have e : quadFormTwo (hermitianOfSkewBlock₂ (B.map w.embedding)) ![1, 0] = b.im := by
    rw [quad_two]
    simp [hermitianOfSkewBlock₂, ← hb]
  rw [e] at hq
  refine ⟨hre, lt_of_le_of_ne hq fun him => hb0 ?_⟩
  exact Complex.ext hre him.symm

theorem std_one {B : Matrix (Fin 2) (Fin 2) F} (h : UpperRightBlockData B true) {ζ : PlacewiseMatrixTwo F} (hζ : InDom ζ) (u : ℕ → ℂ) (R : ℝ)
    (hp : ∀ m, 0 ≤ (u m).im) (hR : ∀ m, |(u m).re| ≤ R) (ht : Tendsto (fun m => (u m).im) atTop atTop) :
    IsKlingenStandardSeq (fun m => translateByMatrix ζ B (u m)) (fun w => ζ w 1 1) := by
  obtain ⟨b01, b10, b11, -⟩ := h.kl rfl
  have e01 : ∀ m w, translateByMatrix ζ B (u m) w 0 1 = ζ w 0 1 := fun m w => by simp [translateByMatrix, b01]
  have e10 : ∀ m w, translateByMatrix ζ B (u m) w 1 0 = ζ w 1 0 := fun m w => by simp [translateByMatrix, b10]
  have e11 : ∀ m w, translateByMatrix ζ B (u m) w 1 1 = ζ w 1 1 := fun m w => by simp [translateByMatrix, b11]
  have e00 : ∀ m w, translateByMatrix ζ B (u m) w 0 0 = ζ w 0 0 + u m * w.embedding (B 0 0) := fun m w => by simp [translateByMatrix]
  refine ⟨fun m => translate_mem_domain_of_im_nonneg h hζ (hp m), fun w => diag_neg hζ w 1, fun w => ?_, ?_, fun w => ?_⟩
  · simp only [e11]; exact tendsto_const_nhds
  · obtain ⟨C, hC⟩ := finite_bound (F := F) fun w => ‖ζ w 0 1‖ + ‖ζ w 1 0‖ + |(ζ w 0 0).im| + R * (w.embedding (B 0 0)).im
    refine ⟨C, fun m w => ?_⟩
    have hC' := hC w
    have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR m)
    obtain ⟨hr, hi⟩ := kl_place h w
    have n1 := norm_nonneg (ζ w 0 1)
    have n2 := norm_nonneg (ζ w 1 0)
    have n3 := abs_nonneg (ζ w 0 0).im
    have n4 : 0 ≤ R * (w.embedding (B 0 0)).im := by positivity
    refine ⟨by rw [e01]; linarith, by rw [e10]; linarith, ?_⟩
    rw [e00, Complex.add_im, Complex.mul_im, hr, mul_zero, add_zero]
    have : |(u m).re * (w.embedding (B 0 0)).im| ≤ R * (w.embedding (B 0 0)).im := by
      rw [abs_mul, abs_of_pos hi]
      exact mul_le_mul_of_nonneg_right (hR m) hi.le
    have := abs_add_le (ζ w 0 0).im ((u m).re * (w.embedding (B 0 0)).im)
    linarith
  · obtain ⟨hr, hi⟩ := kl_place h w
    have e : ∀ m, (translateByMatrix ζ B (u m) w 0 0).re = (ζ w 0 0).re + -((u m).im * (w.embedding (B 0 0)).im) := by
      intro m
      rw [e00, Complex.add_re, Complex.mul_re, hr]; ring
    simp only [e]
    exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp (ht.atTop_mul_const hi))

theorem std_arc {B : Matrix (Fin 2) (Fin 2) F} {one : Bool} (h : UpperRightBlockData B one) {ζ : PlacewiseMatrixTwo F} (hζ : InDom ζ) (u : ℕ → ℂ) (R : ℝ)
    (hp : ∀ m, 0 ≤ (u m).im) (hR : ∀ m, |(u m).re| ≤ R) (ht : Tendsto (fun m => (u m).im) atTop atTop) :
    ∃ δ : BoundaryDatum F, IsStandardSeq (fun m => translateByMatrix ζ B (u m)) δ := by
  cases one
  · exact ⟨none, std_two h hζ u R hp hR ht⟩
  · exact ⟨some _, std_one h hζ u R hp hR ht⟩

end SemidefiniteMonodromy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace SemidefiniteMonodromy
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem quad_beta (B : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    quadFormTwo (hermitianOfSkewBlock₂ B) x = (star x ⬝ᵥ B *ᵥ x).im := by
  unfold quadFormTwo hermitianOfSkewBlock₂
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp

theorem mulVec_bas (M : Matrix RankFourIndex RankFourIndex F) (i j : RankFourIndex) : (M *ᵥ bas j) i = M i j := by
  simp [bas]

def lowerHalfVector (x : Fin 2 → ℂ) : RankFourIndex → ℂ := Sum.elim 0 x
def antidiagonalVector (x : Fin 2 → ℂ) : RankFourIndex → ℂ := Sum.elim (-x) x

theorem blk_mul {R : Type} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R) (v : RankFourIndex → R) :
    (fromBlocks 0 B 0 0 : Matrix RankFourIndex RankFourIndex R) *ᵥ v = Sum.elim (B *ᵥ (fun i => v (Sum.inr i))) 0 := by
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [mulVec, dotProduct, Fintype.sum_sum_type]

theorem hC_low (B : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    hC (lowerHalfVector x) ((fromBlocks 0 B 0 0 : Matrix RankFourIndex RankFourIndex ℂ) *ᵥ lowerHalfVector x) = star x ⬝ᵥ B *ᵥ x := by
  rw [blk_mul, hC_expand]
  simp [lowerHalfVector, dotProduct, Fin.sum_univ_two]

theorem form_antidiagonalVector_block (B : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    hC (antidiagonalVector x) ((fromBlocks 0 B 0 0 : Matrix RankFourIndex RankFourIndex ℂ) *ᵥ antidiagonalVector x) = star x ⬝ᵥ B *ᵥ x := by
  rw [blk_mul, hC_expand]
  simp [antidiagonalVector, dotProduct, Fin.sum_univ_two]

theorem re_form_antidiagonalVector_self_neg (x : Fin 2 → ℂ) (hx : x ≠ 0) : (hC (antidiagonalVector x) (antidiagonalVector x)).re < 0 := by
  rw [hC_expand]
  have h : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    by_contra h0
    apply hx
    have a0 : ‖x 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    have a1 : ‖x 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    funext i
    fin_cases i
    · simpa using a0
    · simpa using a1
  have e : ∀ c : ℂ, (star c * c).re = ‖c‖ ^ 2 := fun c => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [antidiagonalVector, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, star_neg, neg_mul, mul_neg, Complex.add_re, Complex.neg_re, e]
  linarith

theorem blk_of {E : Matrix RankFourIndex RankFourIndex F} (h : IsUnitaryMonodromy₂ E) (one : Bool) (hW : ∀ v, E *ᵥ v ∈ standardIsotropicSubspace₂ F one)
    (hS : ∀ v ∈ standardIsotropicSubspace₂ F one, ∃ x, E *ᵥ x = v) (wt : InfinitePlace F) :
    ∃ B : Matrix (Fin 2) (Fin 2) F, E = fromBlocks 0 B 0 0 ∧ UpperRightBlockData B one := by
  have low2 : ∀ v i, (E *ᵥ v) (Sum.inr i) = 0 := by
    intro v i
    have := mem_low (hW v)
    fin_cases i
    · exact this.1
    · exact this.2
  have kill : ∀ i, E *ᵥ bas (Sum.inl i) = 0 := by
    intro i
    refine h.ker wt _ ?_
    rw [hC_bas_inl]
    simp [embedVector₂, low2]
  have row0 : ∀ i j, E (Sum.inr i) j = 0 := by
    intro i j
    rw [← mulVec_bas E]; exact low2 _ _
  have col0 : ∀ i j, E i (Sum.inl j) = 0 := by
    intro i j
    have := congrFun (kill j) i
    rwa [mulVec_bas] at this
  set B := E.toBlocks₁₂ with hB
  have hEB : E = fromBlocks 0 B 0 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [hB, toBlocks₁₂, row0, col0]
  have hmap : ∀ w : InfinitePlace F, E.map w.embedding = fromBlocks 0 (B.map w.embedding) 0 0 := by
    intro w
    rw [hEB, fromBlocks_map]
    simp
  have skew : ∀ w : InfinitePlace F, (B.map w.embedding)ᴴ = -B.map w.embedding := by
    intro w
    have := h.skew w
    rw [hmap w] at this
    unfold Sfm at this
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at this
    ext i j
    have e := congrFun (congrFun this (Sum.inr i)) (Sum.inr j)
    simpa using e
  have pos : ∀ (w : InfinitePlace F) x, 0 ≤ quadFormTwo (hermitianOfSkewBlock₂ (B.map w.embedding)) x := by
    intro w x
    by_cases hx : x = 0
    · simp [hx, quadFormTwo]
    have := pos_vec (h.skew w) (h.sq w) (h.neg w) (antidiagonalVector x) (re_form_antidiagonalVector_self_neg x hx)
    rw [hmap w, form_antidiagonalVector_block, ← quad_beta] at this
    exact this
  have zero_of : ∀ (w : InfinitePlace F) x, quadFormTwo (hermitianOfSkewBlock₂ (B.map w.embedding)) x = 0 → B.map w.embedding *ᵥ x = 0 := by
    intro w x hq
    rw [quad_beta] at hq
    have hr := im_form (h.skew w) (lowerHalfVector x)
    rw [hmap w, hC_low] at hr
    have h0 : hC (lowerHalfVector x) (E.map w.embedding *ᵥ lowerHalfVector x) = 0 := by
      rw [hmap w, hC_low]; exact Complex.ext hr hq
    have := ker_of (h.skew w) (h.sq w) (h.neg w) _ h0
    rw [hmap w, blk_mul] at this
    funext i
    simpa [lowerHalfVector] using congrFun this (Sum.inl i)
  refine ⟨B, hEB, skew, pos, ?_, ?_⟩
  · rintro rfl w
    refine pos_low _ fun x hx => lt_of_le_of_ne (pos w x) fun hq => hx ?_
    have hBx := zero_of w x hq.symm
    have ha : ∀ j : Fin 2, ∃ a, E *ᵥ a = bas (Sum.inl j) := fun j => hS _ (by
      rw [mem_two]; simp [bas])
    choose a ha using ha
    set Cm : Matrix (Fin 2) (Fin 2) F := Matrix.of fun k j => a j (Sum.inr k) with hCm
    have hBC : B * Cm = 1 := by
      ext i j
      have := congrFun (ha j) (Sum.inl i)
      rw [hEB, blk_mul] at this
      simp only [Sum.elim_inl] at this
      rw [Matrix.mul_apply, one_apply]
      simp only [mulVec, dotProduct, bas, Pi.single_apply, Sum.inl.injEq] at this
      simpa [hCm] using this
    have hCB : Cm * B = 1 := mul_eq_one_comm.mp hBC
    have : Cm.map w.embedding * B.map w.embedding = 1 := by
      rw [← Matrix.map_mul, hCB, Matrix.map_one _ (map_zero _) (map_one _)]
    calc x = (Cm.map w.embedding * B.map w.embedding) *ᵥ x := by rw [this, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, hBx, mulVec_zero]
  · rintro rfl
    have r1 : ∀ j, E (Sum.inl 1) j = 0 := by
      intro j
      rw [← mulVec_bas E]
      exact ((mem_one _).1 (hW _)).1
    have k2 : E *ᵥ bas (Sum.inr 1) = 0 := h.ker wt _ (by
      rw [hC_bas_inr]
      simp [embedVector₂, ((mem_one _).1 (hW (bas (Sum.inr 1)))).1])
    have c1 : E (Sum.inl 0) (Sum.inr 1) = 0 := by
      have := congrFun k2 (Sum.inl 0)
      rwa [mulVec_bas] at this
    have b01 : B 0 1 = 0 := c1
    refine ⟨b01, r1 _, r1 _, fun h00 => ?_⟩
    obtain ⟨a, ha⟩ := hS (bas (Sum.inl 0)) (by rw [MajorantStandardSequence.mem_one]; simp [bas])
    have := congrFun ha (Sum.inl 0)
    rw [hEB, blk_mul] at this
    simp [mulVec, dotProduct, Fin.sum_univ_two, h00, b01, bas] at this

end SemidefiniteMonodromy
end UniformisedCompactification
end
end
