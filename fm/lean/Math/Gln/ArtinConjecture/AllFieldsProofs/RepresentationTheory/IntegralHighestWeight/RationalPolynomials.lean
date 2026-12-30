import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.BorelWeil.Statement
set_option autoImplicit false
noncomputable section
open Matrix
namespace ArtinAllFieldsLemmas.RationalPolynomialFunctions

variable {N : ℕ}

def RatPol (f : GL (Fin N) ℂ → ℂ) : Prop :=
  ∃ (D : ℕ) (P : MvPolynomial (Fin N × Fin N) ℚ), ∀ x : GL (Fin N) ℂ,
    f x * x.val.det ^ D = MvPolynomial.aeval (fun z => x.val z.1 z.2) P

theorem RatPol.of_eq {f g : GL (Fin N) ℂ → ℂ} (h : RatPol f) (e : ∀ x, g x = f x) : RatPol g := by
  obtain ⟨D, P, hP⟩ := h
  exact ⟨D, P, fun x => by rw [e x]; exact hP x⟩

theorem RatPol.const (q : ℚ) : RatPol (fun _ : GL (Fin N) ℂ => (q : ℂ)) :=
  ⟨0, MvPolynomial.C q, fun x => by simp⟩

theorem RatPol.mul {f g : GL (Fin N) ℂ → ℂ} (hf : RatPol f) (hg : RatPol g) : RatPol (fun x => f x * g x) := by
  obtain ⟨D, P, hP⟩ := hf
  obtain ⟨D', P', hP'⟩ := hg
  exact ⟨D + D', P * P', fun x => by rw [map_mul, ← hP x, ← hP' x, pow_add]; ring⟩

theorem det_ne (x : GL (Fin N) ℂ) : x.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero

def rationalDetPoly : MvPolynomial (Fin N × Fin N) ℚ := (Matrix.of fun i j => MvPolynomial.X (i, j)).det

theorem aeval_rationalDetPoly (a : Fin N × Fin N → ℂ) :
    MvPolynomial.aeval a (rationalDetPoly (N := N)) = (Matrix.of fun i j => a (i, j)).det := by
  rw [rationalDetPoly, AlgHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply]

theorem RatPol.add {f g : GL (Fin N) ℂ → ℂ} (hf : RatPol f) (hg : RatPol g) : RatPol (fun x => f x + g x) := by
  obtain ⟨D, P, hP⟩ := hf
  obtain ⟨D', P', hP'⟩ := hg
  refine ⟨D + D', P * rationalDetPoly ^ D' + P' * rationalDetPoly ^ D, fun x => ?_⟩
  simp only [map_add, map_mul, map_pow, aeval_rationalDetPoly, ← hP x, ← hP' x, pow_add]
  show _ = f x * x.val.det ^ D * x.val.det ^ D' + g x * x.val.det ^ D' * x.val.det ^ D
  ring

theorem RatPol.sum {κ : Type} (s : Finset κ) {f : κ → GL (Fin N) ℂ → ℂ} (hf : ∀ i ∈ s, RatPol (f i)) :
    RatPol (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact (RatPol.const 0).of_eq fun x => by simp
  | @insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).of_eq
      fun x => by simp [Finset.sum_insert ha]

def rationalToComplexGL : GL (Fin N) ℚ →* GL (Fin N) ℂ := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℂ)

theorem RatPol.at_rat {f : GL (Fin N) ℂ → ℂ} (hf : RatPol f) (h : GL (Fin N) ℚ) : ∃ q : ℚ, f (rationalToComplexGL h) = q := by
  obtain ⟨D, P, hP⟩ := hf
  refine ⟨MvPolynomial.eval (fun z => h.val z.1 z.2) P / h.val.det ^ D, ?_⟩
  have hd : (rationalToComplexGL h).val.det = (h.val.det : ℂ) := by
    show (h.val.map (algebraMap ℚ ℂ)).det = _
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_ratCast]
  have h1 := hP (rationalToComplexGL h)
  have h2 : MvPolynomial.aeval (fun z => (rationalToComplexGL h).val z.1 z.2) P = ((MvPolynomial.eval (fun z => h.val z.1 z.2) P : ℚ) : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ), MvPolynomial.aeval_def, ← MvPolynomial.eval₂_id, MvPolynomial.eval₂_comp_left,
      RingHom.comp_id]
    rfl
  rw [Rat.cast_div, Rat.cast_pow, ← h2, ← h1, ← hd, mul_div_assoc, div_self (pow_ne_zero _ (det_ne _)), mul_one]

theorem RatPol.transl {f : GL (Fin N) ℂ → ℂ} (hf : RatPol f) (h k : GL (Fin N) ℚ) :
    RatPol (fun x => f (rationalToComplexGL h * x * rationalToComplexGL k)) := by
  obtain ⟨D, P, hP⟩ := hf
  let S : Fin N × Fin N → MvPolynomial (Fin N × Fin N) ℚ := fun z =>
    (h.val.map MvPolynomial.C * (Matrix.of fun i j => MvPolynomial.X (i, j)) * k.val.map MvPolynomial.C :
      Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℚ)) z.1 z.2
  refine ⟨D, MvPolynomial.C ((h.val.det * k.val.det)⁻¹ ^ D) * MvPolynomial.bind₁ S P, fun x => ?_⟩
  have hS : (fun z => MvPolynomial.aeval (fun z => x.val z.1 z.2) (S z)) = fun z => (rationalToComplexGL h * x * rationalToComplexGL k).val z.1 z.2 := by
    funext z
    simp [S, Matrix.mul_apply, rationalToComplexGL, Matrix.GeneralLinearGroup.map]
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_bind₁, hS, ← hP]
  have hd : (rationalToComplexGL h * x * rationalToComplexGL k).val.det = (h.val.det : ℂ) * x.val.det * (k.val.det : ℂ) := by
    show ((h.val.map (algebraMap ℚ ℂ)) * x.val * (k.val.map (algebraMap ℚ ℂ))).det = _
    rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      ← RingHom.map_det, eq_ratCast, eq_ratCast]
  have h1 : (h.val.det : ℂ) ≠ 0 := by exact_mod_cast ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
  have h2 : (k.val.det : ℂ) ≠ 0 := by exact_mod_cast ((Matrix.isUnit_iff_isUnit_det _).1 k.isUnit).ne_zero
  rw [hd, eq_ratCast]
  generalize h.val.det = a at h1 ⊢
  generalize k.val.det = c at h2 ⊢
  push_cast
  simp only [mul_pow, inv_pow]
  field_simp

def chi (c : Fin N → ℤ) (b : Matrix (Fin N) (Fin N) ℂ) : ℂ := ∏ j, b j j ^ c j

def Lo (b : Matrix (Fin N) (Fin N) ℂ) : Prop := ∀ i j, i < j → b i j = 0
def Up (b : Matrix (Fin N) (Fin N) ℂ) : Prop := b.BlockTriangular id

theorem diag_ne {b : GL (Fin N) ℂ} (h : Up b.val ∨ Lo b.val) (j : Fin N) : b.val j j ≠ 0 := by
  have hd : b.val.det = ∏ i, b.val i i := by
    rcases h with h | h
    · exact Matrix.det_of_upperTriangular h
    · exact Matrix.det_of_lowerTriangular _ (fun i j hij => h i j hij)
  have h0 := det_ne b
  rw [hd] at h0
  exact Finset.prod_ne_zero_iff.1 h0 j (Finset.mem_univ j)

def Good (c : Fin N → ℤ) : Prop :=
  ∃ f : GL (Fin N) ℂ → ℂ, RatPol f ∧ f 1 = 1 ∧ (∀ x b : GL (Fin N) ℂ, Up b.val → f (x * b) = chi c b.val * f x) ∧
    ∀ b x : GL (Fin N) ℂ, Lo b.val → f (b * x) = chi c b.val * f x

theorem Good.add {c c' : Fin N → ℤ} (h : Good c) (h' : Good c') : Good (fun j => c j + c' j) := by
  obtain ⟨f, hf, f1, fu, fl⟩ := h
  obtain ⟨g, hg, g1, gu, gl⟩ := h'
  refine ⟨fun x => f x * g x, hf.mul hg, by simp [f1, g1], fun x b hb => ?_, fun b x hb => ?_⟩
  · have e : chi (fun j => c j + c' j) b.val = chi c b.val * chi c' b.val := by
      simp only [chi, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => zpow_add₀ (diag_ne (Or.inl hb) j) _ _
    simp only [fu x b hb, gu x b hb, e]; ring
  · have e : chi (fun j => c j + c' j) b.val = chi c b.val * chi c' b.val := by
      simp only [chi, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => zpow_add₀ (diag_ne (Or.inr hb) j) _ _
    simp only [fl b x hb, gl b x hb, e]; ring

theorem Good.nsmul {c : Fin N → ℤ} (h : Good c) (n : ℕ) : Good (fun j => (n : ℤ) * c j) := by
  induction n with
  | zero => exact ⟨fun _ => 1, (RatPol.const 1).of_eq (fun _ => by simp), rfl, fun x b _ => by simp [chi],
      fun b x _ => by simp [chi]⟩
  | succ n ih => convert ih.add h using 2; push_cast; ring

theorem good_det (z : ℤ) : Good (fun _ : Fin N => z) := by
  refine ⟨fun x => x.val.det ^ z, ?_, by simp, fun x b hb => ?_, fun b x hb => ?_⟩
  · refine ⟨(-z).toNat, rationalDetPoly ^ z.toNat, fun x => ?_⟩
    rw [map_pow, aeval_rationalDetPoly]
    show x.val.det ^ z * x.val.det ^ (-z).toNat = x.val.det ^ z.toNat
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (det_ne x)]
    congr 1
    omega
  · simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, mul_zpow, Matrix.det_of_upperTriangular hb, chi,
      Finset.prod_zpow]
    ring
  · simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, mul_zpow,
      Matrix.det_of_lowerTriangular _ (fun i j hij => hb i j hij), chi, Finset.prod_zpow]

theorem prod_lt {k : ℕ} (hk : k ≤ N) (b : Fin N → ℂ) :
    ∏ j : Fin N, b j ^ (if (j : ℕ) < k then (1 : ℤ) else 0) = ∏ i : Fin k, b (Fin.castLE hk i) := by
  refine (Fintype.prod_of_injective (Fin.castLE hk) (Fin.castLE_injective hk) _ _ (fun j hj => ?_) fun i => ?_).symm
  · rw [if_neg fun h => hj ⟨⟨j, h⟩, Fin.ext rfl⟩, zpow_zero]
  · rw [if_pos (by simp), zpow_one]

theorem good_minor {k : ℕ} (hk : k ≤ N) : Good (fun j : Fin N => if (j : ℕ) < k then (1 : ℤ) else 0) := by
  let e := Fin.castLE hk
  refine ⟨fun x => (x.val.submatrix e e).det, ?_, ?_, fun x b hb => ?_, fun b x hb => ?_⟩
  · refine ⟨0, (Matrix.of fun i j : Fin k => MvPolynomial.X (e i, e j)).det, fun x => ?_⟩
    simp only [AlgHom.map_det, pow_zero, mul_one]
    congr 1
    ext i j
    simp [Matrix.map_apply]
  · simp [Matrix.submatrix_one _ (Fin.castLE_injective hk), e]
  · have h1 : (x * b).val.submatrix e e = x.val.submatrix e e * b.val.submatrix e e := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
      refine (Fintype.sum_of_injective e (Fin.castLE_injective hk) _ _ (fun l hl => ?_) fun l => rfl).symm
      rw [hb (i := l) (j := e j), mul_zero]
      show e j < l
      rw [Fin.lt_def]
      by_contra hc
      exact hl ⟨⟨l, lt_of_le_of_lt (not_lt.1 hc) j.isLt⟩, Fin.ext rfl⟩
    have h2 : (b.val.submatrix e e).BlockTriangular id := fun i j hij => hb hij
    simp only [h1, Matrix.det_mul, Matrix.det_of_upperTriangular h2, chi, prod_lt hk, Matrix.submatrix_apply, e]
    ring
  · have h1 : (b * x).val.submatrix e e = b.val.submatrix e e * x.val.submatrix e e := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
      refine (Fintype.sum_of_injective e (Fin.castLE_injective hk) _ _ (fun l hl => ?_) fun l => rfl).symm
      rw [hb (e i) l, zero_mul]
      rw [Fin.lt_def]
      by_contra hc
      exact hl ⟨⟨l, lt_of_le_of_lt (not_lt.1 hc) i.isLt⟩, Fin.ext rfl⟩
    have h2 : ∀ i j : Fin k, i < j → b.val.submatrix e e i j = 0 := fun i j hij => hb _ _ hij
    simp only [h1, Matrix.det_mul, Matrix.det_of_lowerTriangular _ (fun i j hij => h2 i j hij), chi, prod_lt hk,
      Matrix.submatrix_apply, e]

theorem good_anti {n : ℕ} (c : Fin (n + 1) → ℤ) (hc : Antitone c) : Good c := by
  have key : ∀ i : Fin (n + 1), Good (fun j => c (max i j)) := by
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      convert good_det (N := n + 1) (c (Fin.last n)) using 2 with j
      rw [max_eq_left (Fin.le_last j)]
    | cast i ih =>
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (hc (Fin.castSucc_le_succ i)))
      convert ih.add ((good_minor (N := n + 1) (k := (i : ℕ) + 1) (by omega)).nsmul m) using 2 with j
      rw [← hm]
      by_cases hj : (j : ℕ) < (i : ℕ) + 1
      · rw [max_eq_left (Fin.le_def.2 (by simp only [Fin.val_castSucc]; omega)),
          max_eq_left (Fin.le_def.2 (by simp only [Fin.val_succ]; omega)), if_pos hj]
        ring
      · rw [max_eq_right (Fin.le_def.2 (by simp only [Fin.val_castSucc]; omega)),
          max_eq_right (Fin.le_def.2 (by simp only [Fin.val_succ]; omega)), if_neg hj]
        ring
  convert key 0 using 2 with j
  rw [max_eq_right (Fin.zero_le j)]

end ArtinAllFieldsLemmas.RationalPolynomialFunctions
