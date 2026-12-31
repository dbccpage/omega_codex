import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.Steps
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5_l2d
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

def tl (m s : ℕ) (h : m + s ≤ N) (a : Fin s) : Fin N := ⟨m + a.val, by omega⟩

lemma tl_injective (m s : ℕ) (h : m + s ≤ N) : Function.Injective (tl m s h) := by
  intro a b hab
  simp only [tl, Fin.mk.injEq] at hab
  exact Fin.ext (by omega)

def T (b : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) : ℂ := ∏ i : Fin N, if m ≤ i.val then b i i else 1

lemma det_tail_submatrix {b : Matrix (Fin N) (Fin N) ℂ} (hb : b.BlockTriangular id) (m s : ℕ) (h : m + s = N) :
    (b.submatrix (tl m s h.le) (tl m s h.le)).det = T b m := by
  have ht : (b.submatrix (tl m s h.le) (tl m s h.le)).IsUpperTriangular := fun i j hij => hb (by
    simp only [id_eq, tl, Fin.mk_lt_mk] at hij ⊢
    exact Nat.add_lt_add_left hij m)
  rw [Matrix.det_of_isUpperTriangular ht]
  refine Fintype.prod_of_injective _ (tl_injective m s h.le) _ _ ?_ ?_
  · intro i hi
    rw [if_neg]
    intro hle
    exact hi ⟨⟨i.val - m, by omega⟩, Fin.ext (by simp only [tl]; omega)⟩
  · intro a
    simp [tl]

lemma submatrix_tail_mul {ι : Type} {b : Matrix (Fin N) (Fin N) ℂ} (hb : b.BlockTriangular id) (h' : Matrix (Fin N) (Fin N) ℂ)
    (m s : ℕ) (h : m + s = N) (c : ι → Fin N) :
    (b * h').submatrix (tl m s h.le) c
      = b.submatrix (tl m s h.le) (tl m s h.le) * h'.submatrix (tl m s h.le) c := by
  ext a q
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective _ (tl_injective m s h.le) _ _ ?_ (fun _ => rfl)
  intro i hi
  have h0 : i < tl m s h.le a → b (tl m s h.le a) i = 0 := fun hlt => hb hlt
  rw [h0 ?_, zero_mul]
  by_contra hle
  have hle' : m + a.val ≤ i.val := by simpa [tl, Fin.le_def] using not_lt.1 hle
  exact hi ⟨⟨i.val - m, by omega⟩, Fin.ext (by simp only [tl]; omega)⟩

lemma lowLeft_eq (h : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) (hj : j ≤ N) :
    ArtinGalois.KA.lowLeft h j hj = (h.submatrix (tl (N - j) j (by omega)) (fun q : Fin j => (⟨q.val, by omega⟩ : Fin N))).det :=
  rfl

lemma dMin_eq (p : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) (hj : j ≤ N) :
    ArtinGalois.KA.dMin p j hj = (p.submatrix (tl j (N - j) (by omega)) (tl j (N - j) (by omega))).det :=
  rfl

lemma lowLeft_mul {b : Matrix (Fin N) (Fin N) ℂ} (hb : b.BlockTriangular id) (g : Matrix (Fin N) (Fin N) ℂ) (j : ℕ)
    (hj : j ≤ N) : ArtinGalois.KA.lowLeft (b * g) j hj = T b (N - j) * ArtinGalois.KA.lowLeft g j hj := by
  rw [lowLeft_eq, lowLeft_eq, submatrix_tail_mul hb g (N - j) j (by omega), Matrix.det_mul, det_tail_submatrix hb (N - j) j (by omega)]

lemma dMin_mul {b : Matrix (Fin N) (Fin N) ℂ} (hb : b.BlockTriangular id) (g : Matrix (Fin N) (Fin N) ℂ) (j : ℕ)
    (hj : j ≤ N) : (ArtinGalois.KA.dMin ((b * g) * (b * g)ᴴ) j hj).re
      = ‖T b j‖ ^ 2 * (ArtinGalois.KA.dMin (g * gᴴ) j hj).re := by
  have h : j + (N - j) = N := by omega
  have h1 : (b * g) * (b * g)ᴴ = b * (b * (g * gᴴ))ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [dMin_eq, dMin_eq, h1, submatrix_tail_mul hb _ j (N - j) h, ← Matrix.conjTranspose_submatrix, submatrix_tail_mul hb _ j (N - j) h,
    Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_mul, det_tail_submatrix hb j (N - j) h, star_mul', ← mul_assoc]
  change (T b j * conj (T b j) * conj _).re = _
  rw [Complex.mul_conj, Complex.re_ofReal_mul, Complex.conj_re, Complex.normSq_eq_norm_sq]

lemma lowLeft_full (h : Matrix (Fin N) (Fin N) ℂ) (s : ℕ) (hs : s ≤ N) (he : s = N) :
    ArtinGalois.KA.lowLeft h s hs = h.det := by
  subst he
  rw [lowLeft_eq]
  congr 1
  ext a q
  simp [tl]

lemma dMin_pos {g : Matrix (Fin N) (Fin N) ℂ} (hg : IsUnit g.det) (j : ℕ) (hj : j ≤ N) :
    0 < (ArtinGalois.KA.dMin (g * gᴴ) j hj).re := by
  open scoped ComplexOrder in
  have hu : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).2 hg
  open scoped ComplexOrder in
  have hp : (g * gᴴ).PosDef :=
    Matrix.PosDef.mul_conjTranspose_self g (Matrix.vecMul_injective_of_isUnit hu)
  open scoped ComplexOrder in
  have hd := (hp.submatrix (tl_injective j (N - j) (by omega))).det_pos
  rw [dMin_eq]
  open scoped ComplexOrder in
  exact (Complex.pos_iff.1 hd).1

def ae (l : Fin N → ℤ) (j : Fin N) : ℤ := if 0 < j.val then -1 - (l j - l ⟨j.val - 1, by omega⟩) else 0

def ee (l : Fin N → ℤ) (m : Fin N) : ℤ :=
  if 0 < m.val then 2 * (l m - l ⟨m.val - 1, by omega⟩) else 2 * l m

lemma vec_eq (l : Fin N → ℤ) (h : Matrix (Fin N) (Fin N) ℂ) :
    ArtinGalois.KA.vec l h = (∏ j : Fin N, ArtinGalois.KA.lowLeft h (j.val + 1) j.isLt ^ ee l j.rev) *
      ∏ j : Fin N, (((ArtinGalois.KA.dMin (h * hᴴ) j.val j.isLt.le).re : ℝ) : ℂ) ^ ae l j := by
  unfold ArtinGalois.KA.vec ArtinGalois.KA.qq
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    unfold ee
    simp only [Fin.val_rev]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · congr 2; ext; simp; omega
  · refine Finset.prod_congr rfl fun j _ => ?_
    unfold ae
    split_ifs with h1
    · rw [← Complex.ofReal_zpow, ← Real.rpow_intCast]
      push_cast
      rfl
    · simp

def vv (l : Fin N → ℤ) (c : ℤ) (g : Matrix (Fin N) (Fin N) ℂ) : ℂ := ArtinGalois.KA.vec l g * (‖g.det‖ : ℂ) ^ c

lemma sum_le (f : Fin N → ℤ) (F : Fin N → ℤ) (h0 : ∀ i : Fin N, i.val = 0 → F i = f i)
    (hs : ∀ i j : Fin N, j.val + 1 = i.val → F i = F j + f i) :
    ∀ i : Fin N, (∑ m : Fin N, if m.val ≤ i.val then f m else 0) = F i := by
  intro i
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero =>
    rw [h0 _ rfl, Finset.sum_eq_single (⟨0, hn⟩ : Fin N)]
    · simp
    · intro m _ hm
      rw [if_neg]
      intro hle
      exact hm (Fin.ext (by simpa using hle))
    · simp
  | succ n ih =>
    rw [hs ⟨n + 1, hn⟩ ⟨n, by omega⟩ rfl, ← ih (by omega)]
    have : ∀ m : Fin N, (if m.val ≤ n + 1 then f m else 0)
        = (if m.val ≤ n then f m else 0) + (if m = (⟨n + 1, hn⟩ : Fin N) then f m else 0) := by
      intro m
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl (fun m _ => this m), Finset.sum_add_distrib]
    simp

lemma zpow_sum_eq {x : ℂ} (hx : x ≠ 0) {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

lemma prod_T (x : Fin N → ℂ) (hx : ∀ i, x i ≠ 0) (f F : Fin N → ℤ)
    (hF : ∀ i : Fin N, (∑ m : Fin N, if m.val ≤ i.val then f m else 0) = F i) :
    (∏ m : Fin N, (∏ i : Fin N, if m.val ≤ i.val then x i else 1) ^ f m) = ∏ i : Fin N, x i ^ F i := by
  simp_rw [← Finset.prod_zpow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hF i, zpow_sum_eq (hx i)]
  refine Finset.prod_congr rfl fun m _ => ?_
  split_ifs <;> simp

lemma one_ne (b : Matrix (Fin N) (Fin N) ℂ) (hb : b.BlockTriangular id) (hu : IsUnit b.det) (i : Fin N) :
    b i i ≠ 0 := by
  intro h
  apply hu.ne_zero
  rw [Matrix.det_of_isUpperTriangular hb]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h

lemma scalar (x : ℂ) (hx : x ≠ 0) (L K a : ℤ) (n i : ℕ) (ha : a = -(i : ℤ) - (L - K)) :
    x ^ (2 * L) * (((‖x‖ : ℂ) ^ 2) ^ a) * (‖x‖ : ℂ) ^ ((n : ℤ) - 1 - 2 * K)
      = (x / conj x) ^ L * (‖x‖ : ℂ) ^ ((n : ℂ) - 1 - 2 * (i : ℂ)) := by
  have hr : (‖x‖ : ℂ) ≠ 0 := by simpa using hx
  have hc : x / conj x = x ^ (2 : ℤ) * (‖x‖ : ℂ) ^ (-2 : ℤ) := by
    have h : x * conj x = (‖x‖ : ℂ) ^ 2 := by rw [Complex.mul_conj']
    have hcx : conj x ≠ 0 := by simpa using hx
    rw [_root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, ← h]
    field_simp
  have hcast : (n : ℂ) - 1 - 2 * (i : ℂ) = (((n : ℤ) - 1 - 2 * (i : ℤ) : ℤ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.cpow_intCast, hc, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc, mul_assoc,
    ← zpow_natCast (‖x‖ : ℂ) 2, ← _root_.zpow_mul, ← zpow_add₀ hr, ← zpow_add₀ hr]
  congr 2
  subst ha
  push_cast
  ring

lemma vv_mem_principalSeries (l : Fin N → ℤ) (hN : 0 < N) :
    ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries l (vv l ((N : ℤ) - 1 - 2 * l ⟨0, hN⟩)) := by
  intro b g hb hu _
  set c : ℤ := (N : ℤ) - 1 - 2 * l ⟨0, hN⟩ with hc
  have hx := one_ne b hb hu
  have hq : (∏ m : Fin N, T b m.val ^ ee l m) = ∏ i : Fin N, b i i ^ (2 * l i) := by
    refine prod_T (fun i => b i i) hx _ _ (sum_le _ _ ?_ ?_)
    · intro i hi; simp [ee, hi]
    · intro i j hij
      have : (⟨i.val - 1, by omega⟩ : Fin N) = j := Fin.ext (by simp; omega)
      simp only [ee, if_pos (show 0 < i.val by omega), this]
      ring
  have hd : (∏ m : Fin N, ((‖T b m.val‖ : ℂ) ^ 2) ^ ae l m)
      = ∏ i : Fin N, ((‖b i i‖ : ℂ) ^ 2) ^ (-(i.val : ℤ) - (l i - l ⟨0, hN⟩)) := by
    refine Eq.trans ?_ (prod_T (fun i => (‖b i i‖ : ℂ) ^ 2) (fun i => by simpa using hx i) _ _ (sum_le (ae l) _ ?_ ?_))
    · refine Finset.prod_congr rfl fun m _ => ?_
      congr 1
      unfold T
      rw [norm_prod, Complex.ofReal_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · intro i hi
      have : i = ⟨0, hN⟩ := Fin.ext hi
      subst this
      simp [ae]
    · intro i j hij
      have : (⟨i.val - 1, by omega⟩ : Fin N) = j := Fin.ext (by simp; omega)
      simp only [ae, if_pos (show 0 < i.val by omega), this]
      omega
  have hdet : ((‖b.det‖ : ℂ)) ^ c = ∏ i : Fin N, (‖b i i‖ : ℂ) ^ c := by
    rw [Matrix.det_of_isUpperTriangular hb, norm_prod, Complex.ofReal_prod, Finset.prod_zpow]
  have key : (∏ m : Fin N, T b m.val ^ ee l m) * (∏ m : Fin N, ((‖T b m.val‖ : ℂ) ^ 2) ^ ae l m) * (‖b.det‖ : ℂ) ^ c
      = ∏ j : Fin N, (b j j / conj (b j j)) ^ l j * ((‖b j j‖ : ℂ) ^ ((N : ℂ) - 1 - 2 * j.val)) := by
    rw [hq, hd, hdet, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => scalar _ (hx j) _ _ _ _ _ rfl
  have hrev : (∏ j : Fin N, T b (N - (j.val + 1)) ^ ee l j.rev) = ∏ m : Fin N, T b m.val ^ ee l m :=
    Fintype.prod_equiv Fin.revPerm _ _ (fun j => by simp [Fin.val_rev])
  rw [← key, ← hrev]
  unfold vv
  rw [vec_eq, vec_eq, Matrix.det_mul, norm_mul, Complex.ofReal_mul, mul_zpow]
  simp_rw [lowLeft_mul hb, dMin_mul hb, Complex.ofReal_mul, Complex.ofReal_pow, mul_zpow, Finset.prod_mul_distrib]
  ring

end ArtinGaloisProofs.a5_l2d
