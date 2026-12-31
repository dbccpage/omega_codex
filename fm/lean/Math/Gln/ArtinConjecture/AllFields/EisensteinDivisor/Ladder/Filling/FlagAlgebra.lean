import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagFilling
open Gal IsLocalRing Finset
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {t : Fin n → R} {up : Bool}

@[ext] structure CentreCoordinate (t : R) where val : R

instance (t : R) : Mul (CentreCoordinate t) := ⟨fun a b => ⟨a.1 + b.1 - t * a.1 * b.1⟩⟩
instance (t : R) : One (CentreCoordinate t) := ⟨⟨0⟩⟩
@[simp] theorem CentreCoordinate.val_mul {t : R} (a b : CentreCoordinate t) : (a * b).1 = a.1 + b.1 - t * a.1 * b.1 := rfl
@[simp] theorem CentreCoordinate.val_one {t : R} : (1 : CentreCoordinate t).1 = 0 := rfl
instance (t : R) : CommMonoid (CentreCoordinate t) where
  mul_assoc _ _ _ := by ext; simp only [CentreCoordinate.val_mul]; ring
  mul_comm _ _ := by ext; simp only [CentreCoordinate.val_mul]; ring
  one_mul _ := by ext; simp
  mul_one _ := by ext; simp

theorem CentreCoordinate.pow_mem {t : R} {I : Ideal R} {p : ℕ} (hp : (p : R) ∈ I) (ht : t ∈ I) (a : CentreCoordinate t) (m : ℕ) : (a ^ p ^ m).1 ∈ I ^ m := by
  have k (a : CentreCoordinate t) (m : ℕ) : ∃ r, (a ^ m).1 = a.1 * (m + r * t) := by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m h => obtain ⟨r, h⟩ := h; exact ⟨r - a.1 * (m + r * t), by rw [pow_succ, val_mul, h]; push_cast; ring⟩
  induction m with
  | zero => simp
  | succ m h =>
    obtain ⟨r, e⟩ := k (a ^ p ^ m) p
    rw [pow_succ, pow_succ, pow_mul, e]; exact Ideal.mul_mem_mul h (add_mem hp (I.mul_mem_left _ ht))

theorem pow_sub_one_mem {a : R} {I : Ideal R} {p : ℕ} (hp : (p : R) ∈ I) (ha : 1 - a ∈ I) (m : ℕ) : 1 - a ^ p ^ m ∈ I ^ m := by
  let f : CentreCoordinate (1 - a) →* R := ⟨⟨fun c => 1 - (1 - a) * c.1, by simp⟩, fun _ _ => by simp only [CentreCoordinate.val_mul]; ring⟩
  rw [show a ^ p ^ m = f (⟨1⟩ ^ p ^ m) by rw [map_pow]; simp [f]]
  exact (sub_sub_cancel (1 : R) _).symm ▸ Ideal.mul_mem_left _ (1 - a) (CentreCoordinate.pow_mem hp ha ⟨1⟩ m)

def aft (j : Fin n) (d : Fin (n + 1) → R) : R := ∏ i : Fin (n + 1) with j.1 < i.1, d i

theorem aft_eq_mul_prod (j : Fin n) (d : Fin (n + 1) → R) : aft j d = d j.succ * ∏ i : Fin (n + 1) with j.1 + 1 < i.1, d i := by
  rw [← prod_insert (by simp)]
  exact prod_congr (by ext; simp [Fin.ext_iff]; omega) fun _ _ => rfl

theorem minor_uni {k : Mat n R} (h : IsUni up k) (j) : minor t j k = 1 := by simp [minor_tri t h.1, h.2]

structure IsTri (up : Bool) (β : El n R) (δ : Fin (n + 1) → R) (θ : Fin n → R) : Prop where
  tri : β.y ∈ tri n R up
  diag : ∀ i, β.y i i = δ i
  e : ∀ j, β.e j = aft j δ * θ j

variable {β g h : El n R} {δ : Fin (n + 1) → R} {θ : Fin n → R} {k : Mat n R}

theorem IsTri.minor (h : IsTri up β δ θ) (j) : minor t j β.y = aft j δ := by simp only [minor_tri t h.tri, h.diag, aft]

theorem IsTri.map (h : IsTri up β δ θ) (f : R →+* R') : IsTri up (β.map f) (fun i => f (δ i)) fun j => f (θ j) :=
  ⟨fun i l o => by simp [h.tri i l o], by simp [h.diag], by simp [h.e, aft]⟩

variable (t) in
def uniUnit (hk : IsUni up k) : (TriangularMonoid t)ˣ := ⟨TriangularMonoid.of t ⟨k, 0⟩, TriangularMonoid.of t ⟨uinv t k, 0⟩, (hk.uinv t).2.2, (hk.uinv t).2.1⟩

theorem of_uconj (hk : IsUni up k) (g) : TriangularMonoid.of t (unipotentConj t k g) = (uniUnit t hk)⁻¹.1 * TriangularMonoid.of t g * uniUnit t hk := rfl

theorem uconj_eq_iff (hk : IsUni up k) : unipotentConj t k g = β ↔ groupLaw₂ t g ⟨k, 0⟩ = groupLaw₂ t ⟨k, 0⟩ β := by
  rw [← (TriangularMonoid.of t).apply_eq_iff_eq, of_uconj hk, mul_assoc, Units.inv_mul_eq_iff_eq_mul]; rfl

variable (t) in
def groupToOrder : TriangularMonoid t →* Ot t := ⟨⟨fun g => Ot.of t ((TriangularMonoid.of t).symm g).y, rfl⟩, fun _ _ => rfl⟩

theorem isUnit_uni (hk : IsUni up k) : IsUnit (Ot.of t k) := (uniUnit t hk).isUnit.map (groupToOrder t)

theorem diagonal_tri (d) : Matrix.diagonal d ∈ tri n R up := fun i l o => Matrix.diagonal_apply_ne _ (by rintro rfl; simp [Out] at o)
theorem uni_one : IsUni up (1 : Mat n R) := ⟨diagonal_tri _, by simp⟩

def Btw (i m l : Fin (n + 1)) : Prop := i < m ∧ m < l ∨ l < m ∧ m < i

theorem omul_zero_diag₂ (x y : Mat n R) (i) : triangularAlgebraMul 0 x y i i = x i i * y i i := by
  rw [orderMul_apply, Fintype.sum_eq_single i fun m h => by rw [cst_zero, if_neg (by omega)]; simp]; simp

theorem omul_zero_of_ne {x y : Mat n R} {i l} (ne : i ≠ l) (h : ∀ m, Btw i m l → x i m * y m l = 0) :
    triangularAlgebraMul 0 x y i l = x i i * y i l + x i l * y l l := by
  rw [orderMul_apply, Fintype.sum_eq_add i l ne fun m a => ?_]; · simp
  rw [cst_zero]; split_ifs
  · rw [one_mul]; exact h m (by unfold Btw; omega)
  · simp

theorem omul_zero_adjacent {i l : Fin (n + 1)} (a : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) (x y : Mat n R) : triangularAlgebraMul 0 x y i l = x i i * y i l + x i l * y l l :=
  omul_zero_of_ne (by omega) fun m h => by unfold Btw at h; omega

section Local
variable [IsLocalRing R] (ht : ∀ j, t j ∈ maximalIdeal R)
include ht

theorem res_t : residue R ∘ t = 0 := funext fun j => (residue_eq_zero_iff _).2 (ht j)

theorem residue_omul (x y : Mat n R) (i l) : residue R (triangularAlgebraMul t x y i l) = triangularAlgebraMul 0 (x.map (residue R)) (y.map (residue R)) i l := by
  rw [← res_t ht, ← map_orderMul]; rfl

theorem res_minor (j) (y : Mat n R) : residue R (minor t j y) = aft j fun i => residue R (y i i) := by
  rw [map_minor, res_t ht, minor_zero]; rfl

theorem unit_diag {u : Mat n R} (hu : IsUnit (Ot.of t u)) (i) : IsUnit (u i i) := by
  obtain ⟨v, e⟩ : ∃ v, triangularAlgebraMul t u v = 1 := hu.exists_right_inv
  have := residue_omul ht u v i i
  rw [e, omul_zero_diag₂, Matrix.one_apply_eq, map_one] at this
  exact (residue_ne_zero_iff_isUnit _).1 (left_ne_zero_of_mul_eq_one this.symm)

theorem unit_gt (hu : IsUnit (Ot.of t g.y)) : IsUnit (TriangularMonoid.of t g) := by
  refine (TriangularMonoid.isUnit_iff t).2 ⟨(Ot.isUnit_iff t).1 hu, fun j => (residue_ne_zero_iff_isUnit _).1 ?_⟩
  rw [El.a, map_sub, map_mul, (residue_eq_zero_iff _).2 (ht j), zero_mul, sub_zero, res_minor ht]
  exact prod_ne_zero_iff.2 fun i _ => ((unit_diag ht hu i).map _).ne_zero

theorem IsTri.conj (h : IsTri up β δ θ) {b β' : El n R} (hb : b.y ∈ Gal.tri n R up) (hu : IsUnit (Ot.of t b.y))
    (e : groupLaw₂ t β' b = groupLaw₂ t b β) : IsTri up β' δ θ := by
  have ey : triangularAlgebraMul t β'.y b.y = triangularAlgebraMul t b.y β.y := congrArg El.y e
  have tr : β'.y ∈ Gal.tri n R up := by
    obtain ⟨v, uv, e1, e2⟩ : ∃ v, IsUnit (Ot.of t v) ∧ triangularAlgebraMul t b.y v = 1 ∧ triangularAlgebraMul t v b.y = 1 :=
      ⟨hu.unit⁻¹.1, hu.unit⁻¹.isUnit, hu.unit.mul_inv, hu.unit.inv_mul⟩
    obtain ⟨k, hk, x, hx, rfl⟩ := exists_luDecomposition t (ringJacobson_eq_maximalIdeal R ▸ ht) up uv
    obtain rfl := luDecomposition_unique t uni_one hk uni_one.1 (triangularAlgebraMul_mem_triangular t hx hb).1 isUnit_one (by rw [← orderMul_assoc, e2, one_orderMul])
    rw [one_orderMul] at e1
    rw [← orderMul_one t β'.y, ← e1, ← orderMul_assoc, ey]
    exact (triangularAlgebraMul_mem_triangular t (triangularAlgebraMul_mem_triangular t hb h.tri).1 hx).1
  have d (i) : β'.y i i = δ i := (unit_diag ht hu i).mul_right_cancel (by
    rw [← (triangularAlgebraMul_mem_triangular t tr hb).2, ey, (triangularAlgebraMul_mem_triangular t hb h.tri).2, h.diag, mul_comm])
  refine ⟨tr, d, fun j => ?_⟩
  have := congr(($e).e j)
  have u : IsUnit (b.a t j) := ((TriangularMonoid.isUnit_iff t).1 (unit_gt ht hu)).2 j
  simp only [groupLaw₂, defect_tri t tr hb, defect_tri t hb h.tri, minor_tri t tr, minor_tri t h.tri, d, h.diag] at this
  exact (u.mul_right_cancel (by rw [El.a]; linear_combination this)).trans (h.e j)

theorem exists_flag (U : (TriangularMonoid t)ˣ) (hk : IsUni (!up) k) : ∃ k', IsUni (!up) k' ∧
    (∀ b ∈ tri n R up, groupToOrder t U = Ot.of t (triangularAlgebraMul t k b) → k' = 1) ∧
    ∀ g δ θ, IsTri up (unipotentConj t k g) δ θ → IsTri up (unipotentConj t k' ((TriangularMonoid.of t).symm (U⁻¹.1 * TriangularMonoid.of t g * U))) δ θ := by
  obtain ⟨k', hk', x, hx, e⟩ := exists_luDecomposition t (y := (Ot.of t).symm (groupToOrder t (U⁻¹ * uniUnit t hk).1))
    (ringJacobson_eq_maximalIdeal R ▸ ht) up ((Units.isUnit _).map (groupToOrder t))
  replace e : groupToOrder t (U⁻¹ * uniUnit t hk).1 = groupToOrder t (uniUnit t hk') * Ot.of t x := e
  refine ⟨k', hk', fun b hb (u : _ = groupToOrder t (uniUnit t hk) * Ot.of t b) => ?_, fun g δ θ h => ?_⟩
  · refine (luDecomposition_unique t uni_one hk' uni_one.1 (triangularAlgebraMul_mem_triangular t hx hb).1 isUnit_one ?_).symm
    show (1 * 1 : Ot t) = groupToOrder t (uniUnit t hk') * (Ot.of t x * Ot.of t b)
    rw [← mul_assoc, ← e, Units.val_mul, map_mul, mul_assoc, ← u, ← map_mul]; simp
  let B := (uniUnit t hk')⁻¹ * (U⁻¹ * uniUnit t hk)
  have : ((TriangularMonoid.of t).symm B).y = x := show groupToOrder t B = Ot.of t x by rw [Units.val_mul, map_mul, e, ← mul_assoc, ← map_mul]; simp
  refine h.conj ht (b := (TriangularMonoid.of t).symm B) (this ▸ hx) (B.isUnit.map (groupToOrder t)) ((TriangularMonoid.of t).injective ?_)
  simp [of_uconj hk, of_uconj hk', B, mul_assoc]

theorem exists_frame {k : Bool → Mat n R} (hk : ∀ s, IsUni (!s) (k s)) :
    ∃ u, IsUnit (Ot.of t u) ∧ ∀ s, ∃ b ∈ tri n R s, u = triangularAlgebraMul t (k s) b := by
  obtain ⟨a, ha⟩ := isUnit_uni (t := t) (hk true)
  have u := a⁻¹.isUnit.mul (isUnit_uni (hk false))
  have hj := ringJacobson_eq_maximalIdeal R ▸ ht
  obtain ⟨m, hm, x, hx, e⟩ := exists_luDecomposition t (y := (Ot.of t).symm (a⁻¹.1 * Ot.of t (k false))) hj false u
  replace e : a⁻¹.1 * Ot.of t (k false) = Ot.of t m * Ot.of t x := e
  have ux : IsUnit (Ot.of t x) := (isUnit_uni hm).mul_left_iff.1 (e ▸ u)
  obtain ⟨v, uv, e1, e2⟩ : ∃ v, IsUnit (Ot.of t v) ∧ triangularAlgebraMul t x v = 1 ∧ triangularAlgebraMul t v x = 1 :=
    ⟨ux.unit⁻¹.1, ux.unit⁻¹.isUnit, ux.unit.mul_inv, ux.unit.inv_mul⟩
  obtain ⟨k', hk', z, hz, rfl⟩ := exists_luDecomposition t hj false uv
  obtain rfl := luDecomposition_unique t uni_one hk' uni_one.1 (triangularAlgebraMul_mem_triangular t hz hx).1 isUnit_one (by rw [← orderMul_assoc, e2, one_orderMul])
  rw [one_orderMul] at e1
  rw [Units.inv_mul_eq_iff_eq_mul, ha] at e
  replace e : k false = triangularAlgebraMul t (k true) (triangularAlgebraMul t m x) := e
  exact ⟨triangularAlgebraMul t (k true) m, (isUnit_uni (hk true)).mul (isUnit_uni hm),
    Bool.forall_bool.2 ⟨⟨z, hz, by simp [e, orderMul_assoc, e1]⟩, m, hm.1, rfl⟩⟩

omit ht in
theorem mul_socle (ι : ResidueField R →ₗ[R] R) (r : R) (c) : ι (residue R r * c) = r * ι c := ι.map_smul r c

theorem omul_sub_omul_eq_socle (ι : ResidueField R →ₗ[R] R) {x y x' y' : Mat n R} {a b : Mat n (ResidueField R)}
    (ha : ∀ i l, ι (a i l) = x i l - x' i l) (hb : ∀ i l, ι (b i l) = y i l - y' i l) (i l) :
    triangularAlgebraMul t x y i l - triangularAlgebraMul t x' y' i l = ι (triangularAlgebraMul 0 (x.map (residue R)) b i l + triangularAlgebraMul 0 a (y'.map (residue R)) i l) := by
  simp only [orderMul_apply, ← sum_add_distrib, ← sum_sub_distrib, map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [← res_t ht, ← map_cst, Matrix.map_apply, mul_assoc, mul_comm (a _ _), map_add, mul_socle, ha, hb]; ring

end Local

variable (t) in
def centralTwist₂ (g : El n R) (c : Fin n → R) : El n R := ⟨g.y, fun j => g.e j + g.a t j * c j⟩

@[simp] theorem ctw_const_zero : centralTwist₂ t g (fun _ => 0) = g := by simp [centralTwist₂]

theorem gmul_ctw_ctw (g h : El n R) (c d) : groupLaw₂ t (centralTwist₂ t g c) (centralTwist₂ t h d) = centralTwist₂ t (groupLaw₂ t g h) fun j => c j + d j - t j * c j * d j := by
  refine El.ext rfl (funext fun j => ?_)
  simp only [centralTwist₂, a_groupMul]; simp only [groupLaw₂, El.a]; ring

theorem uconj_ctw_comm (k g c) : unipotentConj t k (centralTwist₂ t g c) = centralTwist₂ t (unipotentConj t k g) c := by
  have a (g h) := gmul_ctw_ctw (t := t) g h c fun _ => 0
  have b (g h) := gmul_ctw_ctw (t := t) g h (fun _ => 0) c
  simp only [ctw_const_zero, add_zero, zero_add, mul_zero, zero_mul, sub_zero] at a b
  rw [unipotentConj, b, a]; rfl

theorem IsTri.isTri_centralTwist (h : IsTri up β δ θ) (c) : IsTri up (centralTwist₂ t β c) δ fun j => θ j + c j - t j * θ j * c j :=
  ⟨h.tri, h.diag, fun j => by simp only [FlagFilling.centralTwist₂, El.a, h.minor, h.e]; ring⟩

variable (t) (s : Fin n → R)

theorem wt_mul' (i l) : wt (s * t) i l = wt s i l * wt t i l := by
  simp only [wt, ← prod_mul_distrib]; exact prod_congr rfl fun _ _ => by split_ifs <;> simp

theorem toMat_omul_mul_left (x y : Mat n R) : toMat s (triangularAlgebraMul (s * t) x y) = triangularAlgebraMul t (toMat s x) (toMat s y) := by
  ext i l
  simp only [toMat_apply, orderMul_apply, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have : cst (s * t) i m l = cst s i m l * cst t i m l := by
    simp only [cst, ← prod_mul_distrib]; exact prod_congr rfl fun _ _ => by split_ifs <;> simp
  rw [this]; linear_combination -(cst t i m l * x i m * y m l) * wt_mul s i m l

theorem toMat_scale (y : Mat n R) : toMat t (toMat s y) = toMat (s * t) y := by ext; simp only [toMat_apply, wt_mul']; ring

open Polynomial in
theorem ddet_smul_right {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι R) (s t : R) : detDifferenceQuotient A (s • B) t = s * detDifferenceQuotient A B (s * t) := by
  have a := det_add_smul (A.map C) ((s • B).map C) X
  rw [show (X : R[X]) • (s • B).map C = (C s * X) • B.map C by ext i l : 1; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]; ring,
    det_add_smul, add_right_inj, mul_assoc, mul_left_comm] at a
  have := congrArg (evalRingHom t) (isRegular_X.1 a)
  simp only [map_mul, map_ddet_eq_ddet_map] at this
  simpa [Function.comp_def] using this.symm

def scale (g : El n R) : El n R := ⟨toMat s g.y, s * g.e⟩

theorem scale_gmul_mul (g h : El n R) : scale s (groupLaw₂ (s * t) g h) = groupLaw₂ t (scale s g) (scale s h) := by
  refine El.ext (toMat_omul_mul_left t s _ _) (funext fun j => ?_)
  have b (y) : blk t j (toMat s y) = blk (s * t) j y := by simp only [blk, toMat_scale]
  have c : cross t j (toMat s g.y) (toMat s h.y) = s j • cross (s * t) j g.y h.y := by
    ext ⟨i, hi⟩ ⟨l, hl⟩
    simp only [cross, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, toMat_apply]
    refine sum_congr rfl fun ⟨m, hm⟩ _ => ?_
    have := Function.update_mul s t j 1 1
    rw [mul_one] at this
    rw [this, wt_mul', wt_of_le s (show m ≤ l by omega), wt_update s (j := j) (i := i) (m := m) (by omega)]; ring
  simp only [scale, groupLaw₂, Pi.mul_apply, defect, minor, b, c, ddet_smul_right]; ring

theorem scale_one : scale s 1 = 1 := by ext : 1 <;> simp [scale]

theorem uni_scale (hk : IsUni up k) : IsUni up (toMat s k) := ⟨fun i l o => by simp [toMat_apply, hk.1 i l o], by simp [toMat_apply, hk.2]⟩

theorem uconj_scale (hk : IsUni up k) (g) : unipotentConj t (toMat s k) (scale s g) = scale s (unipotentConj (s * t) k g) := by
  rw [uconj_eq_iff (uni_scale s hk), show (⟨toMat s k, 0⟩ : El n R) = scale s ⟨k, 0⟩ by simp [scale], ← scale_gmul_mul, ← scale_gmul_mul,
    (uconj_eq_iff hk).1 rfl]

theorem IsTri.scale (h : IsTri up β δ θ) : IsTri up (scale s β) δ fun j => s j * θ j :=
  ⟨fun i l o => by simp [FlagFilling.scale, toMat_apply, h.1 i l o], by simp [FlagFilling.scale, toMat_apply, h.2],
    fun j => by simp [FlagFilling.scale, h.e, mul_left_comm]⟩

theorem wt_adj (j : Fin n) : wt s j.succ j.castSucc = s j := by
  rw [wt, Fintype.prod_eq_single j fun m h => if_neg (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)]; simp

end ArtinAllFields.EisensteinLadder.FlagFilling
