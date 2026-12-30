import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LinkedSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.TiedLocalLift
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient Matrix
noncomputable section

namespace Fr
section diag
variable {R : Type} [CommRing R] {n : ℕ} (t : Fin n → R)

theorem cst_self_left (i l : Fin (n + 1)) : cst t i i l = 1 :=
  cst_of_btw t (by rcases le_total i l with h | h <;> simp [h])
theorem cst_self_right (i l : Fin (n + 1)) : cst t i l l = 1 :=
  cst_of_btw t (by rcases le_total i l with h | h <;> simp [h])

theorem omul_diagonal_left (d : Fin (n + 1) → R) (y : Mat n R) :
    triangularAlgebraMul t (diagonal d) y = Matrix.of fun i l => d i * y i l := by
  ext i l
  rw [orderMul_apply, Finset.sum_eq_single i (fun m _ hm => by simp [diagonal_apply_ne _ (Ne.symm hm)]) (by simp)]
  simp [cst_self_left]

theorem omul_diagonal_right (y : Mat n R) (d : Fin (n + 1) → R) :
    triangularAlgebraMul t y (diagonal d) = Matrix.of fun i l => y i l * d l := by
  ext i l
  rw [orderMul_apply, Finset.sum_eq_single l (fun m _ hm => by simp [diagonal_apply_ne _ hm]) (by simp)]
  simp [cst_self_right]

theorem ddet_zero_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (s : R) : detDifferenceQuotient A 0 s = 0 := by
  have : (Matrix.of fun i k => Polynomial.C (A i k) + Polynomial.X * Polynomial.C ((0 : Matrix ι ι R) i k)) =
      (Polynomial.C : R →+* Polynomial R).mapMatrix A := by ext; simp
  rw [detDifferenceQuotient, this, ← RingHom.map_det, Polynomial.divX_C, Polynomial.eval_zero]

theorem cross_diag_left (j : Fin n) (d : Fin (n + 1) → R) (y : Mat n R) : cross t j (diagonal d) y = 0 := by
  ext i l
  simp only [cross, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [diagonal_apply_ne _ (by intro h; have h1 := i.2; rw [h] at h1; exact m.2 h1), mul_zero, zero_mul]

theorem cross_diag_right (j : Fin n) (y : Mat n R) (d : Fin (n + 1) → R) : cross t j y (diagonal d) = 0 := by
  ext i l
  simp only [cross, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [diagonal_apply_ne _ (by intro h; have h1 := l.2; rw [← h] at h1; exact m.2 h1), mul_zero]

theorem defect_diag_left (j : Fin n) (d : Fin (n + 1) → R) (y : Mat n R) : defect t j (diagonal d) y = 0 := by
  rw [defect, cross_diag_left, ddet_zero_eq_zero]
theorem defect_diag_right (j : Fin n) (y : Mat n R) (d : Fin (n + 1) → R) : defect t j y (diagonal d) = 0 := by
  rw [defect, cross_diag_right, ddet_zero_eq_zero]

theorem toMat_diag (d : Fin (n + 1) → R) : toMat t (diagonal d) = diagonal d := by
  ext i l
  rw [toMat_apply]
  by_cases h : i = l
  · subst h; simp [wt_of_le t le_rfl]
  · simp [diagonal_apply_ne _ h]

theorem minor_diag (j : Fin n) (d : Fin (n + 1) → R) : minor t j (diagonal d) = ∏ i : {i : Fin (n + 1) // j.1 < i.1}, d i := by
  rw [minor, ← det_diagonal]
  congr 1
  ext i l
  simp only [ArtinAllFields.Gal.blk, Matrix.of_apply, toMat_diag, diagonal_apply, Subtype.ext_iff]

def dEl (d : Fin (n + 1) → R) : El n R := ⟨diagonal d, 0⟩

theorem gmul_diagonalElement_left (d : Fin (n + 1) → R) (g : El n R) :
    groupLaw₂ t (dEl d) g = ⟨Matrix.of fun i l => d i * g.y i l, fun j => minor t j (diagonal d) * g.e j⟩ :=
  El.ext (omul_diagonal_left t d g.y) (funext fun j => by simp [groupLaw₂, dEl, defect_diag_left])

theorem gmul_diagonalElement_right (g : El n R) (d : Fin (n + 1) → R) :
    groupLaw₂ t g (dEl d) = ⟨Matrix.of fun i l => g.y i l * d l, fun j => g.e j * minor t j (diagonal d)⟩ :=
  El.ext (omul_diagonal_right t g.y d) (funext fun j => by simp [groupLaw₂, dEl, defect_diag_right])

theorem gmul_diagonalElement_diagonalElement (d d' : Fin (n + 1) → R) : groupLaw₂ t (dEl d) (dEl d') = dEl (d * d') := by
  rw [gmul_diagonalElement_left]
  refine El.ext ?_ (funext fun j => by simp [dEl])
  ext i l
  by_cases h : i = l
  · subst h; simp [dEl]
  · simp [dEl, diagonal_apply_ne _ h]

theorem dEl_one : dEl (1 : Fin (n + 1) → R) = 1 := El.ext (by simp [dEl]) (by simp [dEl])

end diag
end Fr

namespace Fr
section frame
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {R : Type} [CommRing R]

def frame (P : Sol D.K n R) (d d' : WildPrime D.K → Fin (n + 1) → R) : Sol D.K n R :=
  { P with c := fun v g => groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v g)) (dEl (d v)),
           j := fun v => groupLaw₂ P.t (P.j v) (dEl (d v)) }

theorem isSol_frame {S : D.K.Lev} {P : Sol D.K n R} (h : IsSol S P) (d d' : WildPrime D.K → Fin (n + 1) → R)
    (hd : ∀ v, d' v * d v = 1) : IsSol S (frame P d d') := by
  have e1 : ∀ v, groupLaw₂ P.t (dEl (d' v)) (dEl (d v)) = 1 := fun v => by rw [gmul_diagonalElement_diagonalElement, hd, dEl_one]
  have e2 : ∀ v (X : El n R), groupLaw₂ P.t (dEl (d v)) (groupLaw₂ P.t (dEl (d' v)) X) = X := fun v X => by
    rw [← groupMul_assoc, gmul_diagonalElement_diagonalElement, mul_comm, hd, dEl_one, one_groupMul]
  refine ⟨⟨h.chr, fun v => ⟨?_, fun g g' => ?_, ?_⟩, fun v g hg => ?_⟩, h.rep, h.unr, h.chart, h.η_zero, fun v g => ?_⟩
  · show groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v 1)) (dEl (d v)) = 1
    rw [(h.comp v).one, groupMul_one, e1]
  · show groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v (g * g'))) (dEl (d v)) =
      groupLaw₂ P.t (groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v g)) (dEl (d v))) (groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v g')) (dEl (d v)))
    rw [(h.comp v).mul]
    simp only [groupMul_assoc, e2]
  · rintro (⟨i, l⟩ | j)
    · have H := ((h.comp v).cont (.y i l)).map (LinearMap.mulLeft R (d' v i * d v l))
      refine (H.add (.const (d' v i * d v l * (1 : Mat n R) i l - (1 : Mat n R) i l))).congr fun g => ?_
      show _ = ((groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v g)) (dEl (d v))).y - 1) i l
      rw [gmul_diagonalElement_right, gmul_diagonalElement_left]
      simp only [ElementCoordinate.val, LinearMap.mulLeft_apply, Matrix.sub_apply, Matrix.of_apply]
      ring
    · have H := ((h.comp v).cont (.e j)).map (LinearMap.mulLeft R (minor P.t j (diagonal (d' v)) * minor P.t j (diagonal (d v))))
      refine H.congr fun g => ?_
      show _ = (groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v g)) (dEl (d v))).e j
      rw [gmul_diagonalElement_right, gmul_diagonalElement_left]
      simp only [ElementCoordinate.val, LinearMap.mulLeft_apply]
      ring
  · obtain ⟨h1, h2⟩ := h.tors v g hg
    refine ⟨?_, fun j => ?_⟩
    · show (toMat P.t (groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v g)) (dEl (d v))).y).det = 1
      rw [groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, toMat_orderMul, toMat_orderMul, det_mul, det_mul, h1]
      simp only [dEl, toMat_diag, det_diagonal, mul_one]
      rw [mul_comm, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by rw [mul_comm]; simpa using congrFun (hd v) i
    · show (groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v g)) (dEl (d v))).a P.t j = 1
      rw [a_groupMul, a_groupMul, h2]
      have := congrArg (fun g : El n R => g.a P.t j) (e1 v)
      simp only [a_groupMul, a_one] at this
      rw [mul_one]; exact this
  · show groupLaw₂ P.t (P.x g) (groupLaw₂ P.t (P.j v) (dEl (d v))) =
      groupLaw₂ P.t (groupLaw₂ P.t (P.j v) (dEl (d v))) (groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v g)) (dEl (d v)))
    rw [← groupMul_assoc, h.frame v g]
    simp only [groupMul_assoc, e2]
end frame
end Fr

namespace Fr
section frame2
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {R : Type} [CommRing R]

theorem frame_c_y (P : Sol D.K n R) (d d' : WildPrime D.K → Fin (n + 1) → R) (v g i l) :
    ((frame P d d').c v g).y i l = d' v i * (P.c v g).y i l * d v l := by
  show (groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v g)) (dEl (d v))).y i l = _
  rw [gmul_diagonalElement_right, gmul_diagonalElement_left]; rfl
theorem frame_c_e (P : Sol D.K n R) (d d' : WildPrime D.K → Fin (n + 1) → R) (v g j) :
    ((frame P d d').c v g).e j = minor P.t j (diagonal (d' v)) * (P.c v g).e j * minor P.t j (diagonal (d v)) := by
  show (groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v g)) (dEl (d v))).e j = _
  rw [gmul_diagonalElement_right, gmul_diagonalElement_left]
theorem frame_j_y (P : Sol D.K n R) (d d' : WildPrime D.K → Fin (n + 1) → R) (v i l) :
    ((frame P d d').j v).y i l = (P.j v).y i l * d v l := by
  show (groupLaw₂ P.t (P.j v) (dEl (d v))).y i l = _
  rw [gmul_diagonalElement_right]; rfl
theorem frame_j_e (P : Sol D.K n R) (d d' : WildPrime D.K → Fin (n + 1) → R) (v j) :
    ((frame P d d').j v).e j = (P.j v).e j * minor P.t j (diagonal (d v)) := by
  show (groupLaw₂ P.t (P.j v) (dEl (d v))).e j = _
  rw [gmul_diagonalElement_right]

theorem eqn_frame {O : Type} [CommRing O] [IsScal p O] [Algebra O R] {𝔠 : Cond D.K} {P : Sol D.K n R}
    (d d' : WildPrime D.K → Fin (n + 1) → R) (H1 : ∀ v, d' v * d v = 1)
    (hb : ∀ v ∈ 𝔠.tie, ∀ i l : Fin (n / 2 + 1), d' v (sh 0 i) * d v (sh 0 l) = 1 ∧
      d' v (sh (n / 2 + 1) i) * d v (sh (n / 2 + 1) l) = 1)
    (H : ∀ r, 𝔠.Eqn O P.toLoc r → r = 0) : ∀ r, 𝔠.Eqn O (frame P d d').toLoc r → r = 0 := by
  intro r hr
  cases hr with
  | w => exact H _ .w
  | tri v g i l o =>
    show ((frame P d d').c v g).y i l = 0
    rw [frame_c_y, H _ (.tri v g i l o)]; ring
  | chr v g i =>
    show ((frame P d d').c v g).y i i - P.δ v g i = 0
    have h0 := H _ (.chr v g i)
    have h1 := congrFun (H1 v) i
    simp only [Pi.mul_apply, Pi.one_apply] at h1
    rw [frame_c_y]
    linear_combination h0 + (P.c v g).y i i * h1
  | tors v g j ht =>
    show ((frame P d d').c v g).e j = 0
    rw [frame_c_e, H _ (.tors v g j ht)]; ring
  | wt v g i x hx hi => exact H _ (.wt v g i x hx hi)
  | zero j hj => exact H _ (.zero j hj)
  | cut v g i l a =>
    show ((frame P d d').c v g).y i l = 0
    rw [frame_c_y, H _ (.cut v g i l a)]; ring
  | half v g i l m a =>
    show ((frame P d d').c v g).y i l = 0
    rw [frame_c_y, H _ (.half v g i l m a)]; ring
  | tie v g i l m =>
    show ((frame P d d').c v g).y (sh 0 i) (sh 0 l) - ((frame P d d').c v g).y (sh (n / 2 + 1) i) (sh (n / 2 + 1) l) = 0
    obtain ⟨a, b⟩ := hb v m i l
    have h0 := H _ (.tie v g i l m)
    rw [frame_c_y, frame_c_y]
    linear_combination h0 + (P.c v g).y (sh 0 i) (sh 0 l) * a - (P.c v g).y (sh (n / 2 + 1) i) (sh (n / 2 + 1) l) * b
  | modp a hm hu => exact H _ (.modp a hm hu)

end frame2
end Fr

namespace Fr
section frame3
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {R : Type} [CommRing R]

theorem tl_diagonal_mul_mul_diagonal (m : ℕ) (a b : Fin (n + 1) → R) (M : Mat n R) :
    Summands₂.tl m (diagonal a * M * diagonal b) = (∏ i : {i : Fin (n + 1) // m ≤ i.1}, (a i * b i)) * Summands₂.tl m M := by
  unfold Summands₂.tl
  have : (diagonal a * M * diagonal b).submatrix (Subtype.val (p := fun i : Fin (n + 1) => m ≤ i.1)) Subtype.val =
      diagonal (fun i : {i : Fin (n + 1) // m ≤ i.1} => a i) * M.submatrix Subtype.val Subtype.val *
        diagonal (fun i : {i : Fin (n + 1) // m ≤ i.1} => b i) := by
    ext i l; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [this, det_mul, det_mul, det_diagonal, det_diagonal, Finset.prod_mul_distrib]; ring

theorem prod_inv (d d' : Fin (n + 1) → R) (H : d' * d = 1) (q : Fin (n + 1) → Prop) [DecidablePred q] :
    ∏ i : {i : Fin (n + 1) // q i}, (d' i * d i) = 1 :=
  Finset.prod_eq_one fun i _ => by simpa using congrFun H i

theorem mn_frame_c_eq_prod_mul (P : Sol D.K n R) (d d' : WildPrime D.K → Fin (n + 1) → R) (v g m) :
    Summands₂.mn P.t m ((frame P d d').c v g).y = (∏ i : {i : Fin (n + 1) // m + 1 ≤ i.1}, (d' v i * d v i)) * Summands₂.mn P.t m (P.c v g).y := by
  show Summands₂.tl (m + 1) (toMat P.t (groupLaw₂ P.t (groupLaw₂ P.t (dEl (d' v)) (P.c v g)) (dEl (d v))).y) = _
  rw [groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, toMat_orderMul, toMat_orderMul]
  simp only [dEl, toMat_diag]
  rw [tl_diagonal_mul_mul_diagonal]; rfl

theorem mn_frame_j_eq_prod_mul (P : Sol D.K n R) (d d' : WildPrime D.K → Fin (n + 1) → R) (v m) :
    Summands₂.mn P.t m ((frame P d d').j v).y = (∏ i : {i : Fin (n + 1) // m + 1 ≤ i.1}, d v i) * Summands₂.mn P.t m (P.j v).y := by
  show Summands₂.tl (m + 1) (toMat P.t (groupLaw₂ P.t (P.j v) (dEl (d v))).y) = _
  rw [groupMul_y_eq_algebraMul, toMat_orderMul]
  simp only [dEl, toMat_diag]
  have := tl_diagonal_mul_mul_diagonal (m + 1) 1 (d v) (toMat P.t (P.j v).y)
  rw [show (diagonal (1 : Fin (n + 1) → R)) = 1 from diagonal_one, Matrix.one_mul] at this
  rw [Summands₂.mn]; simpa using this

theorem minor_diag_mul (t : Fin n → R) (d d' : Fin (n + 1) → R) (H : d' * d = 1) (j) :
    minor t j (diagonal d') * minor t j (diagonal d) = 1 := by
  rw [minor_diag, minor_diag, ← Finset.prod_mul_distrib]; exact prod_inv d d' H _

theorem prod_after {k : ℕ} (d : Fin (n + 1) → R) (h1 : ∀ i : Fin (n + 1), i.1 ≤ k → d i = 1) {j : ℕ} (hj : j ≤ k) :
    ∏ i : {i : Fin (n + 1) // j < i.1}, d i = ∏ i : {i : Fin (n + 1) // k + 1 ≤ i.1}, d i := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun i : Fin (n + 1) => j < i.1) (by simp),
    ← Finset.prod_subtype (Finset.univ.filter fun i : Fin (n + 1) => k + 1 ≤ i.1) (by simp),
    Finset.prod_filter, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases a : k + 1 ≤ i.1
  · rw [if_pos a, if_pos (by omega)]
  · rw [if_neg a]; split_ifs
    · exact h1 i (by omega)
    · rfl

end frame3
end Fr

namespace Fr
section frame4
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {R : Type} [CommRing R] {k : ℕ}

theorem submatrixElement_frame_c {c : ℕ} (P : Sol D.K (k + k + 1) R) (d d' : WildPrime D.K → Fin (k + k + 1 + 1) → R) (H1 : ∀ v, d' v * d v = 1)
    (hc : c + k ≤ k + k + 1) (hb : ∀ v (i l : Fin (k + k + 1 + 1)), c ≤ i.1 → i.1 ≤ c + k → c ≤ l.1 → l.1 ≤ c + k → d' v i * d v l = 1)
    (hm : ∀ v g, Summands₂.mn P.t (c + k) ((frame P d d').c v g).y = Summands₂.mn P.t (c + k) (P.c v g).y) (v g) :
    submatrixElement c k P.t ((frame P d d').c v g) = submatrixElement c k P.t (P.c v g) := by
  refine El.ext ?_ (funext fun j => ?_)
  · ext i l
    simp only [Summands₂.submatrixElement_y, Matrix.submatrix_apply, frame_c_y]
    have := hb v (sh c i) (sh c l) (by rw [Summands₂.sh_val hc]; omega) (by rw [Summands₂.sh_val hc]; omega)
      (by rw [Summands₂.sh_val hc]; omega) (by rw [Summands₂.sh_val hc]; omega)
    linear_combination (P.c v g).y (sh c i) (sh c l) * this
  · rw [Summands₂.submatrixElement_e, Summands₂.submatrixElement_e, Summands₂.blockParameter_eq hc, Summands₂.blockParameter_eq hc, frame_c_e, hm, mul_right_comm (minor _ _ _),
      minor_diag_mul _ _ _ (H1 v), one_mul]

theorem sub_first (P : Sol D.K (k + k + 1) R) (d d' : WildPrime D.K → Fin (k + k + 1 + 1) → R) (H1 : ∀ v, d' v * d v = 1)
    (h1 : ∀ v (i : Fin (k + k + 1 + 1)), i.1 ≤ k → d v i = 1) (h1' : ∀ v (i : Fin (k + k + 1 + 1)), i.1 ≤ k → d' v i = 1) :
    (frame P d d').sub 0 k = P.sub 0 k := by
  have hk : 0 + k ≤ k + k + 1 := by omega
  have hu : ∀ v, IsUnit (∏ i : {i : Fin (k + k + 1 + 1) // k + 1 ≤ i.1}, d v i) := fun v => by
    refine IsUnit.of_mul_eq_one (∏ i : {i : Fin (k + k + 1 + 1) // k + 1 ≤ i.1}, d' v i) ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [mul_comm]; simpa using congrFun (H1 v) i
  have hc : ∀ v g, submatrixElement 0 k P.t ((frame P d d').c v g) = submatrixElement 0 k P.t (P.c v g) := fun v g =>
    submatrixElement_frame_c P d d' H1 hk (fun v i l _ hi _ hl => by rw [h1 v l (by omega), h1' v i (by omega), mul_one])
      (fun v g => by rw [zero_add, mn_frame_c_eq_prod_mul, prod_inv _ _ (H1 v), one_mul]) v g
  have hj : ∀ v, submatrixElement 0 k P.t ((frame P d d').j v) = submatrixElement 0 k P.t (P.j v) := fun v => by
    refine El.ext ?_ (funext fun j => ?_)
    · ext i l
      simp only [Summands₂.submatrixElement_y, Matrix.submatrix_apply, frame_j_y]
      rw [h1 v _ (by rw [Summands₂.sh_val hk]; omega), mul_one]
    · rw [Summands₂.submatrixElement_e, Summands₂.submatrixElement_e, Summands₂.blockParameter_eq hk, Summands₂.blockParameter_eq hk, frame_j_e, zero_add, mn_frame_j_eq_prod_mul, minor_diag,
        prod_after (d v) (h1 v) (show (Summands₂.ed hk j).1 ≤ k by simp only [Summands₂.ed_val_eq_add]; omega),
        Ring.mul_inverse_rev' (Commute.all _ _)]
      have := Ring.mul_inverse_cancel _ (hu v)
      linear_combination (P.j v).e (Summands₂.ed hk j) * Ring.inverse (Summands₂.mn P.t k (P.j v).y) * this
  exact Sol.ext rfl rfl rfl (funext₂ hc) rfl rfl (funext hj)

end frame4
end Fr

namespace Fr
section frame5
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {k : ℕ} {B : Type} [CommRing B]

def solSub (X Y : Sol D.K k B) : Sol D.K k B :=
  ⟨⟨⟨X.w - Y.w, fun v g i => X.δ v g i - Y.δ v g i⟩, fun j => X.t j - Y.t j,
    fun v g => ⟨(X.c v g).y - (Y.c v g).y, (X.c v g).e - (Y.c v g).e⟩⟩,
   fun g => ⟨(X.x g).y - (Y.x g).y, (X.x g).e - (Y.x g).e⟩, fun v i => X.η v i - Y.η v i,
   fun v => ⟨(X.j v).y - (Y.j v).y, (X.j v).e - (Y.j v).e⟩⟩

theorem map_sub' {A : Type} (P : Sol D.K k A) (f g : A → B) :
    P.map (fun x => f x - g x) = solSub (P.map f) (P.map g) := rfl

end frame5
end Fr
end
end ArtinAllFieldsProofs.TiedLocalLift
