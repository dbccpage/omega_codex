import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.TriangularConjugateMinors
open Gal IsLocalRing Polynomial Finset
variable {n : ℕ} {G k R R' ι : Type} [Group G] [Field k] [CommRing R] [CommRing R']

structure Heis (l b c e : G → k) : Prop where
  one : l 1 = 1
  ml : ∀ g h, l (g * h) = l g * l h
  mb : ∀ g h, b (g * h) = b g + l g * b h
  mc : ∀ g h, c (g * h) = c g * l h + c h
  me : ∀ g h, e (g * h) = e g + e h + c g * b h

namespace Heis
variable {l b c e : G → k} (H : Heis l b c e) {γ g h : G}
include H
def hom : G →* k := ⟨⟨l, H.one⟩, H.ml⟩
theorem inv (g) : l g * l g⁻¹ = 1 := by rw [← H.ml, mul_inv_cancel, H.one]
theorem der (m : h ∈ commutator G) : l h = 1 := congrArg Units.val (Abelianization.commutator_subset_ker H.hom.toHomUnits m)

theorem swap (ne : l (g * h) ≠ 1) : l (h * g) ≠ 1 ∧
    e (h * g) + c (h * g) * (b (h * g) / (1 - l (h * g))) = e (g * h) + c (g * h) * (b (g * h) / (1 - l (g * h))) := by
  simp only [H.ml, H.mb, H.mc, H.me, mul_comm (l h) (l g)] at ne ⊢
  exact ⟨ne, by linear_combination (c g * b h - c h * b g) * mul_inv_cancel₀ (sub_ne_zero.2 ne.symm)⟩

theorem exists_der (ne : l γ ≠ 1) {u} (hu : u = b ∨ u = c) (nb : ∀ a, ∃ g, u g ≠ a * (1 - l g)) : ∃ h ∈ commutator G, u h ≠ 0 := by
  obtain ⟨g, hg⟩ := nb (u γ / (1 - l γ))
  obtain ⟨h, m, eq⟩ : ∃ h ∈ commutator G, g * γ = h * (γ * g) :=
    ⟨g * γ * g⁻¹ * γ⁻¹, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top γ), by group⟩
  refine ⟨h, m, fun z => hg ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.2 ne.symm)]
  have := congrArg u eq
  obtain rfl | rfl := hu <;> simp only [H.mb, H.mc, z, H.der m] at this
  · linear_combination this
  · linear_combination -this
end Heis

theorem heis_indep [Fintype ι] {l b c e : ι → G → k} (H : ∀ j, Heis (l j) (b j) (c j) (e j)) (inj : Function.Injective l) (opp : ∀ i j, ¬ ∀ g, l i g * l j g = 1)
    {γ} (ne : ∀ j, l j γ ≠ 1) {a : ι → k} (z : ∀ h ∈ commutator G, ∑ j, a j * (e j (γ * h) + c j (γ * h) * (b j (γ * h) / (1 - l j (γ * h)))) = 0)
    (j) (nb : ∀ a, ∃ g, b j g ≠ a * (1 - l j g)) (nc : ∀ a, ∃ g, c j g ≠ a * (1 - l j g)) : a j = 0 := by
  obtain ⟨h, m, hc⟩ := (H j).exists_der (ne j) (.inr rfl) nc
  have key (h' : G) (m' : h' ∈ commutator G) : ∑ j, a j * (c j h * b j h' - c j h' * b j h) = 0 := by
    rw [← sub_eq_zero.2 ((z _ (mul_mem m m')).trans (z _ (mul_mem m' m)).symm), ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [(H j).ml, (H j).mb, (H j).mc, (H j).me, (H j).der m, (H j).der m']; ring
  obtain ⟨h', m', hb⟩ := (H j).exists_der (ne j) (.inl rfl) nb
  let χ : ι ⊕ ι → G →* k := Sum.elim (fun j => (H j).hom) fun j => invMonoidHom.comp (H j).hom
  have iv (j g) : l j g⁻¹ = (l j g)⁻¹ := map_inv (H j).hom g
  have i : Function.Injective χ := .sumElim (fun _ _ e => inj (congrArg DFunLike.coe e)) (fun _ _ e => inj (funext fun g => inv_injective (DFunLike.congr_fun e g)))
    fun i j e => opp j i fun g => by rw [show l i g = (l j g)⁻¹ from DFunLike.congr_fun e g, ← iv, (H j).inv]
  have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom G k).comp χ i)
    (Sum.elim (fun j => a j * c j h * b j h') fun j => -(a j * c j h' * b j h)) (funext fun g => by
      rw [Finset.sum_apply, Fintype.sum_sum_type, ← sum_add_distrib, Pi.zero_apply, ← key _ (Subgroup.Normal.conj_mem inferInstance _ m' g)]
      refine sum_congr rfl fun j _ => ?_
      have b1 : b j (g * g⁻¹) = 0 := by simpa [(H j).one] using (H j).mb 1 1
      have c1 : c j (g * g⁻¹) = 0 := by simpa [(H j).one] using (H j).mc 1 1
      show a j * c j h * b j h' * l j g + -(a j * c j h' * b j h) * (l j g)⁻¹ = _
      simp only [(H j).ml, (H j).mb, (H j).mc, (H j).der m', iv] at b1 c1 ⊢
      linear_combination a j * b j h * c1 - a j * c j h * b1) (.inl j)
  simpa [hb, hc] using this

theorem orderMul_zero_diag (x y : Mat n R) (i) : triangularAlgebraMul 0 x y i i = x i i * y i i := by
  rw [orderMul_apply, Fintype.sum_eq_single i fun m ne => by rw [cst_zero, if_neg (by omega)]; ring]; simp

theorem orderMul_zero_adjacent (x y : Mat n R) {a b : Fin (n + 1)} (h : a.1 + 1 = b ∨ b.1 + 1 = a) : triangularAlgebraMul 0 x y a b = x a a * y a b + x a b * y b b := by
  rw [orderMul_apply, Fintype.sum_eq_add a b (by omega) fun m ne => by rw [cst_zero, if_neg (by omega)]; ring]; simp

theorem prod_ge (u : Fin (n + 1) → R) (m : Fin (n + 1)) : ∏ i : Fin (n + 1) with m.1 ≤ i.1, u i = u m * ∏ i : Fin (n + 1) with m.1 < i.1, u i := by
  rw [← prod_insert (by simp)]; exact prod_congr (by ext; simp only [mem_filter_univ, mem_insert]; omega) fun _ _ => rfl

section
variable (j : Fin n) {x y : Mat n k}
def ll (y : Mat n k) : k := y j.castSucc j.castSucc / y j.succ j.succ
def bb (y : Mat n k) : k := y j.castSucc j.succ / y j.succ j.succ
def cc (y : Mat n k) : k := y j.succ j.castSucc / y j.succ j.succ
def ee (g : El n k) : k := g.e j / minor 0 j g.y
def th (φ g : El n k) : k := ee j g + cc j g.y * (bb j φ.y / (1 - ll j φ.y))
@[simp] theorem auxFunction_one_eq_zero : ee j (1 : El n k) = 0 := by simp [ee]
@[simp] theorem cc_one : cc j (1 : Mat n k) = 0 := by simp [cc, Matrix.one_apply, Fin.ext_iff]
@[simp] theorem th_one (φ : El n k) : th j φ 1 = 0 := by simp [th]
theorem minor_ne (h : ∀ i, x i i ≠ 0) : minor 0 j x ≠ 0 := by rw [minor_zero]; exact prod_ne_zero_iff.2 fun i _ => h i

theorem defect_eq (a : ∀ i, x i i ≠ 0) (b : ∀ i, y i i ≠ 0) : defect 0 j x y = cc j x * bb j y * minor 0 j x * minor 0 j y := by
  have e (x : Mat n k) : minor 0 j x = x j.succ j.succ * ∏ i : Fin (n + 1) with j.1 + 1 < i.1, x i i := (minor_zero j x).trans (prod_ge (fun i => x i i) j.succ)
  rw [defect_zero, prod_mul_distrib, e, e, cc, bb]; field_simp [a j.succ, b j.succ]

theorem cocycle_identity_orderMul (b : ∀ i, y i i ≠ 0) : bb j (triangularAlgebraMul 0 x y) = bb j x + ll j x * bb j y := by
  simp only [bb, ll, orderMul_zero_diag, orderMul_zero_adjacent x y (a := j.castSucc) (b := j.succ) (.inl rfl)]; field_simp [b j.succ]; ring

theorem heis {x : G → El n k} (one : x 1 = 1) (mul : ∀ g h, x (g * h) = groupLaw₂ 0 (x g) (x h)) (ne : ∀ g i, (x g).y i i ≠ 0) :
    Heis (fun g => ll j (x g).y) (fun g => bb j (x g).y) (fun g => cc j (x g).y) fun g => ee j (x g) := by
  refine ⟨by simp [one, ll], fun g h => ?_, fun g h => ?_, fun g h => ?_, fun g h => ?_⟩ <;> simp only [mul, groupLaw₂]
  · simp only [ll, orderMul_zero_diag]; ring
  · exact cocycle_identity_orderMul j (ne h)
  · simp only [cc, ll, orderMul_zero_diag, orderMul_zero_adjacent _ _ (a := j.succ) (b := j.castSucc) (.inr rfl)]; field_simp [ne g j.succ]; ring
  · simp only [ee, minor_algebraMul_eq_mul_add_defect, defect_eq j (ne g) (ne h), Pi.zero_apply, zero_mul, add_zero]; field_simp [minor_ne j (ne g), minor_ne j (ne h)]; ring
end

def orderEval (t : Fin n → R) (y : Mat n R) (q : R[X]) : Mat n R := (Ot.of t).symm (aeval (Ot.of t y) q)
variable {t : Fin n → R} {y : Mat n R}
theorem orderEval_mul (a b) : orderEval t y (a * b) = triangularAlgebraMul t (orderEval t y a) (orderEval t y b) := by simp [orderEval, Ot.symm_mul]
theorem orderEval_add (a b) : orderEval t y (a + b) = orderEval t y a + orderEval t y b := by simp [orderEval]
theorem orderEval_monomial (m a) : orderEval t y (monomial m a) = a • opow t y m := by simp [orderEval, ← Algebra.smul_def, opow]

theorem map_orderEval (f : R →+* R') (q) : (orderEval t y q).map f = orderEval (f ∘ t) (y.map f) (q.map f) := by
  induction q using Polynomial.induction_on' with
  | add a b h h' => simp [orderEval_add, Matrix.map_add, h, h']
  | monomial m a => ext; simp [orderEval_monomial, ← map_opow]

theorem map_orderEval_diag (f : R →+* R') (z : f ∘ t = 0) (q i) {r} (e : f r = f (y i i)) : f (orderEval t y q i i) = f (q.eval r) := by
  have pw (m : ℕ) : (opow t y m).map f i i = f r ^ m := by rw [map_opow, z]; induction m <;> simp [opow_succ, orderMul_zero_diag, pow_succ, *]
  simp only [Matrix.map_apply] at pw
  induction q using Polynomial.induction_on' <;> simp [orderEval_add, orderEval_monomial, *]

theorem exists_diag (f : R →+* k) (z : f ∘ t = 0) {r : Fin (n + 1) → R} (ch : (toMat t y).charpoly = ∏ i, (X - C (r i))) (e : ∀ i, f (r i) = f (y i i))
    (sep : Function.Injective fun i => f (r i)) : ∃ K : Mat n R, (∀ i, f (K i i) ≠ 0) ∧ ∀ q, triangularAlgebraMul t (orderEval t y q) K = triangularAlgebraMul t K (.diagonal fun i => q.eval (r i)) := by
  have ex (i) : ∃ L : R[X], f (L.eval (r i)) ≠ 0 ∧ (X - C (r i)) * L = ∏ i, (X - C (r i)) := by
    refine ⟨_, ?_, mul_prod_erase univ (fun m => X - C (r m)) (mem_univ i)⟩
    rw [eval_prod, map_prod]
    exact prod_ne_zero_iff.2 fun m h => by simpa [sub_eq_zero] using sep.ne (ne_of_mem_erase h).symm
  have ca := Ot.aeval_charpoly t y
  rw [← ch] at ex
  clear ch
  generalize (toMat t y).charpoly = P at ca ex
  choose L ne hL using ex
  refine ⟨.of fun a i => orderEval t y (L i) a i, fun i => ?_, fun q => ?_⟩
  · rw [Matrix.of_apply, map_orderEval_diag f z _ _ (e i)]; exact ne i
  ext a i
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := r i) (p := q)
  have : q * L i = P * s + q.eval (r i) • L i := by rw [← hL i, smul_eq_C_mul]; linear_combination hs * L i
  have : triangularAlgebraMul t (orderEval t y q) (orderEval t y (L i)) = q.eval (r i) • orderEval t y (L i) := by rw [← orderEval_mul, this]; simp [orderEval, ca]
  have := congrFun₂ this a i
  simp only [orderMul_apply, Matrix.of_apply] at this ⊢
  rw [this]; simpa [Matrix.diagonal_apply] using mul_comm _ _

variable (f : R →+* k)

theorem prod_one_add (a : ι → R) (z : ∀ i, f (a i) = 0) (s : Finset ι) : ∃ w : ι → R, (∀ i, f (w i) = 1) ∧ ∏ i ∈ s, (1 + a i) = 1 + ∑ i ∈ s, a i * w i := by
  classical
  obtain ⟨_, -⟩ := exists_wellOrder ι
  exact ⟨_, fun i => by simp [z], prod_one_add_ordered s a⟩

variable [IsLocalHom f] (z : f ∘ t = 0)

theorem exists_inv {a} (h : f a ≠ 0) : ∃ b, a * b = 1 ∧ f b = (f a)⁻¹ :=
  (IsUnit.of_map f a h.isUnit).exists_right_inv.imp fun _ e => ⟨e, eq_inv_of_mul_eq_one_right (by rw [← map_mul, e, map_one])⟩

include z

theorem conj_tri {x : El n R} {K : Mat n R} {up} (tr : y ∈ Gal.tri n R up) (hx : ∀ i, x.y.map f i i ≠ 0) (hK : ∀ i, K.map f i i ≠ 0) (e : triangularAlgebraMul t x.y K = triangularAlgebraMul t K y) :
    ∏ i, y i i = (toMat t x.y).det ∧ ∀ j : Fin n, ∃ c, ∏ i : Fin (n + 1) with j.1 < i.1, y i i = x.a t j * (1 + t j * c) ∧
      (y j.castSucc j.succ = 0 → f c = ee j (x.map f) + cc j (x.y.map f) * bb j (K.map f)) := by
  refine ⟨?_, fun j => ?_⟩
  · have u : f (toMat t K).det ≠ 0 := by
      rw [f.map_det, f.mapMatrix_apply, map_toMat, z, Matrix.det_of_upperTriangular fun a b (l : b < a) => by
        rw [toMat_apply, wt_update (j := ⟨b, by omega⟩) _ ⟨le_rfl, l⟩]; simp]
      exact prod_ne_zero_iff.2 fun i _ => by simpa [toMat_apply] using hK i
    have := congrArg (fun y => (toMat t y).det) e
    simp only [toMat_orderMul, Matrix.det_mul] at this
    rw [(IsUnit.of_map f _ u.isUnit).mul_left_cancel ((mul_comm _ _).trans this), Matrix.det_eq_sign_charpoly_coeff, charpoly_tri t tr]
    simp [coeff_zero_prod, prod_neg, ← mul_assoc, ← mul_pow]
  have fa : f (x.a t j) = minor 0 j (x.y.map f) := by simp [El.a, map_minor, z, show f (t j) = 0 from congrFun z j]
  have fk : f (minor t j K) = minor 0 j (K.map f) := by rw [map_minor, z]
  obtain ⟨a, ha, ia⟩ := exists_inv f (fa.trans_ne (minor_ne j hx))
  obtain ⟨b, hb, ib⟩ := exists_inv f (fk.trans_ne (minor_ne j hK))
  refine ⟨a * (x.e j + b * (defect t j x.y K - defect t j K y)), ?_, fun o => ?_⟩
  · have := congrArg (minor t j) e
    simp only [minor_algebraMul_eq_mul_add_defect, El.a] at this ha ⊢
    rw [← minor_tri t tr]
    linear_combination -b * this - t j * (x.e j + b * (defect t j x.y K - defect t j K y)) * ha + (minor t j x.y - minor t j y) * hb
  · have : defect 0 j (K.map f) (y.map f) = 0 := by simp [defect_zero, o]
    simp only [map_mul, map_add, map_sub, ia, ib, fa, fk, map_defect, z, this, sub_zero, defect_eq j hx hK, ee, El.map, Function.comp_apply]
    field_simp [minor_ne j hx, minor_ne j hK]

def sg (J : Finset (Fin (n + 1))) (j : Fin n) : R := (if j.succ ∈ J then 1 else 0) - if j.castSucc ∈ J then 1 else 0

theorem prod_set {u : Fin (n + 1) → R} {c : Fin n → R} (one : ∏ i, u i = 1) (h : ∀ j : Fin n, ∏ i : Fin (n + 1) with j.1 < i.1, u i = 1 + t j * c j) (J) :
    ∃ d : Fin n → R, (∀ j, f (d j) = f (c j)) ∧ ∏ i ∈ J, u i - 1 = ∑ j, d j * (sg J j * t j) := by
  have z (j) : f (t j) = 0 := congrFun z j
  have key : ∏ m ∈ J, ∏ i : Fin (n + 1) with m.1 ≤ i.1, u i = (∏ m ∈ J, ∏ i : Fin (n + 1) with m.1 < i.1, u i) * ∏ i ∈ J, u i := by
    rw [mul_comm]; simp only [prod_ge, prod_mul_distrib]
  have la : ∏ i : Fin (n + 1) with (Fin.last n).1 < i.1, u i = 1 := prod_eq_one fun i m => absurd (mem_filter.1 m).2 i.is_le.not_gt
  have fi : ∏ i : Fin (n + 1) with (0 : Fin (n + 1)).1 ≤ i.1, u i = 1 := by simpa
  rw [← Fintype.prod_ite_mem J, Fin.prod_univ_succ, ← Fintype.prod_ite_mem J, Fin.prod_univ_castSucc, la, fi] at key
  simp only [Fin.val_succ, Nat.add_one_le_iff, Fin.val_castSucc, h, ite_self, one_mul, mul_one] at key
  have ex (j : Fin n) : ∃ d, f d = f (c j) ∧ (if j.succ ∈ J then 1 + t j * c j else 1) = (if j.castSucc ∈ J then 1 + t j * c j else 1) * (1 + d * (sg J j * t j)) := by
    have o : f (if j.castSucc ∈ J then 1 + t j * c j else 1) = 1 := by simp [apply_ite f, z]
    obtain ⟨b, hb, ib⟩ := exists_inv f (o.trans_ne one_ne_zero)
    refine ⟨b * c j, by rw [map_mul, ib, o]; simp, ?_⟩
    rw [mul_add, mul_assoc b, ← mul_assoc _ b, hb, sg]; split_ifs <;> ring
  choose d fd hd using ex
  obtain ⟨w, fw, hw⟩ := prod_one_add f (fun j => d j * (sg J j * t j)) (by simp [z]) univ
  simp only [hd, prod_mul_distrib] at key
  refine ⟨d * w, by simp [fd, fw], ?_⟩
  rw [← IsUnit.mul_left_cancel (IsUnit.of_map f _ (by simp [apply_ite f, z])) key, hw, add_sub_cancel_left]
  exact sum_congr rfl fun _ _ => mul_right_comm ..

end ArtinAllFields.EF.RankInduction₂.Purity₃.TriangularConjugateMinors
