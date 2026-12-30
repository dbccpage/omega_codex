import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SummandSmooth.Coordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DualNumberSmoothLocus
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n c k : ℕ}
  {R R' : Type} [CommRing R] [CommRing R']

def idx (c k i : ℕ) : Fin (k + 1) := Fin.ofNat _ (i - c)

theorem idx_val {i : ℕ} (h : c ≤ i ∧ i ≤ c + k) : (idx c k i).1 = i - c := Nat.mod_eq_of_lt (by omega)
theorem sh_idx (l : c + k ≤ n) {i : Fin (n + 1)} (h : c ≤ i.1 ∧ i.1 ≤ c + k) : sh c (idx c k i) = i :=
  Fin.ext (by rw [sh_val l, idx_val h]; omega)
theorem idx_sh (l : c + k ≤ n) (i : Fin (k + 1)) : idx c k (sh c i : Fin (n + 1)).1 = i :=
  Fin.ext (by rw [idx_val (by rw [sh_val l]; omega), sh_val l]; omega)

def after {n : ℕ} (δ : Fin (n + 1) → R) (j : ℕ) : R := ∏ i : Fin (n + 1) with j < i.1, δ i

theorem after_mul (δ δ' : Fin (n + 1) → R) (j : ℕ) : after (fun i => δ i * δ' i) j = after δ j * after δ' j :=
  prod_mul_distrib
theorem map_after (f : R →+* R') (δ : Fin (n + 1) → R) (j : ℕ) : f (after δ j) = after (fun i => f (δ i)) j := map_prod f _ _
theorem after_eq_one (δ : Fin (n + 1) → R) (j : ℕ) (h : n ≤ j) : after δ j = 1 := prod_eq_one fun i m => by
  have := (mem_filter.1 m).2; omega

variable (c k) in
def glueδ (δ : Fin (n + 1) → R) (δ' : Fin (k + 1) → R) (i : Fin (n + 1)) : R :=
  if c ≤ i.1 ∧ i.1 ≤ c + k then δ' (idx c k i) else δ i

variable (c k) in
def glue (P : Loc F n R) (Q : Loc F k R) : Loc F n R where
  w := P.w
  δ v g := glueδ c k (P.δ v g) (Q.δ v g)
  t j := if h : c ≤ j.1 ∧ j.1 < c + k then Q.t ⟨j.1 - c, by omega⟩ else P.t j
  c v g := ⟨.of fun i m => if (c ≤ i.1 ∧ i.1 ≤ c + k) ∧ c ≤ m.1 ∧ m.1 ≤ c + k then (Q.c v g).y (idx c k i) (idx c k m)
      else (P.c v g).y i m,
    fun j => if h : c ≤ j.1 ∧ j.1 < c + k then (Q.c v g).e ⟨j.1 - c, by omega⟩ * after (glueδ c k (P.δ v g) (Q.δ v g)) (c + k)
      else after (glueδ c k (P.δ v g) (Q.δ v g)) j * after (P.δ v g⁻¹) j * (P.c v g).e j⟩

structure Fits (𝔠 : Cond F) (O : Type) [CommRing O] [IsScal p O] [Algebra O R] (P : Loc F n R) (Q : Loc F k R) (c : ℕ) : Prop where
  le : c + k ≤ n
  hp : IsLoc P
  hq : IsLoc Q
  ep : ∀ r, 𝔠.Eqn O P r → r = 0
  eq : ∀ r, (𝔠.shift c).Eqn O Q r → r = 0
  edge : ∀ v, ∀ j < n, j ∈ ends c k → j ∈ 𝔠.cut v
  free : 𝔠.tie = ∅

variable [Algebra O R] {𝔠 : Cond F} {P : Loc F n R} {Q : Loc F k R}

namespace Fits
variable (H : Fits 𝔠 O P Q c)
include H

theorem p_tri (v g) : (P.c v g).y ∈ tri n R (up v.1) := fun i m h => H.ep _ (.tri v g i m h)
theorem q_tri (v g) : (Q.c v g).y ∈ tri k R (up v.1) := fun i m h => H.eq _ (.tri v g i m h)
theorem p_diag (v g i) : (P.c v g).y i i = P.δ v g i := sub_eq_zero.1 (H.ep _ (.chr v g i))
theorem q_diag (v g i) : (Q.c v g).y i i = Q.δ v g i := sub_eq_zero.1 (H.eq _ (.chr v g i))
theorem p_one (v i) : P.δ v 1 i = 1 := by rw [← H.p_diag, (H.hp.comp v).one]; simp
theorem p_inv (v g i) : P.δ v g i * P.δ v g⁻¹ i = 1 := by rw [← (H.hp.chr v i).mul, mul_inv_cancel, H.p_one]

theorem p_across (v g) {i m : Fin (n + 1)} (hi : c ≤ i.1 ∧ i.1 ≤ c + k) (hm : ¬ (c ≤ m.1 ∧ m.1 ≤ c + k)) :
    (P.c v g).y i m = 0 ∧ (P.c v g).y m i = 0 :=
  ⟨H.ep _ (.cut v g i m (across_of H.le (H.edge v) hi hm).1), H.ep _ (.cut v g m i (across_of H.le (H.edge v) hi hm).2)⟩

theorem δ_sh (v g i) : (glue c k P Q).δ v g (sh c i) = Q.δ v g i := by
  have := sh_val (n := n) H.le i
  simp only [glue, glueδ, idx_sh H.le]
  exact if_pos (by omega)

theorem y_sh (v g i m) : ((glue c k P Q).c v g).y (sh c i) (sh c m) = (Q.c v g).y i m := by
  have := sh_val (n := n) H.le i
  have := sh_val (n := n) H.le m
  simp only [glue, Matrix.of_apply, idx_sh H.le]
  exact if_pos (by omega)

theorem y_out (v g) {i m : Fin (n + 1)} (h : ¬ ((c ≤ i.1 ∧ i.1 ≤ c + k) ∧ c ≤ m.1 ∧ m.1 ≤ c + k)) :
    ((glue c k P Q).c v g).y i m = (P.c v g).y i m := by
  simp only [glue, Matrix.of_apply]
  exact if_neg h

theorem t_sh (j : Fin k) : (glue c k P Q).t ⟨c + j, by have := H.le; omega⟩ = Q.t j := by
  simp only [glue]
  rw [dif_pos (by omega)]
  exact congrArg Q.t (Fin.ext (by simp))

theorem g_tri (v g) : ((glue c k P Q).c v g).y ∈ tri n R (up v.1) := fun i m h => by
  by_cases a : (c ≤ i.1 ∧ i.1 ≤ c + k) ∧ c ≤ m.1 ∧ m.1 ≤ c + k
  · rw [← sh_idx H.le a.1, ← sh_idx H.le a.2, H.y_sh]
    refine H.q_tri v g _ _ ?_
    have := idx_val a.1
    have := idx_val a.2
    revert h
    simp only [Out]
    cases up v.1 <;> simp only [Bool.false_eq_true, if_true, if_false, Fin.lt_def] <;> omega
  · rw [H.y_out v g a]; exact H.p_tri v g i m h

theorem g_diag (v g i) : ((glue c k P Q).c v g).y i i = (glue c k P Q).δ v g i := by
  by_cases a : c ≤ i.1 ∧ i.1 ≤ c + k
  · rw [← sh_idx H.le a, H.y_sh, H.δ_sh, H.q_diag]
  · rw [H.y_out v g fun b => a b.1, H.p_diag]
    simp only [glue, glueδ]
    exact (if_neg a).symm

theorem δ_mul (v g h i) : (glue c k P Q).δ v (g * h) i = (glue c k P Q).δ v g i * (glue c k P Q).δ v h i := by
  simp only [glue, glueδ]
  split_ifs
  exacts [(H.hq.chr v _).mul g h, (H.hp.chr v i).mul g h]

theorem g_chr (v i) : IsChar fun g => (glue c k P Q).δ v g i := by
  simp only [glue, glueδ]
  split_ifs
  exacts [H.hq.chr v _, H.hp.chr v i]

theorem g_minor (v g) (t : Fin n → R) (j : Fin n) :
    minor t j ((glue c k P Q).c v g).y = after ((glue c k P Q).δ v g) j := by
  rw [minor_tri t (H.g_tri v g)]
  exact prod_congr rfl fun i _ => H.g_diag v g i

theorem p_minor (v g) (t : Fin n → R) (j : Fin n) : minor t j (P.c v g).y = after (P.δ v g) j := by
  rw [minor_tri t (H.p_tri v g)]
  exact prod_congr rfl fun i _ => H.p_diag v g i

theorem q_minor (v g) (t : Fin k → R) (j : Fin k) : minor t j (Q.c v g).y = after (Q.δ v g) j := by
  rw [minor_tri t (H.q_tri v g)]
  exact prod_congr rfl fun i _ => H.q_diag v g i

theorem after_split (v g) (j : Fin k) :
    after ((glue c k P Q).δ v g) (c + j) = after (Q.δ v g) j * after ((glue c k P Q).δ v g) (c + k) := by
  have := H.le
  simp only [after]
  rw [← prod_filter_mul_prod_filter_not (univ.filter fun i : Fin (n + 1) => c + j.1 < i.1) (fun i => i.1 ≤ c + k)]
  simp only [filter_filter]
  congr 1
  · symm
    refine prod_nbij (sh c) (fun i hi => ?_) (sh_inj H.le).injOn (fun i hi => ?_) fun i _ => (H.δ_sh v g i).symm
    · simp only [mem_filter, mem_univ, true_and, sh_val H.le] at hi ⊢
      omega
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi
      have hh : c ≤ i.1 ∧ i.1 ≤ c + k := by omega
      refine ⟨idx c k i, ?_, sh_idx H.le hh⟩
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, idx_val hh]
      omega
  · refine prod_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter, mem_univ, true_and]
    omega

theorem g_mul (v g h) : (glue c k P Q).c v (g * h) = groupLaw₂ (glue c k P Q).t ((glue c k P Q).c v g) ((glue c k P Q).c v h) := by
  have hl := H.le
  refine El.ext ?_ (funext fun j => ?_)
  · rw [groupMul_y_eq_algebraMul, triangularAlgebraMul_eq_mul_of_triangular _ (H.g_tri v g) (H.g_tri v h)]
    ext i m
    have ey := congrArg El.y ((H.hp.comp v).mul g h)
    rw [groupMul_y_eq_algebraMul, triangularAlgebraMul_eq_mul_of_triangular _ (H.p_tri v g) (H.p_tri v h)] at ey
    have ey' := congrArg El.y ((H.hq.comp v).mul g h)
    rw [groupMul_y_eq_algebraMul, triangularAlgebraMul_eq_mul_of_triangular _ (H.q_tri v g) (H.q_tri v h)] at ey'
    by_cases a : (c ≤ i.1 ∧ i.1 ≤ c + k) ∧ c ≤ m.1 ∧ m.1 ≤ c + k
    · rw [← sh_idx H.le a.1, ← sh_idx H.le a.2, H.y_sh, ey', Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_of_injective (sh c) (sh_inj H.le) _ _ (fun x hx => ?_) fun x => by rw [H.y_sh, H.y_sh]
      have b : ¬ (c ≤ x.1 ∧ x.1 ≤ c + k) := fun b => hx ⟨_, sh_idx H.le b⟩
      rw [sh_idx H.le a.1, H.y_out v g fun q => b q.2, (H.p_across v g a.1 b).1, zero_mul]
    · rw [H.y_out v _ a, ey, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases b : (c ≤ i.1 ∧ i.1 ≤ c + k) ∧ c ≤ x.1 ∧ x.1 ≤ c + k
      · have z := (H.p_across v h b.2 fun q => a ⟨b.1, q⟩).1
        rw [H.y_out v h fun q => a ⟨b.1, q.2⟩, z, mul_zero, mul_zero]
      · rw [H.y_out v g b]
        by_cases b' : (c ≤ x.1 ∧ x.1 ≤ c + k) ∧ c ≤ m.1 ∧ m.1 ≤ c + k
        · rw [(H.p_across v g b'.1 fun q => b ⟨q, b'.1⟩).2, zero_mul, zero_mul]
        · rw [H.y_out v h b']
  · have e := congrFun (congrArg El.e ((H.hp.comp v).mul g h)) j
    simp only [groupLaw₂, defect_tri _ (H.p_tri v g) (H.p_tri v h), H.p_minor, zero_add] at e
    simp only [groupLaw₂, defect_tri _ (H.g_tri v g) (H.g_tri v h), H.g_minor, zero_add]
    have m (x : ℕ) : after ((glue c k P Q).δ v (g * h)) x = after ((glue c k P Q).δ v g) x * after ((glue c k P Q).δ v h) x := by
      rw [← after_mul]
      exact congrArg (after · x) (funext (H.δ_mul v g h))
    by_cases a : c ≤ j.1 ∧ j.1 < c + k
    · have e' := congrFun (congrArg El.e ((H.hq.comp v).mul g h)) ⟨j.1 - c, by omega⟩
      simp only [groupLaw₂, defect_tri _ (H.q_tri v g) (H.q_tri v h), H.q_minor, zero_add] at e'
      have s (g) : after ((glue c k P Q).δ v g) j = after (Q.δ v g) (j.1 - c) * after ((glue c k P Q).δ v g) (c + k) := by
        have := H.after_split v g ⟨j.1 - c, by omega⟩
        rwa [show c + (j.1 - c) = j.1 by omega] at this
      rw [s g, s h]
      simp only [glue, dif_pos a] at m ⊢
      rw [m, e']
      ring
    · have inv (g) : after (P.δ v g) j * after (P.δ v g⁻¹) j = 1 := by
        rw [← after_mul]; exact prod_eq_one fun i _ => H.p_inv v g i
      have mi : after (P.δ v (g * h)⁻¹) j = after (P.δ v g⁻¹) j * after (P.δ v h⁻¹) j := by
        rw [mul_inv_rev, mul_comm (after (P.δ v g⁻¹) j), ← after_mul]
        exact congrArg (after · j.1) (funext fun i => (H.hp.chr v i).mul _ _)
      have ig := inv g
      have ih := inv h
      simp only [glue, dif_neg a] at m ⊢
      rw [m, mi, e]
      generalize after (glueδ c k (P.δ v g) (Q.δ v g)) j = Dg
      generalize after (glueδ c k (P.δ v h) (Q.δ v h)) j = Dh
      generalize after (P.δ v g⁻¹) j = Ig at ig ⊢
      generalize after (P.δ v h⁻¹) j = Ih at ih ⊢
      linear_combination (Dg * Dh * Ih * (P.c v h).e j) * ig + (Dg * Dh * Ig * (P.c v g).e j) * ih

theorem g_one (v) : (glue c k P Q).c v 1 = 1 := by
  refine El.ext ?_ (funext fun j => ?_)
  · ext i m
    by_cases a : (c ≤ i.1 ∧ i.1 ≤ c + k) ∧ c ≤ m.1 ∧ m.1 ≤ c + k
    · rw [← sh_idx H.le a.1, ← sh_idx H.le a.2, H.y_sh, (H.hq.comp v).one]
      simp [Matrix.one_apply, (sh_inj H.le).eq_iff]
    · rw [H.y_out v 1 a, (H.hp.comp v).one]
  · simp only [glue, (H.hq.comp v).one, (H.hp.comp v).one, El.one_e, Pi.zero_apply]
    split_ifs <;> simp

theorem cont_after [IsCNL R] (v : WildPrime F) (δ : Dec v.1 → Fin (n + 1) → R) (h : ∀ i, IsCont R fun g => δ g i) (j : ℕ) :
    IsCont R fun g => after (δ g) j := IsCont.prod _ fun i _ => h i

theorem p_cont_inv [IsCNL R] (v : WildPrime F) (i) : IsCont R fun g => P.δ v g⁻¹ i := by
  have c : IsCont R fun g => P.δ v g i := (H.hp.chr v i).cont
  have d : Continuous fun g : Dec v.1 => g⁻¹ := continuous_inv
  exact c.comp d

theorem g_cont [IsCNL R] (v) (a : ElementCoordinate n) : IsCont R fun g => a.val ((glue c k P Q).c v g) := by
  rcases a with ⟨i, m⟩ | j
  · simp only [ElementCoordinate.val, Matrix.sub_apply]
    refine IsCont.sub ?_ (.const _)
    simp only [glue, Matrix.of_apply]
    split_ifs
    · refine IsCont.congr (((H.hq.comp v).cont (.y (idx c k i) (idx c k m))).add (.const ((1 : Mat k R) (idx c k i) (idx c k m))))
        fun g => ?_
      simp [ElementCoordinate.val]
    · refine IsCont.congr (((H.hp.comp v).cont (.y i m)).add (.const ((1 : Mat n R) i m))) fun g => ?_
      simp [ElementCoordinate.val]
  · have A (x : ℕ) : IsCont R fun g => after ((glue c k P Q).δ v g) x := H.cont_after v _ (fun i => (H.g_chr v i).cont) x
    simp only [ElementCoordinate.val, glue] at A ⊢
    split_ifs with a
    · exact ((H.hq.comp v).cont (.e ⟨j.1 - c, by omega⟩)).mul (A (c + k))
    · exact ((A j.1).mul (H.cont_after v (fun g => P.δ v g⁻¹) (H.p_cont_inv v) j.1)).mul ((H.hp.comp v).cont (.e j))

theorem e_tors (v : WildPrime F) (g : Dec v.1) (hg : ↑g ∈ Tors v.1) (j) : ((glue c k P Q).c v g).e j = 0 := by
  simp only [glue]
  split_ifs with a
  · rw [H.eq _ (.tors v g _ hg), zero_mul]
  · rw [H.ep _ (.tors v g _ hg), mul_zero]

theorem isLoc [IsCNL R] : IsLoc (glue c k P Q) where
  chr := H.g_chr
  comp v := ⟨H.g_one v, H.g_mul v, H.g_cont v⟩
  tors v g hg := by
    have one (i) : (glue c k P Q).δ v g i = 1 := (H.g_chr v i).tors g hg
    refine ⟨?_, fun j => ?_⟩
    · have hy := H.g_tri v g
      have := congrArg (Polynomial.eval 0) (charpoly_tri (glue c k P Q).t hy)
      rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, Polynomial.eval_prod] at this
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, H.g_diag, one, prod_const, card_univ] at this
      have u : IsUnit ((-1 : R) ^ Fintype.card (Fin (n + 1))) := IsUnit.pow _ isUnit_one.neg
      exact u.mul_left_cancel (this.trans (mul_one _).symm)
    · rw [El.a, H.e_tors v g hg, mul_zero, sub_zero, H.g_minor]
      exact prod_eq_one fun i _ => one i

theorem eqn {r} (h : 𝔠.Eqn O (glue c k P Q) r) : r = 0 := by
  cases h with
  | w => exact H.ep _ .w
  | tri v g i m h => exact H.g_tri v g i m h
  | chr v g i => exact sub_eq_zero.2 (H.g_diag v g i)
  | tors v g j h => exact H.e_tors v g h j
  | wt v g i h a b =>
    simp only [glue, glueδ]
    split_ifs with q
    · refine H.eq _ (.wt v g (idx c k i) h ?_ b)
      show 𝔠.wt v (c + (idx c k i).1) = _
      rw [idx_val q, show c + (i.1 - c) = i.1 by omega]; exact a
    · exact H.ep _ (.wt v g i h a b)
  | zero j h =>
    simp only [glue]
    split_ifs with q
    · refine H.eq _ (.zero _ ?_)
      show c + (j.1 - c) ∈ 𝔠.zero
      rwa [show c + (j.1 - c) = j.1 by omega]
    · exact H.ep _ (.zero j h)
  | cut v g i m h =>
    by_cases q : (c ≤ i.1 ∧ i.1 ≤ c + k) ∧ c ≤ m.1 ∧ m.1 ≤ c + k
    · rw [← sh_idx H.le q.1, ← sh_idx H.le q.2, H.y_sh]
      refine H.eq _ (.cut v g _ _ ?_)
      obtain ⟨j, hj, e⟩ := h
      refine ⟨j - c, show c + (j - c) ∈ 𝔠.cut v from ?_, ?_⟩
      · rwa [show c + (j - c) = j by omega]
      · rw [idx_val q.1, idx_val q.2]; omega
    · rw [H.y_out v g q]; exact H.ep _ (.cut v g i m h)
  | half v g i m a b => simp [H.free] at a
  | tie v g i m a => simp [H.free] at a
  | modp a b b' => exact H.ep _ (.modp a b b')

theorem sub_eq : (glue c k P Q).sub c k = Q := by
  have hl := H.le
  ext v g
  · show P.w = Q.w
    rw [H.ep _ .w, H.eq _ .w]
  · exact H.δ_sh _ _ _
  · simp only [Loc.sub, blockParameter₂]
    rw [dif_pos (by omega)]
    exact H.t_sh _
  · exact H.y_sh _ _ _ _
  · rename_i j
    simp only [Loc.sub, submatrixElement, blockParameter₂]
    rw [dif_pos (by omega)]
    have u : IsUnit (after ((glue c k P Q).δ v g) (c + k)) := by
      refine IsUnit.prod_iff.2 fun i m => ?_
      have := (mem_filter.1 m).2
      simp only [glue, glueδ]
      rw [if_neg (by omega)]
      exact IsUnit.of_mul_eq_one _ (H.p_inv v g i)
    simp only [glue] at u ⊢
    rw [dif_pos (by omega)]
    split_ifs with hc
    · have := H.g_minor v g (glue c k P Q).t ⟨c + k, hc⟩
      simp only [glue] at this
      rw [this, mul_assoc, Ring.mul_inverse_cancel _ u, mul_one]
      exact congrArg _ (Fin.ext (by simp))
    · rw [after_eq_one _ _ (by omega), mul_one, mul_one]
      exact congrArg _ (Fin.ext (by simp))

theorem map_glue (f : R →+* R') (hQ : Q.map f = (P.map f).sub c k) : (glue c k P Q).map f = P.map f := by
  have hl := H.le
  have eδ (v g) {i : Fin (n + 1)} (a : c ≤ i.1 ∧ i.1 ≤ c + k) : f (Q.δ v g (idx c k i)) = f (P.δ v g i) := by
    have := congrArg (fun X : Loc F k R' => X.δ v g (idx c k i)) hQ
    simpa [Loc.sub, Par.sub, sh_idx H.le a] using this
  have eD (v g) (x : ℕ) : f (after ((glue c k P Q).δ v g) x) = f (after (P.δ v g) x) := by
    rw [map_after, map_after]
    refine congrArg (after · x) (funext fun i => ?_)
    simp only [glue, glueδ]
    split_ifs with a
    exacts [eδ v g a, rfl]
  have inv (v g) (x : ℕ) : f (after (P.δ v g) x) * f (after (P.δ v g⁻¹) x) = 1 := by
    rw [← map_mul, ← after_mul, show (fun i => P.δ v g i * P.δ v g⁻¹ i) = fun _ => (1 : R) from funext (H.p_inv v g), after,
      prod_const_one, map_one]
  ext v g
  · rfl
  · rename_i i
    simp only [Loc.map_toPar, Par.map_δ, glue, glueδ]
    split_ifs with a
    exacts [eδ v g a, rfl]
  · revert v
    intro j
    simp only [Loc.map_t, Function.comp, glue]
    split_ifs with a
    · have := congrArg (fun X : Loc F k R' => X.t ⟨j.1 - c, by omega⟩) hQ
      simp only [Loc.map_t, Function.comp, Loc.sub, blockParameter₂] at this
      rw [dif_pos (by omega)] at this
      exact this.trans (congrArg (f ∘ P.t) (Fin.ext (by simp; omega)))
    · rfl
  · rename_i i m
    simp only [Loc.map_c, El.map_y, Matrix.map_apply, glue, Matrix.of_apply]
    split_ifs with a
    · have := congrArg (fun X : Loc F k R' => (X.c v g).y (idx c k i) (idx c k m)) hQ
      simpa [Loc.sub, submatrixElement, sh_idx H.le a.1, sh_idx H.le a.2] using this
    · rfl
  · rename_i j
    have D := eD v g
    simp only [Loc.map_c, El.map_e, Function.comp, glue] at D ⊢
    split_ifs with a
    · have := congrArg (fun X : Loc F k R' => (X.c v g).e ⟨j.1 - c, by omega⟩) hQ
      simp only [Loc.map_c, El.map_e, El.map_y, Function.comp, Loc.sub, submatrixElement, blockParameter₂, Loc.map_t] at this
      rw [dif_pos (by omega)] at this
      rw [map_mul, this, D, show (⟨c + (j.1 - c), by omega⟩ : Fin n) = j from Fin.ext (by simp; omega)]
      split_ifs with hc
      · rw [show minor (P.map f).t ⟨c + k, hc⟩ ((P.c v g).y.map f) = f (after (P.δ v g) (c + k)) by
          rw [← H.p_minor v g P.t ⟨c + k, hc⟩, map_minor]; rfl]
        rw [mul_assoc, Ring.inverse_mul_cancel _ (IsUnit.of_mul_eq_one _ (inv v g _)), mul_one]
      · rw [after_eq_one _ _ (by omega), map_one, mul_one, mul_one]
    · rw [map_mul, map_mul, D, inv, one_mul]

end Fits
end ArtinAllFieldsProofs.DualNumberSmoothLocus
