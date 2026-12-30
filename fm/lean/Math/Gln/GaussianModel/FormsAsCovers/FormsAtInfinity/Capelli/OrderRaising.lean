import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.Determinant

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open Finset Polynomial Matrix

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {n : ℕ}
  {M : Type*} [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
  {L : Matrix (Fin n) (Fin n) A} {μ : Fin n → ℂ}

def factor (L : Matrix (Fin n) (Fin n) A) (μ : Fin n → ℂ) (c : ℂ) : A := (∏ i, (μ i - c))⁻¹ • capAt L c

def projector (L : Matrix (Fin n) (Fin n) A) (μ : Fin n → ℂ) : ℕ → A
  | 0 => 1
  | k + 1 => ((List.ofFn fun i => μ i - (k + 1 : ℕ)).map (factor L μ)).prod * projector L μ k

def NonResonant (μ : Fin n → ℂ) (k : ℕ) : Prop := ∀ a b, ∀ j < k, μ a - μ b ≠ (j + 1 : ℕ)

lemma projector_mem (S : Subalgebra ℂ A) (h : ∀ a b, L a b ∈ S) (k) : projector L μ k ∈ S := by
  induction k with
  | zero => exact S.one_mem
  | succ k ih =>
    exact S.mul_mem (S.list_prod_mem (List.forall_mem_map.2 fun c _ => S.smul_mem (capAt_mem S h c) _)) ih

lemma projector_map (f : A →ₐ[ℂ] B) (k) : f (projector L μ k) = projector (L.map f) μ k := by
  have e : f ∘ factor L μ = factor (L.map f) μ := by ext c; simp [factor, capAt_map]
  induction k with
  | zero => exact map_one f
  | succ k ih => rw [projector, map_mul, ih, map_list_prod, List.map_map, e, projector]

theorem HasParameters.projector {f : M} (h : HasParameters L μ f) {k} (r : NonResonant μ k) :
    projector L μ k • f = f := by
  induction k with
  | zero => exact one_smul _ _
  | succ k ih =>
    rw [Capelli.projector, mul_smul, ih fun a b j l => r a b j (by omega)]
    refine (MulAction.stabilizerSubmonoid A f).list_prod_mem (List.forall_mem_map.2 ?_)
    refine List.forall_mem_ofFn_iff.2 fun a => ?_
    rw [MulAction.mem_stabilizerSubmonoid_iff, factor, smul_assoc, h, inv_smul_smul₀]
    exact prod_ne_zero_iff.2 fun b _ e => r a b k (by omega) (by linear_combination -e)

variable (A) in
def keeper (N : Submodule ℂ M) : Subalgebra ℂ A where
  carrier := {x | ∀ w ∈ N, x • w ∈ N}
  mul_mem' a b w h := by rw [mul_smul]; exact a _ (b w h)
  add_mem' a b w h := by rw [add_smul]; exact N.add_mem (a w h) (b w h)
  algebraMap_mem' c w h := by rw [algebraMap_smul]; exact N.smul_mem c h

def Covariant (L : Matrix (Fin n) (Fin n) A) (κ : ℂ) (v : Fin n → A) : Prop := ∀ a b j,
  L a b * v j = v j * L a b + (if a = j then v b else 0) + (if a = b then κ else 0) • v j

variable {κ : ℂ} {v : Fin n → A}

lemma Covariant.vecMul (c : Covariant L κ v) (h : HasGLCommutators L) (z : ℂ) :
    Covariant L κ (v ᵥ* less L (algebraMap ℂ A z)) := by
  intro a b j
  have e (j) : (v ᵥ* less L (algebraMap ℂ A z)) j = ∑ i, v i * L i j - z • v j := by
    simp [Matrix.vecMul, dotProduct, less_apply, mul_sub, Algebra.smul_def, Algebra.commutes]
  have t (i) : L a b * (v i * L i j) = v i * L i j * L a b + (if a = j then v i * L i b else 0) +
      (if a = b then κ else 0) • (v i * L i j) +
      ((if a = i then v b * L i j else 0) - if i = b then v i * L a j else 0) := by
    rw [← mul_assoc, c, add_mul, add_mul, mul_assoc, eq_add_of_sub_eq (h a b i j)]
    simp only [mul_add, mul_sub, mul_ite, mul_zero, smul_mul_assoc, ite_mul, zero_mul, mul_assoc]
    abel
  rw [e, e, mul_sub, mul_sum, mul_smul_comm, c]
  simp only [t, sum_add_distrib, sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true, sub_self,
    add_zero, ← Finset.smul_sum, ← sum_mul, sub_mul, smul_mul_assoc, sum_ite_irrel, sum_const_zero]
  split_ifs <;> module

theorem Covariant.kills (c : Covariant L κ v) (h : HasGLCommutators L) {N : Submodule ℂ M}
    (s : ∀ a b, L a b ∈ keeper A N) (l : List ℂ) {w : M}
    (z : ∀ j, (v ᵥ* aeval L (l.map (X - C ·)).prod) j • w ∈ N) (j) :
    v j • (l.map (factor L μ)).prod • w ∈ N := by
  induction l generalizing v j with
  | nil => simpa using z j
  | cons x l ih =>
    set u := v ᵥ* less L (algebraMap ℂ A x) with hu
    have c' := c.vecMul h x
    let K : Submodule ℂ M := ⨅ j, N.comap (DistribSMul.toLinearMap ℂ M (u j))
    have mem (w) : w ∈ K ↔ ∀ j, u j • w ∈ N := by simp [K]
    have k (a b) : L a b ∈ keeper A K := fun w m => by
      rw [mem] at m ⊢
      intro j
      have := s a b _ (m j)
      rwa [← mul_smul, c', add_smul, add_smul, smul_assoc, N.add_mem_iff_left (N.smul_mem _ (m j)),
        N.add_mem_iff_left (by split_ifs; exacts [m b, by simp]), mul_smul] at this
    have m := (mem _).2 (ih c' fun j => by
      simpa only [List.map_cons, List.prod_cons, _root_.map_mul, _root_.map_sub, aeval_X, aeval_C, ← less_eq,
        hu, vecMul_vecMul] using z j)
    obtain ⟨d, hd, e⟩ := exists_adj (h.less fun _ _ => Algebra.commutes x _) (keeper A K).toSubring
      (less_mem _ k x) j
    have t : v j * capAt L x = ∑ i, u i * d i := by
      simp only [hu, Matrix.vecMul, dotProduct, sum_mul, mul_assoc]
      rw [sum_comm]
      simp [← mul_sum, e, capAt]
    rw [List.map_cons, List.prod_cons, mul_smul, ← mul_smul, factor, mul_smul_comm, smul_assoc, t, Finset.sum_smul]
    exact N.smul_mem _ (sum_mem fun i _ => by rw [mul_smul]; exact (mem _).1 (hd i _ m) i)

theorem row_aeval {N N' : Submodule ℂ M} {l : A} (s : ∀ a b, L a b ∈ keeper A N) (t : l ∈ keeper A N')
    (r : ∀ w ∈ N, ∀ j, ((v ᵥ* L) j - l * v j) • w ∈ N') (P : ℂ[X]) :
    ∀ w ∈ N, ∀ j, ((v ᵥ* aeval L P) j - aeval l P * v j) • w ∈ N' := by
  induction P using Polynomial.induction_on with
  | C a =>
    intro w _ j
    simp [Matrix.vecMul, dotProduct, algebraMap_matrix_apply, Algebra.commutes]
  | add P Q a b =>
    intro w m j
    convert N'.add_mem (a w m j) (b w m j) using 1
    simp only [_root_.map_add, vecMul_add, Pi.add_apply, add_mul, ← add_smul]
    congr 1; abel
  | monomial k a ih =>
    intro w m j
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ k = P at ih
    have p : aeval l P ∈ keeper A N' :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 t) (aeval_mem_adjoin_singleton ℂ l)
    convert N'.add_mem (N'.sum_mem (t := univ) fun i _ => ih _ (s i j w m) i) (p _ (r w m j)) using 1
    simp only [← mul_smul, ← Finset.sum_smul, ← add_smul, _root_.map_mul, aeval_X, ← vecMul_vecMul]
    congr 1
    simp only [sub_mul, sum_sub_distrib, mul_sub, mul_assoc, ← mul_sum]
    simp only [Matrix.vecMul, dotProduct]
    abel

def order (Y : Set A) (N : Submodule ℂ M) : ℕ → Submodule ℂ M
  | 0 => N
  | j + 1 => .span ℂ (Set.image2 (· • ·) Y (order Y N j))

variable {Y : Set A} {N : Submodule ℂ M}

omit [Algebra ℂ A] [IsScalarTower ℂ A M] in
lemma smul_mem_order {y : A} (h : y ∈ Y) {j w} (m : w ∈ order Y N j) : y • w ∈ order Y N (j + 1) :=
  Submodule.subset_span ⟨y, h, w, m, rfl⟩

lemma order_step {x : A} {K : Submodule ℂ M} {j} (h : ∀ y ∈ Y, ∀ w ∈ order Y N j, (x * y) • w ∈ K) :
    ∀ w ∈ order Y N (j + 1), x • w ∈ K := by
  refine (Submodule.span_le (p := K.comap (DistribSMul.toLinearMap ℂ M x))).2 ?_
  rintro _ ⟨y, hy, w, m, rfl⟩
  simpa [mul_smul] using h y hy w m

lemma span_smul_mem {y : A} (h : y ∈ Submodule.span ℂ Y) {j w} (m : w ∈ order Y N j) :
    y • w ∈ order Y N (j + 1) := by
  induction h using Submodule.span_induction with
  | mem y h => exact smul_mem_order h m
  | zero => simp
  | add x y _ _ a b => rw [add_smul]; exact add_mem a b
  | smul c x _ a => rw [smul_assoc]; exact Submodule.smul_mem _ c a

lemma keeps_order {x : A} (k : x ∈ keeper A N)
    (h : ∀ y ∈ Y, ∃ ε : ℂ, x * y - ε • (y * x) ∈ Submodule.span ℂ Y) (j) : x ∈ keeper A (order Y N j) := by
  induction j with
  | zero => exact k
  | succ j ih =>
    refine order_step fun y hy w m => ?_
    obtain ⟨ε, e⟩ := h y hy
    convert add_mem (span_smul_mem e m) (Submodule.smul_mem _ ε (smul_mem_order hy (ih w m))) using 1
    simp [sub_smul, mul_smul]

structure Parabolic (L E : Matrix (Fin n) (Fin n) A) (eu : A) (Y : Set A) (N : Submodule ℂ M) where
  κ : ℂ
  p : Fin n → A
  q : Fin n → A
  l : A
  gl : HasGLCommutators L
  cov : Covariant L κ p
  pq : ∑ a, p a * q a = 1
  qp : ∑ a, q a * p a = 1
  euler_commute : ∀ a b, Commute eu (L a b)
  keepL : ∀ j a b, L a b ∈ keeper A (order Y N j)
  p_preserves_order : ∀ j a, p a ∈ keeper A (order Y N j)
  q_preserves_order : ∀ j a, q a ∈ keeper A (order Y N j)
  keepE : ∀ a b, E a b ∈ keeper A N
  l_preserves : l ∈ keeper A N
  weight : ∀ y ∈ Y, l * y = y * (l - 1)
  rowL : ∀ j, ∀ w ∈ order Y N j, eu • w = 0 → ∀ a, ((p ᵥ* L) a - l * p a) • w ∈ order Y N (j + 1)
  rowE : ∀ w ∈ N, ∀ a, ((p ᵥ* E) a - l * p a) • w ∈ order Y N 1

variable {E : Matrix (Fin n) (Fin n) A} {eu : A} (h : Parabolic L E eu Y N)
  (ch : ∀ w ∈ N, ∀ a b, (aeval E (rooted μ)) a b • w = 0)

lemma Parabolic.keeps (j) : h.l ∈ keeper A (order Y N j) :=
  keeps_order h.l_preserves (fun y m => ⟨1, by
    simpa [h.weight y m, mul_sub] using Submodule.subset_span m⟩) j

include ch in
lemma Parabolic.roots (j : ℕ) :
    ∀ w ∈ order Y N j, aeval h.l (rooted fun i => μ i - j) • w ∈ order Y N (j + 1) := by
  induction j with
  | zero =>
    intro w m
    have this (a : Fin n) := row_aeval h.keepE (h.keeps 1) h.rowE (rooted μ) _ (h.q_preserves_order 0 a w m) a
    convert neg_mem (sum_mem (t := univ) fun a _ => this a) using 1
    simp only [sub_smul, Matrix.vecMul, dotProduct, Finset.sum_smul, mul_smul, ch _ (h.q_preserves_order 0 _ w m)]
    simp only [smul_zero, sum_const_zero, zero_sub, sum_neg_distrib, neg_neg, ← Finset.smul_sum]
    simp only [← mul_smul (h.p _), ← Finset.sum_smul, h.pq]
    simp
  | succ j ih =>
    refine order_step fun y hy w m => ?_
    have s (P : ℂ[X]) : aeval h.l P * y = y * aeval (h.l - 1) P := by
      induction P using Polynomial.induction_on with
      | C a => simp [Algebra.commutes]
      | add P Q a b => simp [add_mul, mul_add, a, b]
      | monomial k a ih =>
        rw [pow_succ, ← mul_assoc, _root_.map_mul, _root_.map_mul (aeval (h.l - 1)), aeval_X, aeval_X,
          mul_assoc, h.weight y hy, ← mul_assoc, ih, mul_assoc]
    have e : (rooted fun i => μ i - j) = (rooted fun i => μ i - (j + 1 : ℕ)).comp (X - 1) := by
      simp only [rooted, Polynomial.prod_comp]
      refine prod_congr rfl fun i _ => ?_
      simp; ring
    have := smul_mem_order hy (ih w m)
    rwa [e, aeval_comp, _root_.map_sub, aeval_X, _root_.map_one, ← mul_smul, ← s] at this

include h ch in
theorem Parabolic.projector {w : M} (m : w ∈ order Y N 1) (z : eu • w = 0) (k : ℕ) :
    projector L μ k • w ∈ order Y N (k + 1) := by
  induction k with
  | zero => simpa [Capelli.projector] using m
  | succ k ih =>
    let Z := LinearMap.ker (DistribSMul.toLinearMap ℂ M eu)
    have kz (a b) : L a b ∈ keeper A Z := fun w (e : eu • w = 0) => show eu • L a b • w = 0 by
      rw [← mul_smul, h.euler_commute, mul_smul, e, smul_zero]
    have z' := projector_mem (μ := μ) _ kz k w z
    rw [Capelli.projector, mul_smul]
    generalize Capelli.projector L μ k • w = u at ih z'
    have r := row_aeval (N := order Y N (k + 1) ⊓ Z) (fun a b w m => ⟨h.keepL _ a b w m.1, kz a b w m.2⟩)
      (h.keeps (k + 2)) (fun w m => h.rowL _ w m.1 m.2) (rooted fun i => μ i - (k + 1 : ℕ)) u ⟨ih, z'⟩
    have c := h.cov.kills (μ := μ) h.gl (h.keepL (k + 2)) (List.ofFn fun i => μ i - (k + 1 : ℕ)) (w := u) fun j => by
      have := add_mem (r j) (h.roots ch _ _ (h.p_preserves_order _ j u ih))
      rw [sub_smul, mul_smul, sub_add_cancel] at this
      rwa [List.map_ofFn, List.prod_ofFn]
    have := sum_mem (t := univ) fun a _ => h.q_preserves_order _ a _ (c a)
    simpa only [← mul_smul (h.q _) (h.p _), ← Finset.sum_smul, h.qp, one_smul] using this

def Signed (x y : A) : Prop := x * y = y * x ∨ x * y = -(y * x)

omit [Algebra ℂ A] in
lemma Signed.symm {x y : A} (h : Signed x y) : Signed y x := h.imp Eq.symm fun e => by simp [e]

lemma keeps_of_signed {x : A} (k : x ∈ keeper A N) (h : ∀ y ∈ Y, Signed x y) (j) :
    x ∈ keeper A (order Y N j) :=
  keeps_order k (fun y m => (h y m).elim (fun e => ⟨1, by simp [e]⟩) fun e => ⟨-1, by simp [e]⟩) j

omit [Algebra ℂ A] [IsScalarTower ℂ A M] in
lemma order_mono {Y' : Set A} {N' : Submodule ℂ M} (h : Y ⊆ Y') (l : N ≤ N') (j) :
    order Y N j ≤ order Y' N' j := by
  induction j with
  | zero => exact l
  | succ j ih => exact Submodule.span_mono (Set.image2_subset h ih)

lemma order_anti (k : Y ⊆ keeper A N) : Antitone (order Y N) := by
  refine antitone_nat_of_succ_le fun j => ?_
  induction j with
  | zero => exact Submodule.span_le.2 (by rintro _ ⟨y, h, w, m, rfl⟩; exact k h w m)
  | succ j ih => exact Submodule.span_mono (Set.image2_subset le_rfl ih)

lemma order_insert {x : A} (kx : x ∈ keeper A N) (k : Y ⊆ keeper A N) (s : ∀ y ∈ Y, Signed x y)
    (z : x * x = 0) (j) : order (insert x Y) N (j + 1) ≤ order Y N j := by
  have key : order (insert x Y) N (j + 1) ≤
      order Y N (j + 1) ⊔ (order Y N j).map (DistribSMul.toLinearMap ℂ M x) := by
    induction j with
    | zero =>
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, rfl | h, w, m, rfl⟩
      exacts [Submodule.mem_sup_right ⟨w, m, rfl⟩, Submodule.mem_sup_left (smul_mem_order (j := 0) h m)]
    | succ j ih =>
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, h, w, m, rfl⟩
      obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (ih m)
      change y • (a + x • b) ∈ _
      rw [smul_add, ← mul_smul]
      obtain rfl | h := h
      · rw [z, zero_smul, add_zero]
        exact Submodule.mem_sup_right ⟨a, ha, rfl⟩
      refine Submodule.add_mem_sup (smul_mem_order h ha) ?_
      obtain e | e := (s y h).symm
      · exact ⟨_, smul_mem_order h hb, by simp [e, mul_smul]⟩
      · exact ⟨_, neg_mem (smul_mem_order h hb), by simp [e, mul_smul]⟩
  refine key.trans (sup_le (order_anti k j.le_succ) ?_)
  rintro _ ⟨w, m, rfl⟩
  exact keeps_of_signed kx s j w m

theorem order_union (O : Finset A) (k : Y ∪ O ⊆ keeper A N) (s : ∀ x ∈ O, ∀ y ∈ Y ∪ O, Signed x y)
    (z : ∀ x ∈ O, x * x = 0) (j) : order (Y ∪ O) N (j + O.card) ≤ order Y N j := by
  classical
  induction O using Finset.induction with
  | empty => simp
  | insert x O h ih =>
    have l : Y ∪ O ⊆ Y ∪ ↑(insert x O) := Set.union_subset_union_right _ (by simp)
    refine le_trans ?_ (ih (l.trans k) (fun a m y hy => s a (by simp [m]) y (l hy)) fun a m => z a (by simp [m]))
    rw [card_insert_of_notMem h, coe_insert, Set.union_insert]
    exact order_insert (k (by simp)) (l.trans k) (fun y m => s x (by simp) y (l m)) (z x (by simp)) _

end FormsAsCovers.Infinity.Capelli
