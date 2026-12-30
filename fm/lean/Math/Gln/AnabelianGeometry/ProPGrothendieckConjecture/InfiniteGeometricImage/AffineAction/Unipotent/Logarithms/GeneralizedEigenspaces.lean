import Mathlib

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Module Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {T : End K V} {u b : Submodule K (End K V)} {L : List K} {β γ κ e : K} {v : V} {n : ℕ}
theorem mem_of_sub_smul_mem_of_ne_eigenvalue {S : Submodule K V} (s : ∀ x ∈ S, T x ∈ S) (h : v ∈ T.maxGenEigenspace κ) (k : T v - γ • v ∈ S) (o : γ ≠ κ) : v ∈ S := by
  obtain ⟨m, z⟩ := (End.mem_maxGenEigenspace ..).1 h
  have : ∀ m : ℕ, ((T - κ • 1) ^ m) v - (γ - κ) ^ m • v ∈ S := fun m => m.rec (by simp) fun m i => by
    convert add_mem (sub_mem (s _ i) (S.smul_mem κ i)) (S.smul_mem ((γ - κ) ^ m) k) using 1
    simp only [pow_succ', End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul]; module
  simpa [z, S.smul_mem_iff (pow_ne_zero m (sub_ne_zero.2 o))] using this m
variable (T) in
def kaA : End K (End K V) := LinearMap.mulRight K T - LinearMap.mulLeft K T
theorem apply_mem_maxGenEigenspace_sub {N} (h : N ∈ (kaA T).maxGenEigenspace κ) (k : v ∈ T.maxGenEigenspace β) : N v ∈ T.maxGenEigenspace (β - κ) := by
  obtain ⟨a, x⟩ := (End.mem_maxGenEigenspace ..).1 h
  obtain ⟨b, y⟩ := (End.mem_maxGenEigenspace ..).1 k
  clear h k
  induction a generalizing N v b with
  | zero => simp [show N = 0 from x]
  | succ a i =>
    induction b generalizing v with
    | zero => simp [show v = 0 from y]
    | succ b j =>
      obtain ⟨m, z⟩ := (End.mem_maxGenEigenspace ..).1 (sub_mem (j (v := (T - β • 1) v) (by rwa [pow_succ] at y)) (i (N := (kaA T - κ • 1) N) (by rwa [pow_succ] at x) _ y))
      exact (End.mem_maxGenEigenspace ..).2 ⟨m + 1, by rw [pow_succ, End.mul_apply, ← z]; congr 1; simp [kaA]; module⟩
theorem exists_last_pow_apply_not_of_pow_eq_zero {A : End K V} (P : V → Prop) (z : P 0) (h : (A ^ n) v = 0) (o : ¬ P v) : ∃ j : ℕ, ¬ P ((A ^ j) v) ∧ P (A ((A ^ j) v)) := by
  by_contra! k
  exact (show ∀ j : ℕ, ¬ P ((A ^ j) v) from fun j => j.rec o fun j i => pow_succ' A j ▸ k j i) n (h ▸ z)
variable (T u L b) in
def kaG : Prop := (∀ N ∈ u, kaA T N ∈ u) ∧ (∀ N ∈ b, kaA T N ∈ b) ∧ ∀ N ∈ u, L.foldr (fun κ A => kaA T A - κ • A) N ∈ b
variable (u) in
def killedByPow (n : ℕ) (v : V) : Prop := ∀ A ∈ u ^ n, A v = 0
variable (T u) in
def hasLengthTwoVector (β : K) : Prop := ∃ v ∈ T.maxGenEigenspace β, ¬ killedByPow u 1 v ∧ killedByPow u 2 v
theorem killedByPow_apply_of_succ {N} (m : N ∈ u) (h : killedByPow u (n + 1) v) : killedByPow u n (N v) := fun A a => h _ (pow_succ u n ▸ mul_mem_mul a m)
theorem killedByPow_succ (h : killedByPow u n v) : killedByPow u (n + 1) v := fun A a => Submodule.mul_induction_on (pow_succ' u n ▸ a :) (fun x _ y m => by simp [h y m]) fun x y i j => by simp [i, j]
theorem mem_of_weight_not_mem (g : kaG T u b L) {N} (m : N ∈ u) (h : N ∈ (kaA T).maxGenEigenspace κ) (o : κ ∉ L) : N ∈ b := by
  have := g.2.2 N m
  replace g := g.2.1
  induction L with
  | nil => exact this
  | cons c L i =>
    refine i (fun k => o (.tail _ k)) (mem_of_sub_smul_mem_of_ne_eigenvalue g (κ := κ) ?_ this fun k => o (k ▸ .head _))
    exact L.rec h fun _ _ j => sub_mem (End.mapsTo_maxGenEigenspace_of_comm rfl κ j) (smul_mem _ _ j)
variable [IsAlgClosed K] [FiniteDimensional K V]
theorem le_of_maxGenEigenspace_mem_of_invariant {S I : Submodule K V} (s : ∀ x ∈ S, T x ∈ S) (h : ∀ β, ∀ x ∈ S, x ∈ T.maxGenEigenspace β → x ∈ I) : S ≤ I :=
  (eq_iSup_inf_genEigenspace ⊤ s T.iSup_maxGenEigenspace_eq_top).trans_le (iSup_le fun β x m => h β x m.1 m.2)
variable {r : ℕ} (g : kaG T u b L) (l : b ≤ u ^ 2) (z : u ^ r = ⊥)
include g l
theorem le_sup_sq_of_weight_vectors_mem {I : Submodule K (End K V)} (h : ∀ κ ∈ L, ∀ N ∈ u, N ∈ (kaA T).maxGenEigenspace κ → N ∈ I) : u ≤ I ⊔ u ^ 2 :=
  le_of_maxGenEigenspace_mem_of_invariant g.1 fun κ N m k => (em (κ ∈ L)).elim (fun o => mem_sup_left (h κ o N m k)) fun o => mem_sup_right (l (mem_of_weight_not_mem g m k o))
theorem adjoint_mem_pow (n : ℕ) : ∀ A ∈ u ^ n, kaA T A ∈ u ^ n := n.rec (fun A m => by obtain ⟨c, rfl⟩ := mem_one.1 (pow_zero u ▸ m :); simp [kaA, Algebra.commutes]) fun n i A m => by
  rw [pow_succ] at m ⊢
  exact Submodule.mul_induction_on m (fun x a y c => by convert add_mem (mul_mem_mul (i x a) c) (mul_mem_mul a (g.1 y c)) using 1; simp [kaA, mul_sub, sub_mul, mul_assoc]) fun x y i j => map_add (kaA T) x y ▸ add_mem i j
include z
theorem exists_weight_vector_not_killedByPow (o : ¬ killedByPow u (n + 1) v) : ∃ κ ∈ L, ∃ N ∈ u, N ∈ (kaA T).maxGenEigenspace κ ∧ ¬ killedByPow u n (N v) := by
  by_contra! h
  refine o (Nat.decreasingInduction (motive := fun j _ => killedByPow u (n + j + 1) v) (fun j _ i A a => ?_) (fun A a => by rw [add_right_comm, pow_add, z, mul_bot] at a; simp [show A = 0 from a]) r.zero_le)
  rw [pow_succ] at a
  refine Submodule.mul_induction_on a (fun x c y d => ?_) fun x y i j => by simp [i, j]
  obtain ⟨y, d', w, f, rfl⟩ := mem_sup.1 (le_sup_sq_of_weight_vectors_mem g l (I := LinearMap.ker (x ∘ₗ LinearMap.applyₗ v)) (fun κ k N m q => (show ∀ j, killedByPow u (n + j) (N v) from fun j => j.rec (h κ k N m q) fun _ => killedByPow_succ) j x c) d)
  rw [mul_add, LinearMap.add_apply, i _ (pow_add u (n + j) 2 ▸ mul_mem_mul c f :), add_zero]; exact d'
theorem exists_hasLengthTwoVector_sub_sum (h : v ∈ T.maxGenEigenspace γ) (o : ¬ killedByPow u (n + 1) v) : ∃ m ≥ n, u ^ (m + 1) ≠ ⊥ ∧ ∃ c : Fin m → K, (∀ i, c i ∈ L) ∧ hasLengthTwoVector T u (γ - ∑ i, c i) := by
  obtain ⟨m, a, o', k⟩ : ∃ m ≥ n, ¬ killedByPow u (m + 1) v ∧ killedByPow u (m + 2) v := by
    by_contra! k
    exact (show ∀ j, ¬ killedByPow u (n + j + 1) v from fun j => j.rec o fun j i => k _ (n.le_add_right j) i) r fun A a => by rw [add_right_comm, pow_add, z, mul_bot] at a; simp [show A = 0 from a]
  replace o := o'
  clear o'
  refine ⟨m, a, fun q => o fun A a => by simp [show A = 0 from q.le a], ?_⟩
  clear a
  induction m generalizing v γ with
  | zero => exact ⟨0, nofun, v, by simpa using h, o, k⟩
  | succ m i =>
    obtain ⟨κ, a, N, c, d, f⟩ := exists_weight_vector_not_killedByPow g l z o
    obtain ⟨x, y, w⟩ := i (apply_mem_maxGenEigenspace_sub d h) (killedByPow_apply_of_succ c k) f
    exact ⟨Fin.cons κ x, Fin.cases a y, by rwa [Fin.sum_cons, ← sub_sub]⟩
theorem exists_weight_vector_apply_eigenvector (h : hasLengthTwoVector T u β) : ∃ κ ∈ L, ∃ N ∈ u, ∃ v ∈ T.maxGenEigenspace β, N ∈ (kaA T).maxGenEigenspace κ ∧ N v ≠ 0 ∧ killedByPow u 2 v ∧ killedByPow u 1 (T v - β • v) ∧ T (N v) = (β - κ) • N v := by
  obtain ⟨v, h, o, k⟩ := h
  obtain ⟨m, y⟩ := (End.mem_maxGenEigenspace ..).1 h
  obtain ⟨j, o, y⟩ := exists_last_pow_apply_not_of_pow_eq_zero (killedByPow u 1) (fun _ _ => map_zero _) y o
  have : ∀ j : ℕ, ((T - β • 1) ^ j) v ∈ T.maxGenEigenspace β ∧ killedByPow u 2 (((T - β • 1) ^ j) v) := fun j => j.rec ⟨h, k⟩ fun j i => pow_succ' (T - β • 1) j ▸ ⟨sub_mem (End.mapsTo_maxGenEigenspace_of_comm rfl β i.1) (smul_mem _ β i.1), fun A a => by
    simpa [kaA, i.2 A a] using i.2 _ (adjoint_mem_pow g l 2 A a)⟩
  replace this := this j
  generalize ((T - β • 1) ^ j) v = v at o y this
  obtain ⟨κ, a, N, c, d, f⟩ := exists_weight_vector_not_killedByPow g l z o
  obtain ⟨m, w⟩ := (End.mem_maxGenEigenspace ..).1 d
  obtain ⟨j, f, w⟩ := exists_last_pow_apply_not_of_pow_eq_zero (· v = 0) rfl w fun q => f fun _ _ => by rw [show N v = 0 from q, map_zero]
  have t : ∀ j : ℕ, ((kaA T - κ • 1) ^ j) N ∈ u ⊓ (kaA T).maxGenEigenspace κ := fun j => j.rec ⟨c, d⟩ fun j i => pow_succ' (kaA T - κ • 1) j ▸ sub_mem ⟨g.1 _ i.1, End.mapsTo_maxGenEigenspace_of_comm rfl κ i.2⟩ (smul_mem _ κ i)
  refine ⟨κ, a, _, (t j).1, v, this.1, (t j).2, f, this.2, y, ?_⟩
  have := y _ ((pow_one u).ge (t j).1)
  generalize ((kaA T - κ • 1) ^ j) N = N at w this
  simp [kaA] at w this
  linear_combination (norm := module) this - w
omit g l z
variable {ω : LinearMap.BilinForm K V} (t : ∀ x y, ω (T x) y + ω x (T y) = e * ω x y) (nd : ∀ f : Dual K V, ∃! y, ∀ x, ω x y = f x) (s : ∀ N ∈ u, ∀ x y, ω (N x) y + ω x (N y) = 0)
include t
omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem add_eq_of_pairing_ne_zero {w} (h : v ∈ T.maxGenEigenspace β) (k : w ∈ T.maxGenEigenspace γ) (o : ω v w ≠ 0) : β + γ = e := by_contra fun q => by
  obtain ⟨m, y⟩ := (End.mem_maxGenEigenspace ..).1 h
  refine o (Nat.decreasingInduction (motive := fun j _ => ∀ w ∈ T.maxGenEigenspace γ, ω (((T - β • 1) ^ j) v) w = 0) (fun j _ i w k => ?_) (by simp [y]) m.zero_le w k)
  obtain ⟨n, x⟩ := (End.mem_maxGenEigenspace ..).1 k
  refine Nat.decreasingInduction (motive := fun i _ => ω (((T - β • 1) ^ j) v) (((T - γ • 1) ^ i) w) = 0) (fun n _ a => ?_) (by simp [x]) n.zero_le
  have := i _ (End.mapsTo_maxGenEigenspace_of_comm (g := (T - γ • 1) ^ n) (.pow_right (.sub_right rfl (.smul_right (.one_right _) _)) n) γ k)
  simp only [pow_succ', End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul, smul_eq_mul] at this a
  exact (mul_eq_zero.1 (by linear_combination t _ _ - this - a)).resolve_left (sub_ne_zero.2 q)
include nd s
theorem exists_complementary_weight_not_killedByPow_one {N} (m : N ∈ u) (h : N v ∈ T.maxGenEigenspace β) (o : N v ≠ 0) : ∃ w ∈ T.maxGenEigenspace (e - β), ¬ killedByPow u 1 w := by
  by_contra! k
  refine o ((nd 0).unique (fun x => le_of_maxGenEigenspace_mem_of_invariant (T := T) (S := ⊤) (I := LinearMap.ker (ω.flip (N v))) (by simp) (fun γ x _ a => by_contra fun q => q ?_) trivial) (by simp))
  simpa [k x (eq_sub_of_add_eq (add_eq_of_pairing_ne_zero t a h q) ▸ a) N ((pow_one u).ge m)] using s N m x v
include g l z
theorem le_weight_of_pow_ne_bot (φ : K →+ ℝ) (h : ∀ κ ∈ L, 1 ≤ φ κ) (k : ∀ β, hasLengthTwoVector T u β → 0 ≤ φ β) (o : u ^ (n + 2) ≠ ⊥) : n ≤ φ e := by
  have F : ∀ n γ v, v ∈ T.maxGenEigenspace γ → ¬ killedByPow u (n + 1) v → n ≤ φ γ := fun n γ v a b => by
    obtain ⟨m, i, -, c, x, y⟩ := exists_hasLengthTwoVector_sub_sum g l z a b
    have := k _ y
    have := Finset.card_nsmul_le_sum .univ _ _ fun i _ => h _ (x i)
    refine (Nat.cast_le.2 i).trans ?_
    simp at *; linarith
  obtain ⟨γ, v, a, b⟩ : ∃ γ, ∃ v ∈ T.maxGenEigenspace γ, ¬ killedByPow u (n + 2) v := by
    by_contra! q
    exact o (eq_bot_iff.2 fun A a => LinearMap.ker_eq_top.1 (top_unique (le_of_maxGenEigenspace_mem_of_invariant (T := T) (by simp) fun β x _ b => q β x b A a)))
  obtain ⟨κ, -, N, c, d, f⟩ := exists_weight_vector_not_killedByPow g l z b
  obtain ⟨w, x, y⟩ := exists_complementary_weight_not_killedByPow_one t nd s c (apply_mem_maxGenEigenspace_sub d a) fun q => f fun _ _ => by rw [q, map_zero]
  have := F _ _ _ x y
  have := F _ _ _ (apply_mem_maxGenEigenspace_sub d a) f
  simp at *; linarith
omit z
theorem exists_weight_sum_decomposition {k : ℕ} (z : u ^ (k + 2) = ⊥) {A} (a : A ∈ u ^ (k + 1)) (f : Dual K V) (o : f (A v) ≠ 0) : ∃ (γ κ : Fin 2 → K) (x : Fin 2 → V) (c : Fin (k + 1) → K), (∀ i, x i ∈ T.maxGenEigenspace (γ i) ∧ killedByPow u 1 (x i) ∧ κ i ∈ L ∧ hasLengthTwoVector T u (γ i + κ i)) ∧
    (∀ i, c i ∈ L) ∧ e = ∑ i, γ i + ∑ i, c i ∧ f (x 0) ≠ 0 ∧ ω v (x 1) ≠ 0 := by
  classical
  have B : ∀ γ y, ∀ A ∈ u ^ (k + 1), A y ∈ T.maxGenEigenspace γ → A y ≠ 0 → killedByPow u 1 (A y) ∧ ∃ κ ∈ L, hasLengthTwoVector T u (γ + κ) := fun γ y A a h o => ⟨fun N m => congrArg (· y) (z.le (by rw [← add_comm 1 (k + 1), pow_add]; exact mul_mem_mul m a) : N * A = 0), by
    by_contra! q
    refine o (disjoint_def.1 (T.independent_maxGenEigenspace γ) _ h ?_)
    rw [pow_succ'] at a
    refine Submodule.mul_induction_on a (C := fun A => A y ∈ ⨆ j, ⨆ _ : j ≠ γ, T.maxGenEigenspace j) (fun N m C c => ?_) fun _ _ => add_mem
    obtain ⟨N, d, w, i, rfl⟩ := mem_sup.1 (le_sup_sq_of_weight_vectors_mem g l (I := comap (LinearMap.applyₗ (C y)) (⨆ j, ⨆ _ : j ≠ γ, T.maxGenEigenspace j)) (fun κ j N m p => le_of_maxGenEigenspace_mem_of_invariant (T := T) (S := ⨅ A ∈ u ^ 2, LinearMap.ker A) (I := comap N _) (fun x i => by
      simp only [mem_iInf, LinearMap.mem_ker] at i ⊢; exact fun A a => by simpa [kaA, i A a] using i _ (adjoint_mem_pow g l 2 A a)) (fun β x i b => (em (β - κ = γ)).elim (fun w => by
        simp [not_not.1 (fun n => q κ j ⟨x, eq_add_of_sub_eq w ▸ b, n, by simpa [killedByPow] using i⟩) N ((pow_one u).ge m)]) fun w => mem_comap.2 (mem_iSup_of_mem (β - κ) (mem_iSup_of_mem w (apply_mem_maxGenEigenspace_sub p b)))) (by
      simp only [mem_iInf]; exact fun A a => LinearMap.congr_fun (z.le (by rw [add_comm, pow_add]; exact mul_mem_mul a c) : A * C = 0) y)) m)
    rwa [add_mul, show w * C = 0 from z.le (by rw [add_comm, pow_add]; exact mul_mem_mul i c), add_zero]⟩
  have G : ∀ n, u ^ n ≤ span K {A | A ∈ u ^ n ∧ ∃ A' ∈ u ^ n, ∃ c : Fin n → K, (∀ i, c i ∈ L) ∧ (∀ x y, ω (A x) y = ω x (A' y)) ∧ ∀ β, ∀ x ∈ T.maxGenEigenspace β, A x ∈ T.maxGenEigenspace (β - ∑ i, c i) ∧ A' x ∈ T.maxGenEigenspace (β - ∑ i, c i)} ⊔ u ^ (n + 1) := fun n => by
    induction n with
    | zero => exact le_sup_of_le_left ((pow_zero u).trans_le (one_le.2 (subset_span ⟨one_le.1 (pow_zero u).ge, 1, one_le.1 (pow_zero u).ge, 0, nofun, fun _ _ => rfl, by simp⟩)))
    | succ n i =>
      generalize hS : {A | A ∈ u ^ (n + 1) ∧ _} = S
      refine (pow_succ' u n).trans_le ((mul_le_mul_right i _).trans ((Submodule.mul_sup ..).trans_le (sup_le (mul_le.2 fun N m A a => span_induction (fun A ⟨a, A', a', c, c1, c2, c3⟩ => ?_) (by simp) (fun _ _ _ _ i j => mul_add N _ _ ▸ add_mem i j)
        (fun c _ _ i => (mul_smul_comm c N _).symm ▸ smul_mem _ c i) a) (le_sup_of_le_right (pow_succ' ..).ge))))
      obtain ⟨N, d, w, j, rfl⟩ := mem_sup.1 (le_sup_sq_of_weight_vectors_mem g l (I := comap (LinearMap.mulRight K A) (span K _)) (fun κ j N m p => subset_span (s := S) <| hS.le ⟨pow_succ' u n ▸ mul_mem_mul m a, -(A' * N), neg_mem (pow_succ u n ▸ mul_mem_mul a' m), Fin.cons κ c, Fin.cases j c1,
        fun x y => by simpa [← c2, eq_neg_iff_add_eq_zero] using s N m (A x) y, fun β x h => by rw [Fin.sum_cons, ← sub_sub]; exact ⟨(sub_right_comm β _ _ ▸ apply_mem_maxGenEigenspace_sub p (c3 β x h).1 :), neg_mem (c3 _ _ (apply_mem_maxGenEigenspace_sub p h)).2⟩⟩) m)
      exact add_mul N w A ▸ add_mem (mem_sup_left d) (mem_sup_right (by rw [add_assoc, add_comm, pow_add]; exact mul_mem_mul j a))
  obtain ⟨A, ⟨a, A', a', c, c1, c2, c3⟩, o⟩ := Set.not_subset.1 fun q => o ((span_le (p := LinearMap.ker (f ∘ₗ LinearMap.applyₗ v))).2 q (by simpa only [z, sup_bot_eq] using G _ a))
  obtain ⟨y, hy, -⟩ := nd f
  obtain ⟨d, d1, rfl⟩ := (mem_iSup_iff_exists_finsupp ..).1 (T.iSup_maxGenEigenspace_eq_top.ge (trivial : v ∈ ⊤))
  obtain ⟨d', d2, rfl⟩ := (mem_iSup_iff_exists_finsupp ..).1 (T.iSup_maxGenEigenspace_eq_top.ge (trivial : y ∈ ⊤))
  obtain ⟨β, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := d.support) (f := fun β => f (A (d β))) (by simpa [Finsupp.sum] using o)
  obtain ⟨β', -, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := d'.support) (f := fun β' => ω (A (d β)) (d' β')) (by simpa [Finsupp.sum, ← hy] using o)
  have w := add_eq_of_pairing_ne_zero t (c3 _ _ (d1 β)).1 (d2 β') q
  obtain ⟨x0, κ0, y0⟩ := B _ _ A a (c3 _ _ (d1 β)).1 fun z => o (by simp [z])
  obtain ⟨x1, κ1, y1⟩ := B _ _ A' a' (c3 _ _ (d2 β')).2 fun z => q (by simp [c2, z])
  refine ⟨![_, _], ![κ0, κ1], ![_, _], c, Fin.forall_fin_two.2 ⟨⟨(c3 _ _ (d1 β)).1, x0, y0⟩, (c3 _ _ (d2 β')).2, x1, y1⟩, c1, by simp [← w]; ring, o, ?_⟩
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single β (fun b _ n => by_contra fun r => n (by linear_combination add_eq_of_pairing_ne_zero t (d1 b) (c3 _ _ (d2 β')).2 r - w)) fun n => by simp [Finsupp.notMem_support_iff.1 n]]
  exact c2 .. ▸ q
end ProPGrothendieck.SO.A.U
