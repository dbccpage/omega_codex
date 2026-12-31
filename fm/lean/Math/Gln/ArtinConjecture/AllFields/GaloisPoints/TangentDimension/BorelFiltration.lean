import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
noncomputable section
namespace ArtinAllFields.Gal.Count
open Module Finset
variable {k Z X : Type} [Field k] [AddCommGroup Z] [Module k Z] [AddCommGroup X] [Module k X] {P P' Q Q' : Z → Prop} {r r' : ℤ}

variable (k) in
def Cut (P Q : Z → Prop) (r : ℤ) : Prop := ∃ s : Finset (Dual k Z), s.card ≤ r ∧ ∀ x, P x → (∀ φ ∈ s, φ x = 0) → Q x

theorem Cut.imp (h : Cut k P Q r) (l : r ≤ r') (i : ∀ x, (P x → Q x) → P' x → Q' x) : Cut k P' Q' r' :=
  let ⟨s, a, c⟩ := h; ⟨s, a.trans l, fun x m e => i x (c x · e) m⟩
theorem Cut.mono (h : Cut k P Q r) (l : r ≤ r') : Cut k P Q r' := h.imp l fun _ => id

theorem cut_of {I : Type} (s : Finset I) (φ : I → Dual k Z) (l : s.card ≤ r) (h : ∀ x, P x → (∀ i ∈ s, φ i x = 0) → Q x) :
    Cut k P Q r := by
  classical
  exact ⟨s.image φ, (Int.ofNat_le.2 card_image_le).trans l, by simpa using h⟩

theorem Cut.comap (h : Cut k P Q r) (f : X →ₗ[k] Z) : Cut k (fun x => P (f x)) (fun x => Q (f x)) r :=
  let ⟨s, a, c⟩ := h; cut_of s (· ∘ₗ f) a fun _ => c _

theorem Cut.trans (h : Cut k P Q r) (h' : Cut k (fun x => P x ∧ Q x) Q' r') : Cut k P Q' (r + r') := by
  classical
  obtain ⟨s, a, c⟩ := h
  obtain ⟨s', a', c'⟩ := h'
  refine ⟨s ∪ s', by have := card_union_le s s'; omega, fun x m e => ?_⟩
  rw [forall_mem_union] at e
  exact c' x ⟨m, c x m e.1⟩ e.2

theorem Cut.all {I : Type} (J : Finset I) {P Q : I → Z → Prop} {r : I → ℤ} (h : ∀ i ∈ J, Cut k (P i) (Q i) (r i)) :
    Cut k (fun _ => True) (fun x => ∀ i ∈ J, P i x → Q i x) (∑ i ∈ J, r i) := by
  classical
  choose! s a c using h
  exact ⟨J.biUnion s, (Int.ofNat_le.2 card_biUnion_le).trans (by push_cast; exact sum_le_sum a),
    fun x _ e i m q => c i m x q fun φ n => e φ (mem_biUnion.2 ⟨i, m, n⟩)⟩

theorem cut_lin [FiniteDimensional k X] (f : Z →ₗ[k] X) (l : finrank k X ≤ r) (h : ∀ x, P x → f x = 0 → Q x) : Cut k P Q r :=
  cut_of univ (fun i => (finBasis k X).coord i ∘ₗ f) (by simpa) fun x m e =>
    h x m ((finBasis k X).forall_coord_eq_zero_iff.1 fun i => e i (mem_univ _))

theorem cut_sub (U : Submodule k Z) [FiniteDimensional k U] : Cut k (· ∈ U) (· = 0) (finrank k U) := by
  obtain ⟨f, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  exact cut_lin f le_rfl fun x m h => congrArg Subtype.val ((LinearMap.congr_fun e ⟨x, m⟩).symm.trans h)

theorem cut_ker (U : Submodule k Z) [FiniteDimensional k U] (f : Z →ₗ[k] X) (h : ∀ y, ∃ x ∈ U, f x = y) :
    Cut k (fun x => x ∈ U ∧ f x = 0) (· = 0) (finrank k U - finrank k X) := by
  refine (cut_sub ((LinearMap.ker (f ∘ₗ U.subtype)).map U.subtype)).imp ?_ fun x i m => i ⟨⟨x, m.1⟩, m.2, rfl⟩
  have := (f ∘ₗ U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 fun y => let ⟨x, m, e⟩ := h y; ⟨⟨x, m⟩, e⟩, finrank_top] at this
  rw [Submodule.finrank_map_subtype_eq]; omega

theorem Cut.finrank_le (h : Cut k (fun _ : Z => True) (· = 0) r) : FiniteDimensional k Z ∧ finrank k Z ≤ r := by
  obtain ⟨s, a, c⟩ := h
  have i : Function.Injective (LinearMap.pi fun φ : s => φ.1) :=
    (injective_iff_map_eq_zero _).2 fun x e => c x trivial fun φ m => congrFun e ⟨φ, m⟩
  exact ⟨.of_injective _ i, le_trans (by simpa using LinearMap.finrank_le_finrank_of_injective i) a⟩

theorem exists_coords [FiniteDimensional k Z] {I : Type} (φ : I → Dual k Z) :
    ∃ s : Finset I, s.card ≤ finrank k Z ∧ ∀ x, (∀ i ∈ s, φ i x = 0) → ∀ i, φ i x = 0 := by
  classical
  obtain ⟨κ, a, -, e, li⟩ := exists_linearIndependent' k φ
  have := li.finite
  let _ := Fintype.ofFinite κ
  refine ⟨univ.image a, card_image_le.trans (by simpa using li.fintype_card_le_finrank), fun x h i => ?_⟩
  have : Submodule.span k (Set.range (φ ∘ a)) ≤ LinearMap.ker (Dual.eval k Z x) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun j => h _ (by simp))
  exact this (e.ge (Submodule.subset_span ⟨i, rfl⟩))

variable {n : ℕ} {u : Bool} {i l m : Fin (n + 1)}

def pos (u : Bool) (i : Fin (n + 1)) : ℕ := if u then i else n - i
theorem out_iff : Out u i l ↔ pos u l < pos u i := by cases u <;> simp [Out, pos]; omega
theorem pos_inj (u) : pos u i = pos u l ↔ i = l := by cases u <;> simp [pos] <;> omega
theorem pos_le (u) (i : Fin (n + 1)) : pos u i ≤ n := by cases u <;> simp [pos]; omega
theorem exists_pos (u) {a : ℕ} (h : a ≤ n) : ∃ i : Fin (n + 1), pos u i = a := by
  cases u
  · exact ⟨⟨n - a, by omega⟩, by simp [pos]; omega⟩
  · exact ⟨⟨a, by omega⟩, rfl⟩

variable (n u) in
def roots : Finset (Fin (n + 1) × Fin (n + 1)) := {a | pos u a.1 < pos u a.2}
@[simp] theorem mem_roots {a} : a ∈ roots n u ↔ pos u a.1 < pos u a.2 := by simp [roots]
def β (n : ℕ) : ℕ := (n + 1) * (n + 2) / 2
theorem two_β (n) : 2 * β n = (n + 1) * (n + 2) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)
variable (n u) in
theorem card_roots : (roots n u).card + (n + 1) = β n := by
  have a : (roots n u).card = ∑ i : Fin (n + 1), ∑ l : Fin (n + 1), if pos u i < pos u l then 1 else 0 := by
    rw [roots, card_filter, Fintype.sum_prod_type]
  have c : ∑ i : Fin (n + 1), ∑ l : Fin (n + 1), ((if pos u i < pos u l then 1 else 0) + (if pos u l < pos u i then 1 else 0) +
      if i = l then 1 else 0) = ∑ i : Fin (n + 1), ∑ l : Fin (n + 1), 1 :=
    sum_congr rfl fun i _ => sum_congr rfl fun l _ => by simp only [← pos_inj u]; split_ifs <;> omega
  simp only [sum_add_distrib] at c
  rw [← a, sum_comm, ← a] at c
  simp at c
  linarith [two_β n]

variable (k n u) in
theorem finrank_tri : finrank k (tri n k u) = β n := by
  let s := roots n u ∪ univ.diag
  have hs (i l) : (i, l) ∈ s ↔ ¬ Out u i l := by simp [s, out_iff, ← pos_inj u]; omega
  let e : tri n k u ≃ₗ[k] (s → k) :=
    { toFun y a := y.1 a.1.1 a.1.2, map_add' _ _ := rfl, map_smul' _ _ := rfl
      invFun c := ⟨.of fun i l => if h : (i, l) ∈ s then c ⟨_, h⟩ else 0, fun i l h => by simp [hs, h]⟩
      left_inv y := by ext i l; by_cases h : Out u i l <;> simp [hs, h, y.2 i l]
      right_inv c := by ext a; simp }
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_coe, card_union_of_disjoint, ← card_roots n u]
  · simp
  · exact disjoint_left.2 fun a h h' => by simp_all

def Fil (u : Bool) (a : ℕ) (y : Mat n k) : Prop := ∀ i l, pos u l < pos u i + a → y i l = 0
variable {a c : ℕ} {x y : Mat n k}
theorem fil_zero : Fil u 0 y ↔ y ∈ tri n k u := by simp [Fil, mem_tri, out_iff]
theorem Fil.mul (hx : Fil u a x) (hy : Fil u c y) : Fil u (a + c) (x * y) := fun i l h => by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun j _ => mul_eq_zero.2 (Or.imp (hx i j) (hy j l) (by omega))
theorem Fil.mul_apply (hx : Fil u a x) (hy : Fil u c y) (m) (h : pos u m = pos u i + a) (h' : pos u l = pos u m + c) :
    (x * y) i l = x i m * y m l := by
  rw [Matrix.mul_apply]
  refine Fintype.sum_eq_single m fun j e => mul_eq_zero.2 (Or.imp (hx i j) (hy j l) ?_)
  rw [Ne, ← pos_inj u] at e; omega
theorem mul_diag (hx : x ∈ tri n k u) (hy : y ∈ tri n k u) (i) : (x * y) i i = x i i * y i i :=
  (fil_zero.2 hx).mul_apply (fil_zero.2 hy) i rfl rfl
theorem mul_next (hx : x ∈ tri n k u) (hy : y ∈ tri n k u) (h : pos u l = pos u i + 1) :
    (x * y) i l = x i i * y i l + x i l * y l l := by
  rw [Matrix.mul_apply]
  refine Fintype.sum_eq_add i l (by rintro rfl; omega) fun j e => mul_eq_zero.2 (Or.imp (fil_zero.2 hx i j) (fil_zero.2 hy j l) ?_)
  simp only [Ne, ← pos_inj u] at e; omega
theorem fil_comm (hx : x ∈ tri n k u) (hy : y ∈ tri n k u) : Fil u 1 (x * y - y * x) := fun i l h => by
  rcases eq_or_ne i l with rfl | e
  · simp [mul_diag hx hy, mul_diag hy hx, mul_comm]
  rw [Ne, ← pos_inj u] at e
  rw [← fil_zero] at hx hy
  simp [hx.mul hy i l (by omega), hy.mul hx i l (by omega)]
theorem comm_next (hx : x ∈ tri n k u) (hy : y ∈ tri n k u) (h : pos u l = pos u i + 1) :
    (x * y - y * x) i l = (x i i - x l l) * y i l - x i l * (y i i - y l l) := by
  rw [Matrix.sub_apply, mul_next hx hy h, mul_next hy hx h]; ring

theorem eq_tri (A : Submodule k (Mat n k)) (le : A ≤ tri n k u) (mul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A)
    (h0 : ∀ c, ∃ x ∈ A, x.diag = c) (h1 : ∀ i l, pos u l = pos u i + 1 → ∃ x ∈ A, ∃ y ∈ A, (x * y - y * x) i l ≠ 0) :
    A = tri n k u := by
  choose E m e using fun i => h0 (Pi.single i 1)
  have f (i) := fil_zero.2 (le (m i))
  replace e (i j) : E i j j = if j = i then 1 else 0 := (congrFun (e i) j).trans (Pi.single_apply ..)
  have h2 (a i) : ∀ l, pos u l = pos u i + a → ∃ x ∈ A, Fil u a x ∧ x i l ≠ 0 := by
    induction a with
    | zero => intro l h; obtain rfl := (pos_inj u).1 h; exact ⟨_, m l, f l, by simp [e]⟩
    | succ a ih =>
      intro l h
      obtain ⟨j, hj⟩ := exists_pos (n := n) u (a := pos u i + a) (by have := pos_le u l; omega)
      obtain ⟨w, w1, w2, w3⟩ := ih j hj
      obtain ⟨x, hx, y, hy, q⟩ := h1 j l (by omega)
      have c := fil_comm (le hx) (le hy)
      refine ⟨_, mul _ w1 _ (sub_mem (mul _ hx _ hy) (mul _ hy _ hx)), w2.mul c, ?_⟩
      rw [w2.mul_apply c j hj (by omega)]; exact mul_ne_zero w3 q
  have h3 (c) : ∀ a, a + c = n + 1 → ∀ y, Fil u a y → y ∈ A := by
    induction c with
    | zero => intro a h y hy; convert A.zero_mem; ext i l; exact hy i l (by have := pos_le u l; omega)
    | succ c ih =>
      intro a h y hy
      replace ih := ih (a + 1) (by omega)
      rw [Matrix.matrix_eq_sum_single y]
      refine sum_mem fun i _ => sum_mem fun l _ => ?_
      rcases lt_trichotomy (pos u l) (pos u i + a) with q | q | q
      · simp [hy i l q]
      · obtain ⟨x, x1, x2, x3⟩ := h2 a i l q
        refine (A.sub_mem_iff_left (A.smul_mem (y i l / x i l) (mul _ (mul _ (m i) _ x1) _ (m l)))).1 (ih _ fun i' l' q' => ?_)
        rw [Matrix.sub_apply, Matrix.smul_apply]
        by_cases t : pos u l' = pos u i' + a
        · rw [((f i).mul x2).mul_apply (f l) l' (by omega) rfl, (f i).mul_apply x2 i' rfl t, e, e]
          by_cases a : i' = i <;> by_cases c : l' = l <;> simp [a, c, x3, Matrix.single_apply, @eq_comm _ i i', @eq_comm _ l l']
        · rw [((f i).mul x2).mul (f l) _ _ (by omega), Matrix.single_apply, if_neg (by rintro ⟨rfl, rfl⟩; omega)]; simp
      · exact ih _ fun i' l' q' => by rw [Matrix.single_apply, if_neg (by rintro ⟨rfl, rfl⟩; omega)]
  exact le.antisymm fun y hy => h3 _ 0 (zero_add _) y (fil_zero.2 hy)

end ArtinAllFields.Gal.Count
