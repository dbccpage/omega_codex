import Gln.GaussianModel.AllRanks.Toric.Basic

noncomputable section

namespace Grand

open Finset MvPolynomial

variable {E E' E'' : Type} [AddCommGroup E] [AddCommGroup E'] [AddCommGroup E''] {ι : Type*} {D D' P Q H : Val E → ℝ} {d : ℕ}

namespace Chow

def mk : MvPolynomial (Val E → ℝ) ℝ →ₐ[ℝ] Chow E := Ideal.Quotient.mkₐ ℝ _

@[simp] theorem mk_X : mk (X D) = of D := by unfold of; rfl

theorem mk_surjective : Function.Surjective (mk (E := E)) := Ideal.Quotient.mk_surjective

theorem mk_relation {p} (h : Toric.Relation (E := E) p) : mk p = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span h)

theorem of_eq_zero_of_not_isToric (h : ¬IsToric D) : of D = 0 := mk_X.symm.trans (mk_relation (.junk h))

theorem of_add (a : IsToric D) (b : IsToric D') : of (D + D') = of D + of D' := by
  simpa [sub_sub, sub_eq_zero] using mk_relation (.add a b)

@[simp] theorem of_unit (φ : E) : of (fun G : Val E => G φ) = 0 := mk_X.symm.trans (mk_relation (.unit φ))

@[simp] theorem of_zero : of (0 : Val E → ℝ) = 0 := by simpa using of_add (E := E) .zero .zero

@[simp] theorem of_neg (D : Val E → ℝ) : of (-D) = -of D := by
  by_cases a : IsToric D
  · exact eq_neg_of_add_eq_zero_left (by simp [← of_add a.neg a])
  · simp [of_eq_zero_of_not_isToric, a]

theorem of_sub (a : IsToric D) (b : IsToric D') : of (D - D') = of D - of D' := by simp [sub_eq_add_neg, of_add a b.neg]

@[simps] def ofHom : Toric.divisors E →+ Chow E where
  toFun D := of D.1
  map_zero' := of_zero
  map_add' a b := of_add a.2 b.2

theorem of_sum {s : Finset ι} {D : ι → Val E → ℝ} (a : ∀ i ∈ s, IsToric (D i)) : of (∑ i ∈ s, D i) = ∑ i ∈ s, of (D i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h => rw [forall_mem_cons] at a; rw [sum_cons, sum_cons, of_add a.1 (.sum a.2), h a.2]

theorem of_nsmul (a : IsToric D) (n : ℕ) : of (n • D) = n • of D := map_nsmul ofHom n ⟨D, a⟩

theorem of_zsmul (a : IsToric D) (n : ℤ) : of (n • D) = n • of D := map_zsmul ofHom n ⟨D, a⟩

theorem of_natCast_smul (a : IsToric D) (n : ℕ) : of ((n : ℝ) • D) = (n : ℝ) • of D := by simp only [Nat.cast_smul_eq_nsmul, of_nsmul a]

theorem of_ratCast_smul [Module ℚ E] (a : IsToric D) (q : ℚ) : of ((q : ℝ) • D) = (q : ℝ) • of D := by
  have e : (q.den : ℝ) * q = q.num := mod_cast q.den_mul_eq_num
  refine smul_right_injective _ (r := (q.den : ℝ)) (mod_cast q.den_ne_zero) ?_
  simp only [← of_natCast_smul (a.ratCast_smul q), smul_smul, e, Int.cast_smul_eq_zsmul, of_zsmul a]

theorem of_smul [Module ℚ E] (a : IsToric D) (q : ℚ) : of (q • D) = (q : ℝ) • of D := by
  rw [← of_ratCast_smul a, Rat.cast_smul_eq_qsmul]

theorem of_add_unit (a : IsToric D) (φ : E) : of (fun G : Val E => D G + G φ) = of D := (of_add a (isToric_unit φ)).trans (by simp)

theorem of_sub_unit (a : IsToric D) (φ : E) : of (fun G : Val E => D G - G φ) = of D := (of_sub a (isToric_unit φ)).trans (by simp)

theorem prod_eq_zero {s : Finset ι} {D : ι → Val E → ℝ} (h : ∀ G, ∃ i ∈ s, D i G = 0) : ∏ i ∈ s, of (D i) = 0 := by
  classical
  have key (D : ι → Val E → ℝ) (a : ∀ i ∈ s, IsToric (D i)) (p : ∀ i, 0 ≤ D i) (h : ∀ G, ∃ i ∈ s, D i G = 0) : ∏ i ∈ s, of (D i) = 0 := by
    have := mk_relation (.apart (fun i => D (s.equivFin.symm i)) (fun i => a _ (coe_mem _)) (fun _ => p _) fun G =>
      let ⟨i, m, e⟩ := h G; ⟨s.equivFin ⟨i, m⟩, by simpa⟩)
    rw [← prod_coe_sort, ← s.equivFin.symm.prod_comp]
    simpa using this
  by_cases a : ∀ i ∈ s, IsToric (D i)
  · have e : ∀ i ∈ s, of (D i) = of (D i)⁺ + -of (D i)⁻ := fun i m => by
      rw [← sub_eq_add_neg, ← of_sub (a i m).posPart (a i m).negPart, posPart_sub_negPart]
    rw [prod_congr rfl e, prod_add]
    refine sum_eq_zero fun t m => ?_
    have := key (fun i => if i ∈ t then (D i)⁺ else (D i)⁻) (fun i m => by split_ifs; exacts [(a i m).posPart, (a i m).negPart])
      (fun i => by split_ifs; exacts [posPart_nonneg _, negPart_nonneg _]) fun G => (h G).imp fun i h => ⟨h.1, by split_ifs <;> simp [h.2]⟩
    rw [← prod_sdiff (mem_powerset.1 m), prod_congr rfl (g := fun i => of (D i)⁻) (by simp +contextual),
      prod_congr rfl (s₁ := t) (g := fun i => of (D i)⁺) (by simp +contextual)] at this
    rw [prod_neg]; linear_combination (-1) ^ #(s \ t) * this
  · push Not at a
    obtain ⟨i, m, a⟩ := a
    exact Finset.prod_eq_zero m (of_eq_zero_of_not_isToric a)

theorem of_mul_of_eq_zero (h : ∀ G, D G = 0 ∨ D' G = 0) : of D * of D' = 0 := by
  simpa using prod_eq_zero (s := univ) (D := ![D, D']) (by simpa using h)

theorem of_mul_prod_congr {s : Finset ι} {F : ι → Val E → ℝ} (a : IsToric D) (b : IsToric D') (h : ∀ G, (∀ i ∈ s, F i G ≠ 0) → D G = D' G) :
    of D * ∏ i ∈ s, of (F i) = of D' * ∏ i ∈ s, of (F i) := by
  have := prod_eq_zero (s := insertNone s) (D := fun i => i.elim (D - D') F) fun G => by
    by_cases c : ∀ i ∈ s, F i G ≠ 0
    · exact ⟨none, by simp, by simp [h G c]⟩
    · push Not at c
      exact let ⟨i, m, e⟩ := c; ⟨some i, by simpa, e⟩
  simpa [of_sub a b, sub_mul, sub_eq_zero] using this

theorem of_mul_congr (a : IsToric D) (b : IsToric D') (h : ∀ G, H G ≠ 0 → D G = D' G) : of D * of H = of D' * of H := by
  simpa using of_mul_prod_congr (s := {()}) (F := fun _ => H) a b (by simpa using h)

theorem of_posPart_sq (φ : E) : of (fun G : Val E => max (G φ) 0) ^ 2 = 0 := by
  rw [sq]
  nth_rw 1 [← of_sub_unit (by fun_prop) φ]
  exact of_mul_of_eq_zero fun G => by rcases le_total (G φ) 0 with h | h <;> simp [h]

theorem of_abs_sq (φ : E) : of (fun G : Val E => |G φ|) ^ 2 = 0 := by
  rw [← of_posPart_sq (φ + φ), ← of_add_unit (by fun_prop) φ]
  congr 2; ext G
  rcases le_total (G φ) 0 with h | h
  · simp [abs_of_nonpos h, add_nonpos h h]
  · simp [abs_of_nonneg h, h]

@[elab_as_elim] theorem induction {p : Chow E → Prop} (x : Chow E) (add : ∀ x y, p x → p y → p (x + y))
    (prod : ∀ (c : ℝ) (k : ℕ) (P : Fin k → Val E → ℝ), (∀ i, IsPolytope (P i)) → p (c • ∏ i, of (P i))) : p x := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  induction f using MvPolynomial.induction_on generalizing p with
  | C c => simpa [Algebra.algebraMap_eq_smul_one] using prod c 0 ![] (by simp)
  | add f g a b => rw [map_add]; exact add _ _ (a add prod) (b add prod)
  | mul_X f D h =>
    rw [map_mul, mk_X]
    refine h (p := fun x => p (x * of D)) (fun x y a b => by rw [add_mul]; exact add _ _ a b) fun c k P a => ?_
    by_cases t : IsToric D
    · obtain ⟨A, B, u, v, rfl⟩ := t
      convert add _ _ (prod c _ (Fin.cons A P) (Fin.cases u a)) (prod (-c) _ (Fin.cons B P) (Fin.cases v a)) using 1
      simp only [of_sub u.toric v.toric, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Algebra.smul_def, map_neg]; ring
    · simpa [of_eq_zero_of_not_isToric t] using prod 0 k P a

variable {A : Type*} [CommRing A] [Algebra ℝ A]

theorem algHom_ext {f g : Chow E →ₐ[ℝ] A} (h : ∀ P, IsPolytope P → f (of P) = g (of P)) : f = g :=
  AlgHom.ext fun x => induction x (by simp +contextual) fun c k P a => by simp [h _ (a _)]

theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module ℝ M] {f g : Chow E →ₗ[ℝ] M}
    (h : ∀ (k : ℕ) (P : Fin k → Val E → ℝ), (∀ i, IsPolytope (P i)) → f (∏ i, of (P i)) = g (∏ i, of (P i))) : f = g :=
  LinearMap.ext fun x => induction x (by simp +contextual) fun c k P a => by simp only [map_smul, h k P a]

structure Obeys (f : (Val E → ℝ) → A) : Prop where
  add {D D' : Val E → ℝ} : IsToric D → IsToric D' → f (D + D') = f D + f D'
  unit (φ : E) : f (fun G => G φ) = 0
  apart {k : ℕ} (D : Fin k → Val E → ℝ) : (∀ i, IsToric (D i)) → (∀ i, 0 ≤ D i) → (∀ G, ∃ i, D i G = 0) → ∏ i, f (D i) = 0

open Classical in
def Obeys.lift {f : (Val E → ℝ) → A} (h : Obeys f) : Chow E →ₐ[ℝ] A :=
  Ideal.Quotient.liftₐ _ (aeval fun D => if IsToric D then f D else 0) fun _ m => RingHom.mem_ker.1 <| Ideal.span_le.2 (by
    rintro _ (a | ⟨a, b⟩ | φ | ⟨D, a, b, c⟩)
    · simp [a]
    · simp [a, b, a.add b, h.add]
    · simp [h.unit]
    · simp [a, h.apart D a b c]) m

theorem Obeys.lift_of {f : (Val E → ℝ) → A} (h : Obeys f) (a : IsToric D) : h.lift (of D) = f D := by
  rw [← mk_X]; exact (aeval_X ..).trans (by simp [a])

def map (f : E →+ E') : Chow E →ₐ[ℝ] Chow E' :=
  Obeys.lift (f := fun D => of fun G : Val E' => D (G.comp f))
    ⟨fun a b => of_add (a.comp f) (b.comp f), fun φ => of_unit (f φ), fun _ _ _ h => prod_eq_zero fun G => by simpa using h _⟩

theorem map_of (f : E →+ E') (a : IsToric D) : map f (of D) = of fun G : Val E' => D (G.comp f) := Obeys.lift_of _ a

theorem map_of_eq_zero_of_not_isToric (f : E →+ E') (a : ¬IsToric D) : map f (of D) = 0 := by simp [of_eq_zero_of_not_isToric a]

@[simp] theorem map_id : map (.id E) = .id ℝ _ := algHom_ext fun _ p => map_of _ p.toric

theorem map_comp (g : E' →+ E'') (f : E →+ E') : map (g.comp f) = (map g).comp (map f) :=
  algHom_ext fun _ p => by simp [map_of _ p.toric, map_of _ (p.toric.comp f), AddMonoidHom.comp_assoc]

end Chow

open Chow (of)

namespace Numbers

variable (Y : Numbers E d) {s : Finset ι} {F F' : ι → Val E → ℝ}

@[ext] theorem ext {Y Z : Numbers E d} (h : Y.num = Z.num) : Y = Z := by cases Y; cases Z; congr

theorem prod_eq_zero (F : ι → Val E → ℝ) (h : #s ≠ d) : Y.num (∏ i ∈ s, of (F i)) = 0 := by
  rw [← prod_coe_sort, ← s.equivFin.symm.prod_comp]; exact Y.graded _ h

theorem mul_prod_nonneg (h : 0 ≤ D) (p : ∀ i ∈ s, IsPolytope (F i)) : 0 ≤ Y.num (of D * ∏ i ∈ s, of (F i)) := by
  rw [← prod_coe_sort, ← s.equivFin.symm.prod_comp]; exact Y.nonneg h fun _ => p _ (coe_mem _)

theorem mul_pow_nonneg (h : 0 ≤ D) (p : IsPolytope P) (k : ℕ) : 0 ≤ Y.num (of D * of P ^ k) := by
  simpa using Y.mul_prod_nonneg (s := range k) h fun _ _ => p

theorem mul_prod_mono (a : IsToric D) (b : IsToric D') (h : D ≤ D') (p : ∀ i ∈ s, IsPolytope (F i)) :
    Y.num (of D * ∏ i ∈ s, of (F i)) ≤ Y.num (of D' * ∏ i ∈ s, of (F i)) := by
  simpa [Chow.of_sub b a, sub_mul] using Y.mul_prod_nonneg (sub_nonneg.2 h) p

theorem prod_nonneg (n : s.Nonempty) (p : ∀ i ∈ s, IsPolytope (F i)) : 0 ≤ Y.num (∏ i ∈ s, of (F i)) := by
  classical
  obtain ⟨i, m⟩ := n
  obtain ⟨φ, -, h⟩ := (p i m).exists_vertex 0
  rw [← mul_prod_erase _ _ m]
  simpa using Y.mul_prod_mono (s := s.erase i) (isToric_unit φ) (p i m).toric h fun j m => p j (mem_of_mem_erase m)

theorem prod_mono (p : ∀ i ∈ s, IsPolytope (F i)) (q : ∀ i ∈ s, IsPolytope (F' i)) (h : ∀ i ∈ s, F i ≤ F' i) :
    Y.num (∏ i ∈ s, of (F i)) ≤ Y.num (∏ i ∈ s, of (F' i)) := by
  classical
  have key (t : Finset ι) (l : t ⊆ s) : Y.num (∏ i ∈ s, of (F i)) ≤ Y.num (∏ i ∈ s, of (if i ∈ t then F' i else F i)) := by
    induction t using Finset.induction with
    | empty => simp
    | insert i t n ih =>
      obtain ⟨m, l⟩ := insert_subset_iff.1 l
      refine (ih l).trans ?_
      rw [← mul_prod_erase _ _ m, ← mul_prod_erase _ _ m]
      simp only [n, mem_insert_self, ↓reduceIte]
      convert Y.mul_prod_mono (s := s.erase i) (F := fun j => if j ∈ t then F' j else F j) (p i m).toric (q i m).toric (h i m) (fun j m => ?_) using 5 with j m
      · simp [ne_of_mem_erase m]
      · split_ifs; exacts [q j (mem_of_mem_erase m), p j (mem_of_mem_erase m)]
  simpa +contextual using key s subset_rfl

def comap (Y : Numbers E' d) (f : E →+ E') : Numbers E d where
  num := Y.num ∘ₗ (Chow.map f).toLinearMap
  graded D h := by
    by_cases a : ∀ i, IsToric (D i)
    · simpa [Chow.map_of f (a _)] using Y.graded _ h
    · obtain ⟨i, a⟩ := not_forall.1 a
      rw [Finset.prod_eq_zero (mem_univ i) (Chow.of_eq_zero_of_not_isToric a), map_zero]
  nonneg {_ D P} h p := by
    by_cases a : IsToric D
    · simpa [Chow.map_of f a, Chow.map_of f (p _).toric] using Y.nonneg (D := fun G => D (G.comp f)) (fun _ => h _) fun i => (p i).comp f
    · simp [Chow.of_eq_zero_of_not_isToric a]

@[simp] theorem comap_num (Y : Numbers E' d) (f : E →+ E') (x) : (Y.comap f).num x = Y.num (Chow.map f x) := rfl

end Numbers

end Grand
