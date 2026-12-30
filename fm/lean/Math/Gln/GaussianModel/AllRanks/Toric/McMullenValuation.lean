import Gln.GaussianModel.AllRanks.Toric.Chow
import Gln.GaussianModel.AllRanks.Toric.ConvexPolytopes

noncomputable section

namespace Grand.Toric

open Finset IsNilpotent
open Chow (of)

variable {E : Type} [AddCommGroup E] {D D' P Q : Val E → ℝ} {A : Type*} [CommRing A]

theorem _root_.Grand.Chow.isNilpotent (D : Val E → ℝ) : IsNilpotent (of D) := by
  have key {P : Val E → ℝ} (p : IsPolytope P) : IsNilpotent (of P) := by
    obtain ⟨s, -, b⟩ := isPolytope_iff.1 p
    exact ⟨#s, by simpa [Chow.of_sub_unit p.toric] using Chow.prod_eq_zero (D := fun φ (G : Val E) => P G - G φ) fun G => (b G).imp fun _ h => ⟨h.1, by simp [h.2]⟩⟩
  by_cases a : IsToric D
  · obtain ⟨P, Q, p, q, rfl⟩ := a
    exact Chow.of_sub p.toric q.toric ▸ (Commute.all ..).isNilpotent_sub (key p) (key q)
  · simp [Chow.of_eq_zero_of_not_isToric a]

theorem exists_additive {M : Type*} [AddCommGroup M] (f : (Val E → ℝ) → M) (h : ∀ P Q, IsPolytope P → IsPolytope Q → f (P + Q) = f P + f Q) :
    ∃ g : (Val E → ℝ) → M, (∀ P Q, IsPolytope P → IsPolytope Q → g (P - Q) = f P - f Q) ∧ ∀ D D', IsToric D → IsToric D' → g (D + D') = g D + g D' := by
  choose! a b p q e using fun (D : Val E → ℝ) (h : IsToric D) => h
  have key P Q (u : IsPolytope P) (v : IsPolytope Q) : f (a (P - Q)) - f (b (P - Q)) = f P - f Q := by
    have t := u.toric.sub v.toric
    rw [sub_eq_sub_iff_add_eq_add, ← h _ _ (p _ t) v, ← h _ _ u (q _ t), sub_eq_sub_iff_add_eq_add.1 (e _ t)]
  refine ⟨fun D => f (a D) - f (b D), key, ?_⟩
  rintro _ _ ⟨P, Q, u, v, rfl⟩ ⟨P', Q', u', v', rfl⟩
  simp only [sub_add_sub_comm P, key _ _ u v, key _ _ u' v', key _ _ (u.add u') (v.add v'), h _ _ u u', h _ _ v v']; abel

theorem _root_.Grand.Chow.Obeys.of_two {f : (Val E → ℝ) → A} (add : ∀ D D', IsToric D → IsToric D' → f (D + D') = f D + f D')
    (unit : ∀ φ, f (lin φ) = 0) (two : ∀ D D', IsToric D → IsToric D' → D ⊓ D' = 0 → f D * f D' = 0) : Chow.Obeys f := by
  refine ⟨add _ _, unit, fun D a p h => ?_⟩
  have key (s) (n : s.Nonempty) : f (s.inf' n D) ∣ ∏ i ∈ s, f (D i) := by
    induction n using Finset.Nonempty.cons_induction with
    | singleton => simp
    | cons i s _ n ih =>
      have b := IsToric.finsetInf' n fun i _ => a i
      have m := (a i).inf b
      have u := add _ _ ((a i).sub m) m
      have v := add _ _ (b.sub m) m
      have w := two _ _ ((a i).sub m) (b.sub m) (by rw [← inf_sub, sub_self])
      rw [sub_add_cancel, ← sub_eq_iff_eq_add] at u v
      rw [← u, ← v] at w
      rw [inf'_cons n, prod_cons]
      exact dvd_trans ⟨f (D i) + f (s.inf' n D) - f (D i ⊓ s.inf' n D), by linear_combination w⟩ (mul_dvd_mul_left _ ih)
  have n : univ.Nonempty := (h 0).imp fun i _ => mem_univ i
  have e : univ.inf' n D = lin 0 := by
    rw [map_zero]; exact le_antisymm (fun G => let ⟨i, e⟩ := h G; (inf'_le D (mem_univ i) G).trans e.le) (le_inf' _ _ fun i _ => p i)
  exact zero_dvd_iff.1 (unit 0 ▸ e ▸ key _ n)

section

variable [Algebra ℚ A] {x y u : A}

theorem exists_exp_eq (h : IsNilpotent x) : ∃ y, exp x = 1 + x + x ^ 2 * y := by
  obtain ⟨n, h⟩ := h
  refine ⟨∑ i ∈ range n, ((i + 2).factorial : ℚ)⁻¹ • x ^ i, ?_⟩
  rw [exp_eq_sum (k := n + 2) (by simp [pow_add, h]), sum_range_succ', sum_range_succ', mul_sum]
  simp [← pow_add, add_comm 2]; ring

theorem exists_exp_sub (a : IsNilpotent x) (b : IsNilpotent y) : ∃ u, IsUnit u ∧ exp x - exp y = (x - y) * u := by
  have n := (Commute.all ..).isNilpotent_sub a b
  obtain ⟨z, e⟩ := exists_exp_eq n
  have := exp_add_of_commute (.all ..) n b
  rw [sub_add_cancel, e] at this
  exact ⟨_, ((Commute.all _ z).isNilpotent_mul_right n).isUnit_one_add.mul (isUnit_exp b), by linear_combination this⟩

theorem exists_log (nil : IsNilpotent (u - 1)) : ∃ x, IsNilpotent x ∧ exp x = u := by
  obtain ⟨n, h⟩ : ∃ n, (u - 1) ^ 2 ^ n = 0 := nil.imp fun n h => pow_eq_zero_of_le n.lt_two_pow_self.le h
  clear nil
  induction n generalizing u with
  | zero => exact ⟨0, by simp_all [sub_eq_zero]⟩
  | succ n ih =>
    have a : IsNilpotent (u - 1) := ⟨_, h⟩
    obtain ⟨z, e⟩ := exists_exp_eq a.neg
    obtain ⟨x, b, f⟩ := @ih (u * exp (-(u - 1))) (by
      rw [show u * exp (-(u - 1)) - 1 = (u - 1) ^ 2 * (u * z - 1) by rw [e]; ring, mul_pow, ← pow_mul, ← pow_succ', h, zero_mul])
    exact ⟨_, (Commute.all ..).isNilpotent_add b a, by rw [exp_add_of_commute (.all ..) b a, f, mul_assoc, exp_neg_mul_exp_self a, mul_one]⟩

end

variable (E) in
def polytopes : AddSubmonoid (Val E → ℝ) where
  carrier := {P | IsPolytope P}
  zero_mem' := IsPolytope.zero
  add_mem' := IsPolytope.add

structure IsValuation (v : (Val E → ℝ) → ℝ) : Prop where
  move {P : Val E → ℝ} (φ : E) : IsPolytope P → v (P + lin φ) = v P
  cut {Δ P Q : Val E → ℝ} : IsPolytope Δ → IsPolytope P → IsPolytope Q → v (Δ + P ⊔ Q + P ⊔ Q) + v (Δ + P + Q) = v (Δ + P ⊔ Q + P) + v (Δ + P ⊔ Q + Q)

variable {v : (Val E → ℝ) → ℝ}

theorem IsValuation.exists_ring (h : IsValuation v) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℝ A) (τ : (Val E → ℝ) → A) (ev : A →ₗ[ℝ] ℝ),
    (∀ P, IsPolytope P → ev (τ P) = v P) ∧ (∀ φ, τ (lin φ) = 1) ∧
      ∀ P Q, IsPolytope P → IsPolytope Q → τ (P + Q) = τ P * τ Q ∧ (τ (P ⊔ Q) - τ P) * (τ (P ⊔ Q) - τ Q) = 0 := by
  classical
  let R := AddMonoidAlgebra ℝ (polytopes E)
  obtain ⟨ev, e⟩ : ∃ ev : R →ₗ[ℝ] ℝ, ∀ P c, ev (.single P c) = c * v P :=
    ⟨(AddMonoidAlgebra.basis _ ℝ).constr ℝ fun P => v P, fun P c => by
      rw [show (.single P c : R) = c • AddMonoidAlgebra.basis _ ℝ P by simp, map_smul, Module.Basis.constr_basis, smul_eq_mul]⟩
  let I : Ideal R := ⟨⟨⟨{f | ∀ g, ev (g * f) = 0}, fun a b g => by simp [mul_add, a g, b g]⟩, by simp⟩, fun c f a g => by simpa [mul_assoc] using a (g * c)⟩
  have z (f : R) (a : ∀ P c, ev (.single P c * f) = 0) : Ideal.Quotient.mk I f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 fun g => by induction g using AddMonoidAlgebra.induction_linear <;> simp_all only [zero_mul, add_mul, map_zero, map_add, add_zero]
  let t (P) : R := if p : IsPolytope P then .single ⟨P, p⟩ 1 else 0
  have k {P} (p : IsPolytope P) : t P = .single ⟨P, p⟩ 1 := by simp [t, p]
  refine ⟨R ⧸ I, inferInstance, inferInstance, fun P => Ideal.Quotient.mk I (t P),
    (I.restrictScalars ℝ).liftQ ev (fun f a => by simpa using a 1), fun P p => (k p ▸ e _ 1 : ev (t P) = _).trans (one_mul _), fun φ => ?_, fun P Q p q => ⟨?_, ?_⟩⟩
  · refine sub_eq_zero.1 (z (t (lin φ) - 1) fun P c => ?_)
    simp [k, mul_sub, R, AddMonoidAlgebra.single_mul_single, e, h.move φ P.2]
  · simp [← map_mul, k p, k q, k (p.add q), R, AddMonoidAlgebra.single_mul_single]; rfl
  · refine z ((t (P ⊔ Q) - t P) * (t (P ⊔ Q) - t Q)) fun Δ c => ?_
    simp only [k p, k q, k (p.sup q), mul_sub, sub_mul, R, AddMonoidAlgebra.single_mul_single, map_sub, e, AddSubmonoid.coe_add, ← add_assoc,
      add_right_comm _ P (P ⊔ Q)]
    linear_combination c * h.cut Δ.2 p q

theorem IsValuation.exists_euler (h : IsValuation v) : ∃ χ : Chow E →ₗ[ℝ] ℝ, ∀ P, IsPolytope P → ∀ n, of P ^ n = 0 →
    v P = ∑ j ∈ range n, χ (of P ^ j) / j.factorial := by
  obtain ⟨A, _, _, τ, ev, e, unit, r⟩ := h.exists_ring
  let : Algebra ℚ A := .compHom A (algebraMap ℚ ℝ)
  have nil P (p : IsPolytope P) : IsNilpotent (τ P - 1) := p.induction (by simp [unit]) fun P φ p a => .of_pow (m := 2) <| by
    convert (Commute.all _ (τ (lin φ ⊔ P) - 1)).isNilpotent_mul_right a using 1
    have := (r _ _ (isPolytope_lin φ) p).2
    rw [unit] at this
    linear_combination this
  choose! f n l using fun P p => exists_log (nil P p)
  have inj {x y : A} (a : IsNilpotent x) (b : IsNilpotent y) (e : exp x = exp y) : x = y := by
    obtain ⟨u, i, h⟩ := exists_exp_sub a b
    rwa [e, sub_self, eq_comm, i.mul_left_eq_zero, sub_eq_zero] at h
  have z φ : f (lin φ) = 0 := inj (by simp [n]) .zero (by simp [l, unit])
  obtain ⟨g, sub, add⟩ := exists_additive f fun P Q p q => inj (n _ (p.add q)) ((Commute.all ..).isNilpotent_add (n _ p) (n _ q))
    (by rw [exp_add_of_commute (.all ..) (n _ p) (n _ q), l _ p, l _ q, l _ (p.add q), (r _ _ p q).1])
  have same {P} (p : IsPolytope P) : g P = f P := by simpa [show f 0 = 0 by simpa using z 0] using sub P 0 p .zero
  have o : Chow.Obeys g := .of_two add (by simp [same, z]) fun D D' a b c => by
    obtain ⟨H, k, d⟩ := exists_dominates (D := ![D, D']) (by simp [a, b])
    have p : IsPolytope (H - D) := (d 0).2
    have q : IsPolytope (H - D') := (d 1).2
    obtain ⟨u, i, x⟩ := exists_exp_sub (n _ k) (n _ p)
    obtain ⟨w, j, y⟩ := exists_exp_sub (n _ k) (n _ q)
    have := (r _ _ p q).2
    rw [← sub_inf, c, sub_zero, ← l _ k, ← l _ p, ← l _ q, x, y, mul_mul_mul_comm, (i.mul j).mul_left_eq_zero, ← sub _ _ k p, ← sub _ _ k q] at this
    simpa using this
  refine ⟨ev ∘ₗ o.lift.toLinearMap, fun P p m z => ?_⟩
  have c := (o.lift_of p.toric).trans (same p)
  rw [← e P p, ← l P p, exp_eq_sum (k := m) (by rw [← c, ← map_pow, z, map_zero]), map_sum]
  exact sum_congr rfl fun j _ => by simp [c, map_rat_smul, Rat.smul_def, div_eq_inv_mul]

end Grand.Toric
