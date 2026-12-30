import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement

set_option linter.unusedSimpArgs false
namespace GeneralLinearForms.Proofs₂.SpinorCoroots
section pure
variable {R M : Type} [CommRing R] [Ring M] [Algebra R M]

theorem asc {a b r : M} (h : a * b = r) (z : M) : a * (b * z) = r * z := by rw [← mul_assoc, h]

theorem one_add_smul_mul_one_add_neg_smul (X : M) (y : R) (h : X * X = 0) : (1 + y • X) * (1 + (-y) • X) = 1 := by
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h, smul_zero]
  module

theorem sqL (g c : M) (hg : g * g = 0) (hgc : g * c + c * g = 0) : (g * c) * (g * c) = 0 := by
  have e3 : c * g = -(g * c) := eq_neg_of_add_eq_zero_right hgc
  simp only [mul_assoc, asc e3, asc hg, neg_mul, mul_neg, zero_mul, neg_zero]

theorem cjL (v g c : M) (s s' y : R) (h1 : v * g + g * v = s • 1) (h2 : v * c + c * v = s' • 1)
    (hg : g * g = 0) (hc : c * c = 0) (hgc : g * c + c * g = 0) :
    (1 + (-y) • (g * c)) * v * (1 + y • (g * c)) = v + (y * s) • c - (y * s') • g := by
  have e1 : v * g = s • 1 - g * v := eq_sub_of_add_eq h1
  have e2 : v * c = s' • 1 - c * v := eq_sub_of_add_eq h2
  have e3 : c * g = -(g * c) := eq_neg_of_add_eq_zero_right hgc
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
    e1, e2, e3, hg, hc, asc e1, asc e2, asc e3, asc hg, asc hc, neg_mul, mul_neg, zero_mul, mul_zero, smul_zero, neg_zero]
  module

theorem cjS (v g p : M) (s s' y : R) (h1 : v * g + g * v = s • 1) (h2 : v * p + p * v = s' • 1)
    (hg : g * g = 0) (hp : p * p = 1) (hgp : g * p + p * g = 0) :
    (1 + (-y) • (g * p)) * v * (1 + y • (g * p)) = v + (y * s) • p - (y * s' + y * y * s) • g := by
  have e1 : v * g = s • 1 - g * v := eq_sub_of_add_eq h1
  have e2 : v * p = s' • 1 - p * v := eq_sub_of_add_eq h2
  have e3 : p * g = -(g * p) := eq_neg_of_add_eq_zero_right hgp
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
    e1, e2, e3, hg, hp, asc e1, asc e2, asc e3, asc hg, asc hp, neg_mul, mul_neg, zero_mul, mul_zero, smul_zero, neg_zero]
  module

theorem mmF (A B : M) (y u : R) (hu : u * y = 1) (hA : A * A = 0) (hB : B * B = 0) (h1 : A * (B * A) = A)
    (h2 : B * (A * B) = B) :
    (1 + (-u) • B) * (1 + y • A) * (1 + (-u) • B) = y • A - u • B + 1 - A * B - B * A := by
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, hB, h2, smul_zero]
  linear_combination (norm := module) hu • (u • B - B * A - A * B)

theorem torus_mul_weyl_element_identity (A B : M) (c c' y u : R) (hA : A * A = 0) (hB : B * B = 0) (h1 : A * (B * A) = A)
    (h2 : B * (A * B) = B) :
    (c • (A * B) + c' • (B * A) + 1 - A * B - B * A) * (y • A - u • B + 1 - A * B - B * A) =
      (c * y) • A - (c' * u) • B + 1 - A * B - B * A := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
    hA, hB, h1, h2, asc hA, asc hB, asc h1, asc h2, zero_mul, mul_zero, smul_zero]
  module

theorem longRoot_relations (fi fj ei ej : M) (a1 : fi * fi = 0) (a2 : fj * fj = 0) (a3 : ei * ei = 0) (a4 : ej * ej = 0)
    (b1 : fi * fj + fj * fi = 0) (b2 : ei * ej + ej * ei = 0) (c1 : ei * fi + fi * ei = 1) (c2 : ej * fj + fj * ej = 1)
    (c3 : ei * fj + fj * ei = 0) (c4 : ej * fi + fi * ej = 0) :
    (fi * fj) * (fi * fj) = 0 ∧ (ej * ei) * (ej * ei) = 0 ∧ (fi * fj) * ((ej * ei) * (fi * fj)) = fi * fj ∧
    (ej * ei) * ((fi * fj) * (ej * ei)) = ej * ei ∧ (fi * fj) * (ej * ei) = (fi * ei) * (fj * ej) ∧
    (ej * ei) * (fi * fj) = (1 - fi * ei) * (1 - fj * ej) := by
  have e1 : fj * fi = -(fi * fj) := eq_neg_of_add_eq_zero_right b1
  have e2 : ej * ei = -(ei * ej) := eq_neg_of_add_eq_zero_right b2
  have e3 : ei * fi = 1 - fi * ei := eq_sub_of_add_eq c1
  have e4 : ej * fj = 1 - fj * ej := eq_sub_of_add_eq c2
  have e5 : ei * fj = -(fj * ei) := eq_neg_of_add_eq_zero_left c3
  have e6 : ej * fi = -(fi * ej) := eq_neg_of_add_eq_zero_left c4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, a1, a2, a3, a4, e1, e2, e3, e4, e5, e6,
      asc a1, asc a2, asc a3, asc a4, asc e1, asc e2, asc e3, asc e4, asc e5, asc e6, neg_mul, mul_neg, zero_mul, mul_zero,
      neg_zero, neg_neg, sub_zero, zero_sub, add_zero, zero_add]
    try abel

theorem shortRoot_relations (f e p : M) (a1 : f * f = 0) (a3 : e * e = 0) (hp : p * p = 1) (c1 : e * f + f * e = 1)
    (d1 : p * e = -(e * p)) (d2 : p * f = -(f * p)) :
    (-(f * p)) * (-(f * p)) = 0 ∧ (e * p) * (e * p) = 0 ∧ (-(f * p)) * ((e * p) * (-(f * p))) = -(f * p) ∧
    (e * p) * ((-(f * p)) * (e * p)) = e * p ∧ (-(f * p)) * (e * p) = f * e ∧ (e * p) * (-(f * p)) = 1 - f * e := by
  have e3 : e * f = 1 - f * e := eq_sub_of_add_eq c1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, a1, a3, hp, e3, d1, d2,
      asc a1, asc a3, asc hp, asc e3, asc d1, asc d2, neg_mul, mul_neg, zero_mul, mul_zero,
      neg_zero, neg_neg, sub_zero, zero_sub, add_zero, zero_add]
    try abel

theorem list_prod_map_eq_ite_of_nodup {ι : Type} [DecidableEq ι] (f : ι → M) (α : ι) : ∀ l : List ι, l.Nodup → (∀ β ∈ l, β ≠ α → f β = 1) →
    (l.map f).prod = if α ∈ l then f α else 1
  | [], _, _ => by simp
  | b :: l, hn, h => by
    have ih := list_prod_map_eq_ite_of_nodup f α l (List.nodup_cons.1 hn).2 fun β hβ => h β (List.mem_cons_of_mem _ hβ)
    rw [List.map_cons, List.prod_cons, ih]
    by_cases hb : b = α
    · subst hb
      simp [(List.nodup_cons.1 hn).1]
    · rw [h b List.mem_cons_self hb, one_mul]
      simp [Ne.symm hb]

end pure
end GeneralLinearForms.Proofs₂.SpinorCoroots
