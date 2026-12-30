import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements

open Filter Complex Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground Maass.Further.Relation
variable {p ℓ : ℕ} {f g : ℂ → ℂ} {s : ℂ} {m n : ℤ}

theorem ord_uniq (h : HasOrder f s m) (h' : HasOrder f s n) : m = n := by
  exact_mod_cast h.eq.symm.trans h'.eq

theorem ord_congr (h : HasOrder f s n) (e : f =ᶠ[𝓝[≠] s] g) : HasOrder g s n :=
  ⟨h.meromorphic.congr e, meromorphicOrderAt_congr e ▸ h.eq⟩

theorem ord_const {c : ℂ} (hc : c ≠ 0) : HasOrder (fun _ => c) s 0 := .zero analyticAt_const hc

theorem ord_pow (h : HasOrder f s n) (k : ℕ) : HasOrder (fun z => f z ^ k) s (k * n) := by
  simpa using HasOrder.prod (T := Finset.range k) fun _ _ => h

theorem refl_point (s : ℂ) (m : ℤ) : 1 - conj (point p s m) = point p (1 - conj s) m := by
  simp only [point, map_add, map_mul, conj_ofReal, conj_I]; ring

theorem cpow_ne (hp : p.Prime) (s : ℂ) : (p : ℂ) ^ s ≠ 0 := by
  rw [cpow_eq_exp hp]; exact exp_ne_zero _

theorem cpow_point' (hp : p.Prime) (m : ℤ) : (p : ℂ) ^ point p s m = p ^ s := by
  simpa [cpow_neg] using cpow_point (s := s) hp m

theorem ord_eul (hp : p.Prime) (A : Multiset ℂ) (s : ℂ) : HasOrder (fun z => eulerFactorPolynomial A ((p : ℂ) ^ (-z))) s (A.count ((p : ℂ) ^ s)) := by
  induction A using Multiset.induction_on with
  | empty => simpa [eulerFactorPolynomial] using ord_const one_ne_zero
  | cons a A ih =>
    have e : a * (p : ℂ) ^ (-s) = 1 ↔ (p : ℂ) ^ s = a := by rw [cpow_neg, mul_inv_eq_one₀ (cpow_ne hp s), eq_comm]
    convert (hasOrder_linear hp a s).mul ih using 1
    · simp [eulerFactorPolynomial]
    · simp [Multiset.count_cons, e, add_comm]

theorem ord_poly (hp : p.Prime) {P : ℂ[X]} (hP : P ≠ 0) (s : ℂ) : HasOrder (fun z => P.eval ((p : ℂ) ^ (-z))) s (P.rootMultiplicity ((p : ℂ) ^ (-s))) := by
  obtain ⟨Q, e, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP ((p : ℂ) ^ (-s))
  have h : (p : ℂ) ^ s * p ^ (-s) = 1 := by rw [cpow_neg, mul_inv_cancel₀ (cpow_ne hp s)]
  convert (ord_pow ((ord_const (neg_ne_zero.2 (cpow_ne hp (-s)))).mul (hasOrder_linear hp (p ^ s) s)) (P.rootMultiplicity ((p : ℂ) ^ (-s)))).mul
    (HasOrder.zero (analyticAt_eval hp Q s) (mt dvd_iff_isRoot.2 hQ)) using 1
  · funext z
    conv_lhs => rw [e]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    congr 2
    linear_combination (-(p : ℂ) ^ (-z)) * h
  · simp [h]

theorem ord_poly_point (hp : p.Prime) (hl : ℓ.Prime) {P : ℂ[X]} (hP : P ≠ 0) (s : ℂ) : ∀ᶠ m : ℤ in cofinite,
    HasOrder (fun z => P.eval ((ℓ : ℂ) ^ (-z))) (point p s m) (if ℓ = p then P.rootMultiplicity ((p : ℂ) ^ (-s)) else 0) := by
  split_ifs with h
  · exact .of_forall fun m => h ▸ cpow_point hl m ▸ ord_poly hl hP _
  · exact hasOrder_other hp hl h hP s

theorem ord_eul_point (hp : p.Prime) (hl : ℓ.Prime) (A : Multiset ℂ) (s : ℂ) : ∀ᶠ m : ℤ in cofinite,
    HasOrder (fun z => eulerFactorPolynomial A ((ℓ : ℂ) ^ (-z))) (point p s m) (if ℓ = p then A.count ((p : ℂ) ^ s) else 0) := by
  split_ifs with h
  · exact .of_forall fun m => h ▸ cpow_point' hl m ▸ ord_eul hl A _
  · have e : ∀ x, (A.map fun a => 1 - C a * X).prod.eval x = eulerFactorPolynomial A x := fun x => by simp [eulerFactorPolynomial, eval_multiset_prod]
    simp only [← e]
    exact hasOrder_other hp hl h (fun z => by simpa [z, eulerFactorPolynomial] using e 0) s

end GeneralLinearForms.Local
