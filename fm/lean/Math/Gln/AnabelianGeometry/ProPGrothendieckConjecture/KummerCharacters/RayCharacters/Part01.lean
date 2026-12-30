import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Module
open scoped Pointwise commutatorElement
section
variable {p : ℕ} [Fact p.Prime] {K A : Type} [Field K] [NumberField K] [CommGroup A] {d : Ideal (𝓞 K) → A}
theorem ne_zero_of_prime_dvd_sub_one {x : 𝓞 K} (h : (p : 𝓞 K) ∣ x - 1) : x ≠ 0 := by
  rintro rfl
  have := (isUnit_of_dvd_one (by simpa using h : (p : 𝓞 K) ∣ 1)).map (Algebra.norm ℤ)
  rw [Algebra.norm_natCast, isUnit_pow_iff finrank_pos.ne'] at this
  exact (Nat.prime_iff_prime_int.1 Fact.out).not_unit this
theorem om_span_singleton_mul {x y : 𝓞 K} (a : x ≠ 0) (b : y ≠ 0) : om d (Ideal.span {x * y}) = om d (Ideal.span {x}) * om d (Ideal.span {y}) := by
  rw [← Ideal.span_singleton_mul_span_singleton, idealExtension_mul₂ d (by simpa using a) (by simpa using b)]
theorem Ry_cube_of_exponent_prime (e : ∀ a : A, a ^ p = 1) (M : ℕ) (h : IsTrivialOnRay (p ^ (M + 3)) d) : IsTrivialOnRay (p ^ 3) d := by
  induction M with
  | zero => exact h
  | succ M i =>
    refine i fun ν n ⟨a, ha⟩ => ?_
    have q : ∀ (t : 𝓞 K) (n : ℕ), ∃ c, (1 + t) ^ n = 1 + n * t + t ^ 2 * c := fun t n => by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n i => obtain ⟨c, i⟩ := i; exact ⟨n + c + t * c, by rw [pow_succ, i]; push_cast; ring⟩
    obtain ⟨c, hc⟩ := q (-(p ^ (M + 2) * a)) p
    have m : (1 + -((p : 𝓞 K) ^ (M + 2) * a)) ≠ 0 := ne_zero_of_prime_dvd_sub_one (p := p) ⟨-(p ^ (M + 1) * a), by ring⟩
    have := h _ (mul_ne_zero n (pow_ne_zero p m)) ⟨p ^ M * a ^ 2 * (ν * c - p ^ 2), by rw [hc, eq_add_of_sub_eq ha]; push_cast; ring⟩
    rwa [om_span_singleton_mul n (pow_ne_zero p m), ← Ideal.span_singleton_pow, idealExtension_pow, e, mul_one] at this
end
open scoped nonZeroDivisors in
theorem HR_holds : FiniteIdealsTestRayCharacters := by
  classical
  intro p _ K _ _
  have p0 : (p : 𝓞 K) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := Ring.HasFiniteQuotients.finiteQuotient (I := Ideal.span {(p : 𝓞 K) ^ 3}) (by simpa using p0)
  let cl : {I : Ideal (𝓞 K) // IsNonzeroCoprimeIdeal p I} → ClassGroup (𝓞 K) := fun I => ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero I.2.1⟩
  let rs : {x : 𝓞 K // IsNonzeroCoprimeIdeal p (Ideal.span {x})} → _ := fun x => Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K) ^ 3}) x
  have : Nonempty {I : Ideal (𝓞 K) // IsNonzeroCoprimeIdeal p I} := ⟨⟨_, idealCoprime_top p⟩⟩
  have : Nonempty {x : 𝓞 K // IsNonzeroCoprimeIdeal p (Ideal.span {x})} := ⟨⟨1, by simpa using idealCoprime_top p⟩⟩
  have f := (Set.finite_range fun c => (Function.invFun cl c).1).union (Set.finite_range fun r => Ideal.span {(Function.invFun rs r).1})
  refine ⟨f.toFinset, fun I h => ?_, fun A _ d e ⟨M, hM⟩ h I c => ?_⟩
  · obtain ⟨c, rfl⟩ | ⟨r, rfl⟩ := f.mem_toFinset.1 h
    exacts [(Function.invFun cl c).2, (Function.invFun rs r).2]
  have ry := Ry_cube_of_exponent_prime e M fun ν n k => hM ν n ((Nat.cast_dvd_cast (pow_dvd_pow p (M.le_add_right 3))).trans k)
  have pr : ∀ x, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → om d (Ideal.span {x}) = 1 := fun x c => by
    have k := h _ (f.mem_toFinset.2 (.inr ⟨rs ⟨x, c⟩, rfl⟩))
    beta_reduce at k
    have q := Function.invFun_eq (f := rs) ⟨⟨x, c⟩, rfl⟩
    generalize Function.invFun rs (rs ⟨x, c⟩) = y at k q
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 q)
    obtain ⟨u, v, huv⟩ := ((Ideal.isCoprime_span_singleton_iff _ _).1 (Ideal.isCoprime_iff_sup_eq.2 c.2)).pow_right (n := 3)
    have a : ((p ^ 3 : ℕ) : 𝓞 K) ∣ u * x - 1 := ⟨-v, by push_cast; linear_combination huv⟩
    have b : ((p ^ 3 : ℕ) : 𝓞 K) ∣ u * y - 1 := ⟨u * w - v, by push_cast; linear_combination huv + u * hw⟩
    have n := ne_zero_of_prime_dvd_sub_one ((Nat.cast_dvd_cast (dvd_pow_self p three_ne_zero)).trans a)
    have n' := ne_zero_of_prime_dvd_sub_one ((Nat.cast_dvd_cast (dvd_pow_self p three_ne_zero)).trans b)
    have a' := ry _ n a
    have b' := ry _ n' b
    rw [om_span_singleton_mul (left_ne_zero_of_mul n') (right_ne_zero_of_mul n'), k, mul_one] at b'
    rwa [om_span_singleton_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n), b', one_mul] at a'
  have k := h _ (f.mem_toFinset.2 (.inl ⟨(cl ⟨I, c⟩)⁻¹, rfl⟩))
  beta_reduce at k
  have pw : ∀ n, cl ⟨_, idealCoprime_pow c n⟩ = cl ⟨I, c⟩ ^ n := fun n => by simp only [cl, ← map_pow]; congr 1
  have q := Function.invFun_eq (f := cl) (b := (cl ⟨I, c⟩)⁻¹) ⟨_, (pw (orderOf (cl ⟨I, c⟩) - 1)).trans (eq_inv_of_mul_eq_one_left (by
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]))⟩
  generalize Function.invFun cl (cl ⟨I, c⟩)⁻¹ = J at k q
  simp only [cl] at q
  obtain ⟨x, -, hx⟩ := ClassGroup.mk0_eq_mk0_inv_iff.1 q
  replace hx : J.1 * I = Ideal.span {x} := hx
  have := pr x (hx ▸ idealCoprime_mul_iff.2 ⟨J.2, c⟩)
  rwa [← hx, idealExtension_mul₂ d J.2.1 c.1, k, one_mul] at this
end ProPGrothendieck.KummerCharacters₂.E
