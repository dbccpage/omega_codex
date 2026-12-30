import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Residue
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Characters

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Classes

open Polynomial

variable {p k n : ℕ} [hp : Fact p.Prime]

theorem pow_sub_one_eq {R : Type} [CommRing R] [IsDomain R] [WfDvdMonoid R] (r : R →+* ZMod p) {π : R}
    (hπ : ∀ x, r x = 0 ↔ π ∣ x) (hn : ¬p ∣ n) {x y : R} (h : x ^ n = y ^ n) :
    x ^ (p - 1) = y ^ (p - 1) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  induction x using (wellFounded_dvdNotUnit (α := R)).induction generalizing y with | _ x ih
  obtain rfl | hx0 := eq_or_ne x 0
  · rw [(pow_eq_zero_iff hn0).1 (h.symm.trans (zero_pow hn0))]
  have hxy : r x = 0 ↔ r y = 0 := by
    rw [← pow_eq_zero_iff hn0, ← map_pow, h, map_pow, pow_eq_zero_iff hn0]
  by_cases hx : r x = 0
  · obtain ⟨y, rfl⟩ := (hπ y).1 (hxy.1 hx)
    obtain ⟨x, rfl⟩ := (hπ x).1 hx
    rw [mul_pow, mul_pow] at h ⊢
    rw [ih x ⟨right_ne_zero_of_mul hx0, π, fun hu => (hu.map r).ne_zero ((hπ π).2 dvd_rfl), mul_comm ..⟩
      (mul_left_cancel₀ (pow_ne_zero _ (left_ne_zero_of_mul hx0)) h)]
  · have := geom_sum₂_mul (x ^ (p - 1)) (y ^ (p - 1)) n
    rw [pow_right_comm x _ n, h, pow_right_comm y n, sub_self, mul_eq_zero, sub_eq_zero] at this
    refine this.resolve_left fun h0 => hn ((ZMod.natCast_eq_zero_iff n p).1 ?_)
    simpa [ZMod.pow_card_sub_one_eq_one hx, ZMod.pow_card_sub_one_eq_one (mt hxy.2 hx)] using congr(r $h0)

variable (p k) in
theorem irreducible_cyclotomic : Irreducible (cyclotomic (p ^ (k + 1)) ℤ_[p]) := by
  have hm : ((cyclotomic (p ^ (k + 1)) ℤ_[p]).comp (X + C 1)).Monic := (cyclotomic.monic _ _).comp_X_add_C 1
  have hP := (Ideal.span_singleton_prime (PadicInt.prime_p (p := p)).ne_zero).2 PadicInt.prime_p
  have hw : ((cyclotomic (p ^ (k + 1)) ℤ_[p]).comp (X + C 1)).IsWeaklyEisensteinAt (.span {(p : ℤ_[p])}) := by
    simpa [map_comp, Ideal.map_span] using
      (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p k).isWeaklyEisensteinAt.map (Int.castRingHom ℤ_[p])
  refine (MulEquiv.irreducible_iff (algEquivAevalXAddC (1 : ℤ_[p]))).1 ?_
  refine (hm.isEisensteinAt_of_mem_of_notMem hP.ne_top hw.mem ?_).irreducible hP hm.isPrimitive ?_
  · have := pow_dvd_pow_iff (n := 2) (m := 1) (PadicInt.prime_p (p := p)).ne_zero PadicInt.irreducible_p.1
    simpa [coeff_zero_eq_eval_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using this
  · rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_cyclotomic]
    exact Nat.totient_pos.2 (NeZero.pos _)

variable {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) {P Q : ℤ_[p][X]}
include hζ

theorem aeval_eq_iff : aeval ζ P = aeval ζ Q ↔
    AdjoinRoot.mk (cyclotomic (p ^ (k + 1)) ℤ_[p]) P = AdjoinRoot.mk _ Q := by
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 (Iwasawa.algebraMap_padicAlgCl_injective (p := p))
  have h0 : aeval ζ (cyclotomic (p ^ (k + 1)) ℤ_[p]) = 0 := by
    rw [← eval_map_algebraMap, map_cyclotomic]
    exact hζ.isRoot_cyclotomic (NeZero.pos _)
  have hi : IsIntegral ℤ_[p] ζ := ⟨_, cyclotomic.monic _ _, h0⟩
  rw [AdjoinRoot.mk_eq_mk, ← sub_eq_zero, ← map_sub, minpoly.isIntegrallyClosed_dvd_iff hi]
  exact ((minpoly.irreducible hi).associated_of_dvd (irreducible_cyclotomic p k)
    (minpoly.isIntegrallyClosed_dvd hi h0)).dvd_iff_dvd_left

theorem aeval_pow_sub_one_eq (hn : ¬p ∣ n) (h : aeval ζ P ^ n = aeval ζ Q ^ n) :
    aeval ζ P ^ (p - 1) = aeval ζ Q ^ (p - 1) := by
  rw [← map_pow, ← map_pow, aeval_eq_iff hζ, map_pow, map_pow] at h ⊢
  have hf := eval_one_cyclotomic_prime_pow (R := ℤ_[p]) (p := p) k
  have hirr := irreducible_cyclotomic p k
  generalize cyclotomic (p ^ (k + 1)) ℤ_[p] = f at h hf hirr
  have := AdjoinRoot.isDomain_of_prime hirr.prime
  have key (P : ℤ_[p][X]) : AdjoinRoot.root f - 1 ∣ AdjoinRoot.mk f P - AdjoinRoot.of f (P.eval 1) := by
    simpa using _root_.map_dvd (AdjoinRoot.mk f) (X_sub_C_dvd_sub_C_eval (p := P) (a := 1))
  refine pow_sub_one_eq (AdjoinRoot.lift PadicInt.toZMod 1 (by simp [hf])) (π := AdjoinRoot.root f - 1)
    (fun x => ⟨fun hx => ?_, by rintro ⟨y, rfl⟩; simp⟩) hn h
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.lift_mk, eval₂_at_one, toZMod_eq_zero_iff, ← hf] at hx
  exact (dvd_iff_dvd_of_dvd_sub (key P)).2 (.trans (by simpa using key f) (_root_.map_dvd (AdjoinRoot.of f) hx))

theorem mul_aeval_inv_pow_eq {ω : PadicAlgCl p} (hn : ¬p ∣ n) (hω : (ω ^ n) ^ p ^ (k + 1) = 1)
    (h : aeval ζ P = ω * aeval ζ Q) :
    (aeval ζ P * aeval ζ⁻¹ P) ^ (p - 1) = (aeval ζ Q * aeval ζ⁻¹ Q) ^ (p - 1) := by
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hω
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hζ.inv.pow_eq_one
  have h₁ : aeval ζ (P ^ n) = aeval ζ (X ^ j * Q ^ n) := by simp [h, hj, mul_pow]
  have h₂ := (aeval_eq_iff hζ.inv).2 ((aeval_eq_iff hζ).1 h₁)
  have key (P : ℤ_[p][X]) : aeval ζ P * aeval ζ⁻¹ P = aeval ζ (P * P.comp (X ^ i)) := by
    simp [aeval_comp, hi]
  rw [key, key]
  refine aeval_pow_sub_one_eq hζ hn ?_
  simp only [map_pow, map_mul, aeval_X] at h₁ h₂
  rw [← key, ← key, mul_pow, mul_pow, h₁, h₂, mul_mul_mul_comm, ← mul_pow ζ,
    mul_inv_cancel₀ (hζ.ne_zero (NeZero.ne _)), one_pow, one_mul]

end MainClauses.AnabelianReciprocity.Tower.Exact.Classes
