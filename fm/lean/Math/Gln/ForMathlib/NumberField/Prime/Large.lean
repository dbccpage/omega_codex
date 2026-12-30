import Gln.ForMathlib.Field.Embedding
import Gln.ForMathlib.NumberField.Prime.PadicPoint
import Gln.ForMathlib.NumberField.Prime.Weight
import Gln.ForMathlib.Polynomial.Divisibility.Resultant
import Gln.ForMathlib.Valuation.Congruence

open NumberField Polynomial
open scoped Nat

theorem Polynomial.exists_prime_dvd_eval_and_not_dvd {f : ℤ[X]} (hf : f.natDegree ≠ 0) {c : ℤ}
    (hc : c ≠ 0) :
    ∃ (p : ℕ) (r : ℤ), p.Prime ∧ (p : ℤ) ∣ f.eval r ∧ ¬ (p : ℤ) ∣ c := by
  have finite (a : ℤ) : {r | (f ^ 2 - C a).IsRoot r}.Finite := finite_setOfPred_isRoot fun zero ↦ by
    simpa [-eq_intCast, hf] using congr(($zero).natDegree)
  obtain ⟨b, ne_zero⟩ : ∃ b, f.eval b ≠ 0 := by simpa using (finite 0).exists_notMem
  set a := f.eval b
  obtain ⟨m, ne⟩ : ∃ m, f.eval (b + a * c * m) ^ 2 ≠ a ^ 2 := by
    simpa [sub_eq_zero] using ((finite (a ^ 2)).preimage (f := (b + a * c * ·))
      fun _ _ _ _ ↦ by simp [ne_zero, hc]).exists_notMem
  obtain ⟨k, hk⟩ := sub_dvd_eval_sub (b + a * c * m) b f
  have factor : f.eval (b + a * c * m) = a * (1 + c * (m * k)) := by linear_combination hk
  have ne_one : (1 + c * (m * k)).natAbs ≠ 1 := fun one ↦ ne <| by
    rw [factor, mul_pow, Int.isUnit_sq (Int.isUnit_iff_natAbs_eq.2 one), mul_one]
  obtain ⟨p, prime, dvd⟩ := Nat.exists_prime_and_dvd ne_one
  rw [← Int.natCast_dvd] at dvd
  refine ⟨p, b + a * c * m, prime, by simp [factor, dvd.mul_left], fun dvd_c ↦ ?_⟩
  exact (Nat.prime_iff_prime_int.1 prime).not_dvd_one ((dvd_add_left (dvd_c.mul_right _)).1 dvd)

theorem Polynomial.exists_prime_gt_padicInt_root_of_separable {f : ℤ[X]} (hf : f.natDegree ≠ 0)
    (separable : (f.map (algebraMap ℤ ℚ)).Separable) (N : ℕ) :
    ∃ p > N, ∃ (_ : Fact p.Prime) (z : ℤ_[p]), aeval z f = 0 := by
  obtain ⟨δ, δ_ne, g, h, bezout⟩ :=
    exists_mul_add_mul_eq_C_of_isCoprime_map (P := f) (Q := f.derivative) (algebraMap ℤ ℚ)
      (by simpa using ne_zero_of_natDegree_gt hf.bot_lt) (by rwa [← derivative_map])
  obtain ⟨p, r, prime, dvd, not_dvd⟩ :=
    exists_prime_dvd_eval_and_not_dvd hf
      (mul_ne_zero δ_ne (Nat.cast_ne_zero.2 N.factorial_ne_zero))
  have large : N < p := not_le.1 fun le ↦
    not_dvd (Dvd.dvd.mul_left (mod_cast prime.dvd_factorial.2 le) _)
  have simple : ¬ (p : ℤ) ∣ f.derivative.eval r := fun dvd' ↦ not_dvd <| by
    rw [← eval_C (x := r) (a := δ), ← bezout, eval_add, eval_mul, eval_mul]
    exact ((dvd.mul_left _).add (dvd'.mul_left _)).mul_right _
  have := Fact.mk prime
  have lt_iff (g : ℤ[X]) : ‖aeval (r : ℤ_[p]) g‖ < 1 ↔ (p : ℤ) ∣ g.eval r := by
    rw [← PadicInt.norm_int_lt_one_iff_dvd, ← eval_map_algebraMap, eval_intCast_map, eq_intCast,
      Int.cast_id]
  obtain ⟨z, root, -⟩ := hensels_lemma (F := f) (a := (r : ℤ_[p])) <| by
    rwa [(PadicInt.norm_le_one _).eq_of_not_lt ((lt_iff _).not.2 simple), one_pow, lt_iff]
  exact ⟨p, large, this, z, root⟩

theorem PadicPoint.exists_lt_p (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    ∃ v : PadicPoint (𝓞 F), N < v.p := by
  obtain ⟨θ, generates⟩ := Field.exists_primitive_element ℚ F
  have algebraic : IsIntegral ℚ θ := .of_finite ℚ θ
  obtain ⟨f, b, -, b_ne, map_eq⟩ := exists_isPrimitive_map_eq_C_mul ℤ (minpoly.ne_zero algebraic)
  have degree_ne : f.natDegree ≠ 0 := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, map_eq,
      natDegree_C_mul b_ne]
    exact (minpoly.natDegree_pos algebraic).ne'
  obtain ⟨p, large, _, z, root⟩ := f.exists_prime_gt_padicInt_root_of_separable degree_ne
    (map_eq ▸ (minpoly.irreducible algebraic).separable.unit_mul (isUnit_C.2 b_ne.isUnit)) N
  replace root : aeval (algebraMap ℤ_[p] ℚ_[p] z) (C b * minpoly ℚ θ) = 0 := by
    rw [← map_eq, aeval_map_algebraMap, aeval_algebraMap_apply, root, map_zero]
  let e : F →ₐ[ℚ] ℚ_[p] := (PowerBasis.ofAdjoinEqTop algebraic
    (IntermediateField.adjoin_eq_top_iff.1 generates)).lift z (by simpa [b_ne] using root)
  have integral (y : 𝓞 F) : ‖e y‖ ≤ 1 :=
    NormedField.valuation.le_one_of_isIntegral (y.isIntegral_coe.map (e.restrictScalars ℤ))
  exact ⟨⟨p, (e.toRingHom.comp (algebraMap _ F)).codRestrict (PadicInt.subring p) integral⟩, large⟩

namespace PadicPoint

open Filter

def largePrimes (R : Type*) [CommRing R] : Filter (PadicPoint R) := comap p atTop

instance {F : Type} [Field F] [NumberField F] : (largePrimes (𝓞 F)).NeBot :=
  comap_neBot fun _ mem =>
    (mem_atTop_sets.1 mem).elim fun n le => (exists_lt_p F n).imp fun _ lt => le _ lt.le

variable {R : Type} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R]

theorem eventually_isUnit {a : R} (ha : a ≠ 0) :
    ∀ᶠ v in largePrimes R, IsUnit (v.toPadicInt a) := by
  filter_upwards [(eventually_map_ne_zero ha).comap p] with v ne
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
  exact ne _ (PadicInt.toZMod.comp v.toPadicInt)

end PadicPoint

open IsDedekindDomain

noncomputable section

variable {F : Type} [Field F] [NumberField F]

structure ResiduePoint (A : Type*) [CommRing A] where
  p : ℕ
  [prime : Fact p.Prime]
  toResidue : A →+* AlgebraicClosure (ZMod p)

attribute [instance] ResiduePoint.prime

namespace ResiduePoint

def ideal (v : ResiduePoint (𝓞 F)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := RingHom.ker v.toResidue
  isPrime := RingHom.ker_isPrime _
  ne_bot := (Submodule.ne_bot_iff _).mpr ⟨v.p, by simp, mod_cast v.prime.out.ne_zero⟩

variable (F) in
theorem exists_p_eq {p : ℕ} (hp : p.Prime) : ∃ v : ResiduePoint (𝓞 F), v.p = p := by
  have := Fact.mk hp
  obtain ⟨v, rfl⟩ := exists_residueChar_eq F p
  exact ⟨⟨_, v.exists_ringHom_ker_eq.choose⟩, rfl⟩

theorem eventually_injOn_toResidue {S : Set (𝓞 F)} (finite : S.Finite) :
    ∀ᶠ p in Filter.atTop, ∀ P : ResiduePoint (𝓞 F), P.p = p → S.InjOn P.toResidue := by
  have apart (x y : 𝓞 F) : ∀ᶠ p in Filter.atTop, ∀ P : ResiduePoint (𝓞 F), P.p = p →
      P.toResidue x = P.toResidue y → x = y := by
    obtain rfl | ne := eq_or_ne x y
    · simp
    filter_upwards [eventually_map_ne_zero (sub_ne_zero.2 ne)] with _ survives P rfl eq
    exact absurd (by simp [eq]) (survives _ P.toResidue)
  filter_upwards [finite.eventually_all.2 fun x _ => finite.eventually_all.2 fun y _ => apart x y]
    with p apart P eq x hx y hy using apart x hx y hy P eq

end ResiduePoint

namespace PadicPoint

def toResidue {A : Type*} [CommRing A] (v : PadicPoint A) : A →+* AlgebraicClosure (ZMod v.p) :=
  ((algebraMap _ _).comp PadicInt.toZMod).comp v.toPadicInt

@[coe] abbrev toResiduePoint {A : Type*} [CommRing A] (v : PadicPoint A) : ResiduePoint A :=
  ⟨v.p, v.toResidue⟩

instance {A : Type*} [CommRing A] : Coe (PadicPoint A) (ResiduePoint A) := ⟨toResiduePoint⟩

abbrev ideal (v : PadicPoint (𝓞 F)) : HeightOneSpectrum (𝓞 F) := v.toResiduePoint.ideal

theorem logNorm_ideal (v : PadicPoint (𝓞 F)) : v.ideal.logNorm = Real.log v.p := by
  let f : 𝓞 F →+* ZMod v.p := PadicInt.toZMod.comp v.toPadicInt
  have ker_eq : v.ideal.asIdeal = RingHom.ker f :=
    RingHom.ker_comp_of_injective f (algebraMap (ZMod v.p) (AlgebraicClosure _)).injective
  rw [HeightOneSpectrum.logNorm, ker_eq, absNorm_ker]

end PadicPoint
