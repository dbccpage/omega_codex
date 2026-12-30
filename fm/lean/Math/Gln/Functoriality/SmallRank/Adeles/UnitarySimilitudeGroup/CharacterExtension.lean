import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.SimilitudeFactor
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Topology
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.MassTransportAdjoint
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.HermitianIdeles
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex

theorem complex_units_exists_pow_eq (n : ℕ) (hn : n ≠ 0) (x : ℂˣ) : ∃ y : ℂˣ, y ^ n = x := by
  refine ⟨Units.mk0 (Complex.exp (Complex.log x / n)) (Complex.exp_ne_zero _), Units.ext ?_⟩
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, ← Complex.exp_nat_mul]
  rw [mul_div_cancel₀ _ hn', Complex.exp_log x.ne_zero]

theorem ext_char {G : Type} [CommGroup G] (H : Subgroup G) (f : H →* ℂˣ) :
    ∃ g : G →* ℂˣ, ∀ h : H, g h = f h := by
  let _ : DivisibleBy (Additive ℂˣ) ℤ := divisibleByOfSMulRightSurj _ _ @fun z hz x => by
    obtain ⟨y, hy⟩ := complex_units_exists_pow_eq z.natAbs (Int.natAbs_ne_zero.2 hz) x.toMul
    rcases Int.natAbs_eq z with e | e
    · refine ⟨Additive.ofMul y, ?_⟩
      change Additive.ofMul (y ^ z) = x
      rw [e, zpow_natCast, hy]; rfl
    · refine ⟨Additive.ofMul y⁻¹, ?_⟩
      change Additive.ofMul (y⁻¹ ^ z) = x
      rw [e, zpow_neg, zpow_natCast, inv_pow, inv_inv, hy]; rfl
  let i : Additive H →+ Additive G :=
    { toFun := fun h => Additive.ofMul (h.toMul : G), map_zero' := rfl, map_add' := fun _ _ => rfl }
  let f' : Additive H →+ Additive ℂˣ :=
    { toFun := fun h => Additive.ofMul (f h.toMul), map_zero' := by simp, map_add' := fun a b => by simp }
  have hi : Function.Injective i := fun a b h => by
    have : (a.toMul : G) = b.toMul := h
    exact Additive.toMul.injective (Subtype.ext this)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (A := Additive ℂˣ)).extension_property_addMonoidHom i hi f'
  refine ⟨{ toFun := fun g => (h (Additive.ofMul g)).toMul, map_one' := by simp, map_mul' := fun a b => by simp }, fun x => ?_⟩
  have := DFunLike.congr_fun hh (Additive.ofMul x)
  exact congrArg Additive.toMul this

theorem ext_fac {A G : Type} [CommGroup A] [CommGroup G] (f : A →* G) (l : A →* ℂˣ) (h : f.ker ≤ l.ker) :
    ∃ χ : G →* ℂˣ, ∀ a, χ (f a) = l a := by
  let L : A ⧸ f.ker →* ℂˣ := QuotientGroup.lift f.ker l h
  let g₀ : f.range →* ℂˣ := L.comp (QuotientGroup.quotientKerEquivRange f).symm.toMonoidHom
  obtain ⟨χ, hχ⟩ := ext_char f.range g₀
  refine ⟨χ, fun a => ?_⟩
  have e : (QuotientGroup.quotientKerEquivRange f).symm ⟨f a, a, rfl⟩ = (a : A ⧸ f.ker) :=
    (MulEquiv.symm_apply_eq _).2 rfl
  have := hχ ⟨f a, a, rfl⟩
  rw [show g₀ ⟨f a, a, rfl⟩ = L (a : A ⧸ f.ker) from congrArg L e] at this
  exact this

theorem ext_gen {Z U : Type} [CommGroup Z] [CommGroup U] (inc : U →* Z) (L : Subgroup Z) (lam : U →* ℂˣ)
    (hL : ∀ u, inc u ∈ L → lam u = 1) {m : ℕ} (hm : 0 < m) (hlm : ∀ z, lam z ^ m = 1) (R : Finset Z)
    (hcov : ∀ z, ∃ r ∈ R, ∃ t : U, r⁻¹ * z * (inc t)⁻¹ ∈ L) :
    ∃ χ : Z →* ℂˣ, (∀ u, χ (inc u) = (lam u)⁻¹) ∧ (∀ z ∈ L, χ z = 1) ∧ ∃ m', 0 < m' ∧ ∀ z, χ z ^ m' = 1 := by
  let f₀ : U →* Z ⧸ L := (QuotientGroup.mk' L).comp inc
  have hker : f₀.ker ≤ (lam⁻¹).ker := fun u hu => by
    have h1 : inc u ∈ L := (QuotientGroup.eq_one_iff _).1 hu
    simp [MonoidHom.mem_ker, hL u h1]
  obtain ⟨χ', hχ'⟩ := ext_fac f₀ lam⁻¹ hker
  have hfin : Finite ((Z ⧸ L) ⧸ f₀.range) := by
    refine Finite.of_surjective (f := fun r : R => ((QuotientGroup.mk' L r.1 : Z ⧸ L) : (Z ⧸ L) ⧸ f₀.range)) ?_
    intro g
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨r, hr, t, ht⟩ := hcov z
    refine ⟨⟨r, hr⟩, QuotientGroup.eq.2 ⟨t, ?_⟩⟩
    have : (QuotientGroup.mk' L (r⁻¹ * z * (inc t)⁻¹) : Z ⧸ L) = 1 := (QuotientGroup.eq_one_iff _).2 ht
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    change f₀ t = (QuotientGroup.mk' L r)⁻¹ * QuotientGroup.mk' L z
    rw [← map_inv, ← map_mul, this]
    rfl
  have hfi : f₀.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨χ'.comp (QuotientGroup.mk' L), fun u => ?_, fun z hz => ?_, f₀.range.index * m,
    Nat.mul_pos (Nat.pos_of_ne_zero hfi.index_ne_zero) hm, fun z => ?_⟩
  · change χ' (f₀ u) = _
    simpa using hχ' u
  · change χ' (QuotientGroup.mk' L z) = 1
    have : QuotientGroup.mk' L z = 1 := (QuotientGroup.eq_one_iff z).2 hz
    rw [this, map_one]
  · obtain ⟨t, ht⟩ := Subgroup.pow_index_mem f₀.range (QuotientGroup.mk' L z)
    change χ' (QuotientGroup.mk' L z) ^ (f₀.range.index * m) = 1
    rw [pow_mul, ← map_pow, ← ht, hχ' t]
    simp [hlm t]

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {C : AdConj k} {E₀ : Fld}

theorem conj_mem_congruenceIdeles {M : ℕ} {z : (Ad k)ˣ} (hz : z ∈ WM k M) : C.u z ∈ WM k M := by
  have key : ∀ x : Ad k, x ∈ IntegralMultiples k M → C.c x ∈ IntegralMultiples k M := fun x hx v => by
    have h1 := C.val x (conjPlace k v)
    rw [cPl_cPl] at h1
    have hm : C.c (M : Ad k) = (M : Ad k) := map_natCast C.c M
    have h2 := C.val (M : Ad k) (conjPlace k v)
    rw [cPl_cPl, hm] at h2
    rw [h1]
    refine (hx _).trans (le_of_eq ?_)
    change _ = Valued.v ((M : Ad k) v)
    rw [h2]
    rfl
  refine ⟨?_, ?_⟩
  · have : ((C.u z : (Ad k)ˣ) : Ad k) - 1 = C.c ((z : Ad k) - 1) := by
      rw [map_sub, map_one]; rfl
    rw [this]; exact key _ hz.1
  · have : (((C.u z)⁻¹ : (Ad k)ˣ) : Ad k) - 1 = C.c (((z⁻¹ : (Ad k)ˣ) : Ad k) - 1) := by
      rw [map_sub, map_one, ← map_inv]; rfl
    rw [this]; exact key _ hz.2

theorem ad_inv (z : (Ad k)ˣ) (v : Pl k) : ((z⁻¹ : (Ad k)ˣ) : Ad k) v = ((z : Ad k) v)⁻¹ := by
  have h : (z : Ad k) v * ((z⁻¹ : (Ad k)ˣ) : Ad k) v = 1 := by
    rw [← ad_mul, Units.mul_inv]; rfl
  exact eq_inv_of_mul_eq_one_right h

theorem mem_congruenceIdeles_of_forall_place {M : ℕ} {t : (Ad k)ˣ} (h : ∀ v, ∃ z ∈ WM k M, (t : Ad k) v = (z : Ad k) v) : t ∈ WM k M := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · obtain ⟨z, hz, e⟩ := h v
    rw [ad_sub, e]
    exact hz.1 v
  · obtain ⟨z, hz, e⟩ := h v
    rw [ad_sub, ad_inv, e, ← ad_inv]
    exact hz.2 v

theorem opp_not_c (hB : Base k E₀) {w u : Pl k} (h : Opp E₀ w u) : ¬ Opp E₀ w (conjPlace k u) := by
  obtain ⟨⟨p, hp, hpw, hpu⟩, x, hx, hxE, hxu⟩ := h
  rintro ⟨-, y, hy, hyE, hyu⟩
  have key : ∀ z ∈ w.asIdeal, ((z : k) : Qb) ∈ E₀ → z * AdelicSimilitudeGroup.cc z ∈ u.asIdeal := fun z hz hzE => by
    obtain ⟨-, -, m, hm⟩ := AdelicSimilitudeGroup.conj_mem_and_trace_norm_int hB z hzE
    rw [hm]
    refine (AdelicSimilitudeGroup.int_mem_iff hp hpu m).2 ((AdelicSimilitudeGroup.int_mem_iff hp hpw m).1 ?_)
    rw [← hm]
    exact Ideal.mul_mem_right _ _ hz
  have h1 : x ∈ (conjPlace k u).asIdeal := by
    refine AdelicSimilitudeGroup.mem_cPl.2 ((u.isPrime.mem_or_mem (key x hx hxE)).resolve_left hxu)
  have h2 : y ∈ u.asIdeal := (u.isPrime.mem_or_mem (key y hy hyE)).resolve_right fun e => hyu (AdelicSimilitudeGroup.mem_cPl.2 e)
  have hxy : ((x + y : 𝓞 k) : k) = (x : k) + (y : k) := rfl
  have h3 : ((((x + y : 𝓞 k) : k)) : Qb) ∈ E₀ := by
    rw [hxy]
    exact add_mem hxE hyE
  have h4 := (u.isPrime.mem_or_mem (key (x + y) (add_mem hx hy) h3)).resolve_left fun e =>
    hxu ((Ideal.add_mem_iff_left _ h2).1 e)
  exact hyu ((Ideal.add_mem_iff_right _ h1).1 (AdelicSimilitudeGroup.mem_cPl.2 h4))

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {C : AdConj k} {E₀ : Fld}

theorem v_int {p : ℕ} (hp : p.Prime) {w : Pl k} (hw : (p : 𝓞 k) ∈ w.asIdeal) {m : ℤ} (h : ¬ (p : ℤ) ∣ m) :
    Valued.v (m : Ew k w) = 1 := by
  have h1 : ¬ (m : 𝓞 k) ∈ w.asIdeal := fun e => h ((AdelicSimilitudeGroup.int_mem_iff hp hw m).1 e)
  have h2 := v_alg w (((m : 𝓞 k) : k))
  have h3 : algebraMap k (Ew k w) (((m : 𝓞 k) : k)) = (m : Ew k w) := by
    rw [show (((m : 𝓞 k) : k)) = (m : k) by simp, map_intCast]
  rw [h3] at h2
  rw [h2]
  refine le_antisymm (w.valuation_le_one (K := k) _) (not_lt.1 fun e => h1 ?_)
  exact (w.valuation_lt_one_iff_mem _).1 e

theorem v_p {p : ℕ} {w : Pl k} (hw : (p : 𝓞 k) ∈ w.asIdeal) : Valued.v (p : Ew k w) < 1 := by
  have h2 := v_alg w ((((p : ℕ) : 𝓞 k) : k))
  have h3 : algebraMap k (Ew k w) ((((p : ℕ) : 𝓞 k) : k)) = (p : Ew k w) := by
    rw [show ((((p : ℕ) : 𝓞 k) : k)) = (p : k) by simp, map_natCast]
  rw [h3] at h2
  rw [h2]
  exact (w.valuation_lt_one_iff_mem _).2 hw

theorem int_form {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : m ≠ 0) : ∃ (e : ℕ) (b : ℤ), ¬ (p : ℤ) ∣ b ∧ m = p ^ e * b := by
  obtain ⟨e, n, hn, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hm) p hp.ne_one
  rcases Int.natAbs_eq m with h' | h'
  · refine ⟨e, n, by exact_mod_cast hn, ?_⟩
    rw [h', h]; push_cast; ring
  · refine ⟨e, -n, by rw [Int.dvd_neg]; exact_mod_cast hn, ?_⟩
    rw [h', h]; push_cast; ring

theorem rat_form {p : ℕ} (hp : p.Prime) {a : ℚ} (ha : a ≠ 0) : ∃ (e : ℤ) (b c : ℤ), ¬ (p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ c ∧
    a = (p : ℚ) ^ e * b / c := by
  obtain ⟨i, b, hb, e1⟩ := int_form hp (Rat.num_ne_zero.2 ha)
  obtain ⟨j, c, hc, e2⟩ := int_form hp (show (a.den : ℤ) ≠ 0 by exact_mod_cast a.den_nz)
  refine ⟨(i : ℤ) - j, b, c, hb, hc, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hc0 : (c : ℚ) ≠ 0 := by
    intro h
    rw [Int.cast_eq_zero] at h
    exact hc (h ▸ dvd_zero _)
  have e3 : (a.num : ℚ) = (p : ℚ) ^ i * b := by rw [e1]; push_cast; ring
  have e4 : (a.den : ℚ) = (p : ℚ) ^ j * c := by
    have : ((a.den : ℤ) : ℚ) = (p : ℚ) ^ j * c := by rw [e2]; push_cast; ring
    exact_mod_cast this
  rw [← Rat.num_div_den a, e3, e4, zpow_sub₀ hp0]
  simp only [zpow_natCast]
  field_simp

theorem v_form {p : ℕ} (hp : p.Prime) {w : Pl k} (hw : (p : 𝓞 k) ∈ w.asIdeal) {e b c : ℤ} (hb : ¬ (p : ℤ) ∣ b)
    (hc : ¬ (p : ℤ) ∣ c) {a : ℚ} (h : a = (p : ℚ) ^ e * b / c) : Valued.v (a : Ew k w) = Valued.v (p : Ew k w) ^ e := by
  rw [h]
  push_cast
  rw [map_div₀, map_mul, map_zpow₀, v_int hp hw hb, v_int hp hw hc, mul_one, div_one]

theorem rat_unit {p : ℕ} (hp : p.Prime) {w u : Pl k} (hw : (p : 𝓞 k) ∈ w.asIdeal) (hu : (p : 𝓞 k) ∈ u.asIdeal)
    {a : ℚ} (h : Valued.v (a : Ew k w) = 1) : Valued.v (a : Ew k u) = 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨e, b, c, hb, hc, e1⟩ := rat_form hp ha
  rw [v_form hp hu hb hc e1]
  rw [v_form hp hw hb hc e1] at h
  have hlt := v_p hw
  have hp0 : Valued.v (p : Ew k w) ≠ 0 := valuation_natCast_ne_zero hp.pos w
  have e0 : e = 0 := by
    rcases lt_trichotomy e 0 with h0 | h0 | h0
    · exfalso
      have := one_lt_zpow_of_neg₀ (zero_lt_iff.2 hp0) hlt h0
      exact absurd h (ne_of_gt this)
    · exact h0
    · exfalso
      have := zpow_lt_one₀ (zero_lt_iff.2 hp0) hlt h0
      exact absurd h (ne_of_lt this)
  rw [e0, zpow_zero]

theorem mul_complexConj_eq_one_of_isIntegral {x : kˣ} {r : ℚ} (hx : (x : k) * IsCMField.complexConj k x = algebraMap ℚ k r)
    (h1 : IsIntegral ℤ ((x : k) * IsCMField.complexConj k x))
    (h2 : IsIntegral ℤ ((x : k) * IsCMField.complexConj k x)⁻¹) : (x : k) * IsCMField.complexConj k x = 1 := by
  have lift : ∀ s : ℚ, IsIntegral ℤ (algebraMap ℚ k s) → ∃ m : ℤ, s = m := fun s hs => by
    have hi : IsIntegral ℤ s := (isIntegral_algHom_iff ((Algebra.ofId ℚ k).restrictScalars ℤ)
      (algebraMap ℚ k).injective).1 hs
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    exact ⟨m, by simpa using hm.symm⟩
  obtain ⟨m, hm⟩ := lift r (hx ▸ h1)
  obtain ⟨m', hm'⟩ := lift r⁻¹ (by rw [map_inv₀, ← hx]; exact h2)
  have r0 : r ≠ 0 := by
    rintro rfl
    have hc : IsCMField.complexConj k (x : k) ≠ 0 := by simp
    exact mul_ne_zero x.ne_zero hc (by rw [hx]; simp)
  have hmm : m * m' = 1 := by
    have : (m : ℚ) * m' = 1 := by rw [← hm, ← hm', mul_inv_cancel₀ r0]
    exact_mod_cast this
  obtain ⟨φ⟩ : Nonempty (k →+* ℂ) := inferInstance
  have hpos : 0 ≤ r := by
    have e := congrArg φ hx
    rw [map_mul, IsCMField.complexEmbedding_complexConj, Complex.mul_conj, eq_ratCast (algebraMap ℚ k) r, map_ratCast] at e
    have : ((Complex.normSq (φ x) : ℝ) : ℂ) = ((r : ℝ) : ℂ) := by simpa using e
    have e' : Complex.normSq (φ x) = (r : ℝ) := by exact_mod_cast this
    have := Complex.normSq_nonneg (φ x)
    rw [e'] at this
    exact_mod_cast this
  have : m = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmm with h | h
    · exact h
    · exfalso
      rw [hm, h] at hpos
      norm_num at hpos
  rw [hx, hm, this]
  simp

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {C : AdConj k} {E₀ : Fld}

variable (C E₀) in
def OppositeSimilitudeUnits (w₀ : Pl k) : Subgroup (AdelicCentre₂ C) where
  carrier := {y | ∃ a : ℚ, Valued.v (a : Ew k w₀) = 1 ∧ ∀ u, ((y.1 : (Ad k)ˣ) : Ad k) u = if Opp E₀ w₀ u then (a : Ew k u) else 1}
  one_mem' := ⟨1, by simp, fun u => by
    split_ifs <;> simp <;> rfl⟩
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, by push_cast; rw [map_mul, ha, hb, one_mul], fun u => ?_⟩
    have : (((x * y : AdelicCentre₂ C).1 : (Ad k)ˣ) : Ad k) u = ((x.1 : (Ad k)ˣ) : Ad k) u * ((y.1 : (Ad k)ˣ) : Ad k) u := rfl
    rw [this, hx, hy]
    split_ifs <;> simp
  inv_mem' := by
    rintro x ⟨a, ha, hx⟩
    refine ⟨a⁻¹, by push_cast; rw [map_inv₀, ha, inv_one], fun u => ?_⟩
    have : (((x⁻¹ : AdelicCentre₂ C).1 : (Ad k)ˣ) : Ad k) u = ((((x.1)⁻¹ : (Ad k)ˣ)) : Ad k) u := rfl
    rw [this, ad_inv, hx]
    split_ifs <;> simp

def IsEverywhereUnit (z : (Ad k)ˣ) : Prop := ∀ u, Valued.v ((z : Ad k) u) = 1

theorem IsEverywhereUnit.mul {a b : (Ad k)ˣ} (ha : IsEverywhereUnit a) (hb : IsEverywhereUnit b) : IsEverywhereUnit (a * b) := fun u => by
  rw [Units.val_mul, ad_mul, map_mul, ha u, hb u, one_mul]
theorem IsEverywhereUnit.inv {a : (Ad k)ˣ} (ha : IsEverywhereUnit a) : IsEverywhereUnit a⁻¹ := fun u => by
  rw [ad_inv, map_inv₀, ha u, inv_one]
theorem IsEverywhereUnit.c {a : (Ad k)ˣ} (ha : IsEverywhereUnit a) : IsEverywhereUnit (C.u a) := fun u => by
  have h1 := C.val (a : Ad k) (conjPlace k u)
  rw [cPl_cPl] at h1
  change Valued.v (C.c (a : Ad k) u) = 1
  rw [h1, ha]

theorem isEverywhereUnit_of_mem_congruenceIdeles {M : ℕ} {z : (Ad k)ˣ} (h : z ∈ WM k M) : IsEverywhereUnit z := fun u => by
  have h1 : Valued.v ((z : Ad k) u) ≤ 1 := mem_integralAdeles_of_sub_one_mem_integralMultiples h.1 u
  have h2 : Valued.v (((z⁻¹ : (Ad k)ˣ) : Ad k) u) ≤ 1 := mem_integralAdeles_of_sub_one_mem_integralMultiples h.2 u
  rw [ad_inv, map_inv₀] at h2
  refine le_antisymm h1 ?_
  have h0 : Valued.v ((z : Ad k) u) ≠ 0 := by
    intro e
    have e2 : (z : Ad k) u = 0 := (Valuation.zero_iff _).1 e
    have e3 : (z : Ad k) u * ((z⁻¹ : (Ad k)ˣ) : Ad k) u = 1 := by rw [← ad_mul, Units.mul_inv]; rfl
    rw [e2, zero_mul] at e3
    exact zero_ne_one e3
  exact (inv_le_one₀ (zero_lt_iff.2 h0)).1 h2

theorem IsU_of_mem_Ysub {w₀ : Pl k} {y : AdelicCentre₂ C} (h : y ∈ OppositeSimilitudeUnits C E₀ w₀) : IsEverywhereUnit y.1 := fun u => by
  obtain ⟨a, ha, hy⟩ := h
  rw [hy]
  split_ifs with ho
  · obtain ⟨⟨p, hp, hw, hu⟩, -⟩ := ho
    exact rat_unit hp hw hu ha
  · simp

theorem alg_U {s : k} (h0 : s ≠ 0) (h : IsEverywhereUnit (Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 s h0))) :
    IsIntegral ℤ s ∧ IsIntegral ℤ s⁻¹ := by
  constructor
  · exact (algebraMap_mem_finiteIntegralAdeles_iff s).1 fun u => (h u).le
  · refine (algebraMap_mem_finiteIntegralAdeles_iff s⁻¹).1 fun u => ?_
    have := h.inv u
    rw [← map_inv] at this
    exact le_of_eq this

theorem c_alg (x : kˣ) : C.u (Units.map (algebraMap k (Ad k)).toMonoidHom x) =
    Units.map (algebraMap k (Ad k)).toMonoidHom (Units.map (IsCMField.complexConj k : k →* k) x) :=
  Units.ext (C.ext x)

theorem consist (hB : Base k E₀) {lam : U1 C →* ℂˣ}
    (hr : ∀ z : U1 C, (∃ x : kˣ, Units.map (algebraMap k (Ad k)).toMonoidHom x = z.1) → lam z = 1)
    {M : ℕ} (hW : ∀ z : U1 C, z.1 ∈ WM k M → lam z = 1) {w₀ : Pl k} (z : U1 C)
    (h : normOneInclusionCentre z ∈ (RationalCentre C ⊔ (WM k M).subgroupOf (AdelicCentre₂ C)) ⊔ OppositeSimilitudeUnits C E₀ w₀) : lam z = 1 := by
  obtain ⟨a, ha, y, hy, e⟩ := Subgroup.mem_sup.1 h
  obtain ⟨q, hq, w, hw, rfl⟩ := Subgroup.mem_sup.1 ha
  obtain ⟨x, hx⟩ := mem_rationalCentre.1 hq
  have hw' : w.1 ∈ WM k M := Subgroup.mem_subgroupOf.1 hw
  have ez : z.1 = q.1 * w.1 * y.1 := by
    have := congrArg Subtype.val e
    exact this.symm
  have hz : z.1 * C.u z.1 = 1 := z.2
  set xc := Units.map (IsCMField.complexConj k : k →* k) x with hxc
  have hN : q.1 * C.u q.1 = Units.map (algebraMap k (Ad k)).toMonoidHom (x * xc) := by
    rw [← hx, c_alg, map_mul]
  obtain ⟨νw, hνw⟩ := w.2
  obtain ⟨νy, hνy⟩ := y.2
  have e1 : Units.map (algebraMap k (Ad k)).toMonoidHom (x * xc) * (w.1 * C.u w.1) * (y.1 * C.u y.1) = 1 := by
    rw [← hN, ← hz, ez, map_mul, map_mul]
    ac_rfl
  have e2 : Units.map (algebraMap k (Ad k)).toMonoidHom (x * xc) = ((w.1 * C.u w.1) * (y.1 * C.u y.1))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← mul_assoc]; exact e1
  have hQ : algebraMap k (Ad k) ((x * xc : kˣ) : k) ∈ RationalFiniteAdeles k := by
    have : ((Units.map (algebraMap k (Ad k)).toMonoidHom (x * xc) : (Ad k)ˣ) : Ad k) =
        (((νw * νy)⁻¹ : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k).1 := by
      rw [e2, hνw, hνy, ← map_mul, ← map_inv]; rfl
    have h2 := (((νw * νy)⁻¹ : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k).2
    rw [← this] at h2
    exact h2
  obtain ⟨r, hrr⟩ := exists_rat_of_mem_rationalFiniteAdeles₂ hQ
  have hU : IsEverywhereUnit (Units.map (algebraMap k (Ad k)).toMonoidHom (x * xc)) := by
    rw [e2]
    exact (((isEverywhereUnit_of_mem_congruenceIdeles hw').mul (isEverywhereUnit_of_mem_congruenceIdeles hw').c).mul ((IsU_of_mem_Ysub hy).mul (IsU_of_mem_Ysub hy).c)).inv
  have hxx : ((x * xc : kˣ) : k) = (x : k) * IsCMField.complexConj k x := rfl
  have s0 : ((x * xc : kˣ) : k) ≠ 0 := (x * xc).ne_zero
  have hU' : IsEverywhereUnit (Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 _ s0)) := by
    simpa using hU
  obtain ⟨i1, i2⟩ := alg_U s0 hU'
  have hone := mul_complexConj_eq_one_of_isIntegral (x := x) (r := r) hrr i1 i2
  have hq1 : q.1 ∈ U1 C := by
    change q.1 * C.u q.1 = 1
    rw [hN]
    exact Units.ext (by change algebraMap k (Ad k) ((x * xc : kˣ) : k) = 1; rw [hxx, hone, map_one])
  have lq := hr ⟨q.1, hq1⟩ ⟨x, hx⟩
  set t : (Ad k)ˣ := w.1 * y.1 with ht
  have et : z.1 = q.1 * t := by rw [ez, mul_assoc]
  have ht1 : t ∈ U1 C := by
    have : t = (q.1)⁻¹ * z.1 := by rw [et]; group
    rw [this]
    exact mul_mem (inv_mem hq1) z.2
  have htc : t * C.u t = 1 := ht1
  obtain ⟨a, ha, hya⟩ := hy
  have hwm : t ∈ WM k M := mem_congruenceIdeles_of_forall_place fun v => by
    by_cases ho : Opp E₀ w₀ v
    · have y_c : ((y.1 : (Ad k)ˣ) : Ad k) (conjPlace k v) = 1 := by rw [hya, if_neg (opp_not_c hB ho)]
      have c1 : ((C.u y.1 : (Ad k)ˣ) : Ad k) v = 1 := by
        change C.c ((y.1 : (Ad k)ˣ) : Ad k) v = 1
        rw [c_apply C (cPl_cPl v), y_c, map_one]
      have h3 : (t : Ad k) v * ((C.u t : (Ad k)ˣ) : Ad k) v = 1 := by
        rw [← ad_mul, ← Units.val_mul, htc]; rfl
      have h4 : ((C.u t : (Ad k)ˣ) : Ad k) v = ((C.u w.1 : (Ad k)ˣ) : Ad k) v := by
        rw [ht, map_mul, Units.val_mul, ad_mul, c1, mul_one]
      rw [h4] at h3
      exact ⟨(C.u w.1)⁻¹, inv_mem (conj_mem_congruenceIdeles hw'), by rw [ad_inv]; exact eq_inv_of_mul_eq_one_left h3⟩
    · refine ⟨w.1, hw', ?_⟩
      rw [ht, Units.val_mul, ad_mul, hya, if_neg ho, mul_one]
  have lt := hW ⟨t, ht1⟩ hwm
  have ee : z = ⟨q.1, hq1⟩ * ⟨t, ht1⟩ := Subtype.ext et
  rw [ee, map_mul, lq, lt, one_mul]

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ} {E₀ : Fld}

theorem zh_iZ_inv_mul_mem_U1 (hF : ReducedNormProperties N k B) (hN : Odd N) (z : AdelicCentre₂ C) : ((zh hF hN (iZ (B := B) z))⁻¹ * z).1 ∈ U1 C := by
  change ((zh hF hN (iZ (B := B) z))⁻¹ * z).1 * C.u ((zh hF hN (iZ (B := B) z))⁻¹ * z).1 = 1
  have h1 := zA_mul_conj_eq_nu hF hN (iZ (B := B) z)
  rw [similitudeFactor_central] at h1
  have h2 : ((zh hF hN (iZ (B := B) z))⁻¹ * z).1 = (zA hF (iZ (B := B) z))⁻¹ * z.1 := rfl
  rw [h2, map_mul, map_inv]
  calc _ = (zA hF (iZ (B := B) z) * C.u (zA hF (iZ (B := B) z)))⁻¹ * (C.u z.1 * z.1) := by
        rw [mul_inv]; ac_rfl
    _ = 1 := by rw [h1, inv_mul_cancel]

theorem exists_chi (hF : ReducedNormProperties N k B) (hN : Odd N) (hB : Base k E₀) {lam : U1 C →* ℂˣ}
    (hr : ∀ z : U1 C, (∃ x : kˣ, Units.map (algebraMap k (Ad k)).toMonoidHom x = z.1) → lam z = 1)
    {M : ℕ} (hW : ∀ z : U1 C, z.1 ∈ WM k M → lam z = 1) (w₀ : Pl k) {m : ℕ} (hm : 0 < m)
    (hlm : ∀ z, lam z ^ m = 1) {K : Subgroup (UnitarySimilitudeGroupType B C)} (hK : ∀ b ∈ K, (zh hF hN b).1 ∈ WM k M)
    {X : Finset (UnitarySimilitudeGroupType B C)} (hX : ∀ x, ∃ γ ∈ Del B C, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b) :
    ∃ χ : AdelicCentre₂ C →* ℂˣ, (∀ u, χ (normOneInclusionCentre u) = (lam u)⁻¹) ∧ (∀ z ∈ RationalCentre C, χ z = 1) ∧
      (∀ z : AdelicCentre₂ C, z.1 ∈ WM k M → χ z = 1) ∧ (∀ y ∈ OppositeSimilitudeUnits C E₀ w₀, χ y = 1) ∧ ∃ m', 0 < m' ∧ ∀ z, χ z ^ m' = 1 := by
  let L : Subgroup (AdelicCentre₂ C) := (RationalCentre C ⊔ (WM k M).subgroupOf (AdelicCentre₂ C)) ⊔ OppositeSimilitudeUnits C E₀ w₀
  have hZ : RationalCentre C ≤ L := le_sup_left.trans le_sup_left
  have hWz : (WM k M).subgroupOf (AdelicCentre₂ C) ≤ L := le_sup_right.trans le_sup_left
  have hY : OppositeSimilitudeUnits C E₀ w₀ ≤ L := le_sup_right
  obtain ⟨χ, h1, h2, h3⟩ := ext_gen normOneInclusionCentre L lam (fun u hu => consist hB hr hW u hu) hm hlm (X.image (zh hF hN))
    (fun z => by
      obtain ⟨γ, hγ, a, ha, b, hb, e⟩ := hX (iZ z)
      refine ⟨zh hF hN a, Finset.mem_image_of_mem _ ha, ⟨_, zh_iZ_inv_mul_mem_U1 hF hN z⟩, ?_⟩
      have e1 : normOneInclusionCentre (⟨_, zh_iZ_inv_mul_mem_U1 hF hN z⟩ : U1 C) = (zh hF hN (iZ (B := B) z))⁻¹ * z := Subtype.ext rfl
      have e2 : (zh hF hN a)⁻¹ * z * ((zh hF hN (iZ (B := B) z))⁻¹ * z)⁻¹ = zh hF hN γ * zh hF hN b := by
        rw [e, map_mul, map_mul, mul_inv, inv_inv]
        generalize zh hF hN a = A
        generalize zh hF hN γ = G
        generalize zh hF hN b = D
        rw [show A⁻¹ * z * (G * A * D * z⁻¹) = (A⁻¹ * A) * (z * z⁻¹) * (G * D) by ac_rfl]
        simp
      rw [e1, e2]
      exact mul_mem (hZ (zh_mem_Zq hF hN hγ)) (hWz (Subgroup.mem_subgroupOf.2 (hK b hb))))
  exact ⟨χ, h1, fun z hz => h2 z (hZ hz), fun z hz => h2 z (hWz (Subgroup.mem_subgroupOf.2 hz)),
    fun y hy => h2 y (hY hy), h3⟩

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ}

structure Dat (hF : ReducedNormProperties N k B) (hN : Odd N) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (χ : AdelicCentre₂ C →* ℂˣ)
    (lam : U1 C →* ℂˣ) : Prop where
  hπ : Const (RationalPoints B C) (tr1 _) π
  centralScalarAction : ∀ z, ∀ f ∈ π, ∀ x, f (x * iU z) = (lam z : ℂ) • f x
  hχ : ∀ u, χ (normOneInclusionCentre u) = (lam u)⁻¹
  hc : ∀ u, (starRingEnd ℂ) (lam u : ℂ) = (((lam u)⁻¹ : ℂˣ) : ℂ)
  hq : ∀ z ∈ RationalCentre C, χ z = 1

variable {hF : ReducedNormProperties N k B} {hN : Odd N} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)} {χ : AdelicCentre₂ C →* ℂˣ}
  {lam : U1 C →* ℂˣ}

variable (hF hN χ) in
def ExtendedForm (f : FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) : UnitarySimilitudeGroupType B C → ℂ :=
  fun g => (χ (zh hF hN g) : ℂ) * starRingEnd ℂ (f (uh hF hN g) 0)

theorem Yf_map_add (f f' : FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) : ExtendedForm hF hN χ (f + f') = ExtendedForm hF hN χ f + ExtendedForm hF hN χ f' := funext fun g => by
  simp [ExtendedForm, mul_add]

theorem Yf_smul_eq_conj_smul (c : ℂ) (f : FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) : ExtendedForm hF hN χ (c • f) = starRingEnd ℂ c • ExtendedForm hF hN χ f := funext fun g => by
  simp [ExtendedForm]; ring

theorem toGU_injective : Function.Injective (unitaryToSimilitude₃ : FiniteAdelicUnitaryGroup₄ B C → UnitarySimilitudeGroupType B C) := fun a b h =>
  Subtype.ext (congrArg (fun x : UnitarySimilitudeGroupType B C => (x.1 : UnitaryTraceComparison.FiniteAdelicUnits k B)) h)

def tU (hF : ReducedNormProperties N k B) (hN : Odd N) (z : AdelicCentre₂ C) : U1 C := ⟨_, zh_iZ_inv_mul_mem_U1 (B := B) hF hN z⟩

theorem normOneInclusionCentre_normOnePart (z : AdelicCentre₂ C) : normOneInclusionCentre (tU hF hN z) = (zh hF hN (iZ (B := B) z))⁻¹ * z := Subtype.ext rfl

theorem uh_iZ_eq_iU_tU (z : AdelicCentre₂ C) : uh hF hN (iZ z) = iU (tU hF hN z) := by
  apply toGU_injective
  rw [toGU_normOneInclusion, normOneInclusionCentre_normOnePart, map_mul, map_inv]
  exact Subtype.ext rfl

theorem Yf_iZ_mul (D : Dat hF hN π χ lam) {f} (hf : f ∈ π) (z : AdelicCentre₂ C) (g : UnitarySimilitudeGroupType B C) :
    ExtendedForm hF hN χ f (iZ z * g) = χ z * ExtendedForm hF hN χ f g := by
  have e1 : f (uh hF hN (iZ z * g)) 0 = (lam (tU hF hN z) : ℂ) * f (uh hF hN g) 0 := by
    rw [map_mul, uh_iZ_eq_iU_tU, iU_mul_comm, D.centralScalarAction _ f hf]; rfl
  have e2 : χ z = χ (zh hF hN (iZ (B := B) z)) * (lam (tU hF hN z))⁻¹ := by
    rw [← D.hχ, ← map_mul, normOneInclusionCentre_normOnePart, mul_inv_cancel_left]
  simp only [ExtendedForm]
  rw [e1, map_mul (starRingEnd ℂ), D.hc, map_mul (zh hF hN), map_mul χ, e2]
  push_cast
  ring

theorem Yf_toGU_eq_conj (D : Dat hF hN π χ lam) {f} (hf : f ∈ π) (u : FiniteAdelicUnitaryGroup₄ B C) :
    ExtendedForm hF hN χ f (unitaryToSimilitude₃ u) = starRingEnd ℂ (f u 0) := by
  have hd := dec hF hN (unitaryToSimilitude₃ u)
  set z₀ := zh hF hN (unitaryToSimilitude₃ u) with hz
  set u₀ := uh hF hN (unitaryToSimilitude₃ u) with hu
  have h1 : iZ (B := B) z₀ = unitaryToSimilitude₃ (u * u₀⁻¹) := by
    rw [map_mul, map_inv, ← hd, mul_inv_cancel_right]
  have hn : z₀.1 ∈ U1 C := by
    have := similitudeFactor_central (B := B) z₀
    rw [h1] at this
    have e : nu (unitaryToSimilitude₃ (u * u₀⁻¹) : UnitarySimilitudeGroupType B C) = 1 := Units.ext (nu_eq (by
      have h2 := (u * u₀⁻¹).2
      change dag B (adc C) (u * u₀⁻¹).1.1 * (u * u₀⁻¹).1.1 = _
      rw [(show dag B (adc C) (u * u₀⁻¹).1.1 * (u * u₀⁻¹).1.1 = 1 from h2)]
      simp [Algebra.TensorProduct.one_def]))
    rw [e] at this
    change z₀.1 * C.u z₀.1 = 1
    rw [mul_comm]; exact this.symm
  let t : U1 C := ⟨z₀.1, hn⟩
  have ht : normOneInclusionCentre t = z₀ := Subtype.ext rfl
  have h3 : iU (B := B) t = u * u₀⁻¹ := by
    apply toGU_injective
    rw [toGU_normOneInclusion, ht, h1]
  have h4 : u = iU t * u₀ := by rw [h3]; group
  have e1 : f u 0 = (lam t : ℂ) * f u₀ 0 := by
    conv_lhs => rw [h4, iU_mul_comm, D.centralScalarAction _ f hf]
    rfl
  simp only [ExtendedForm]
  rw [← hz, ← hu, ← ht, D.hχ, e1, map_mul (starRingEnd ℂ), D.hc]

theorem Yf_mul_toGU_eq_act (D : Dat hF hN π χ lam) {f} (hf : f ∈ π) (g : UnitarySimilitudeGroupType B C) (u : FiniteAdelicUnitaryGroup₄ B C) :
    ExtendedForm hF hN χ f (g * unitaryToSimilitude₃ u) = ExtendedForm hF hN χ (act (tr1 _) u f) g := by
  have h := dec hF hN g
  have h2 : g * unitaryToSimilitude₃ u = iZ (zh hF hN g) * unitaryToSimilitude₃ (uh hF hN g * u) := by
    rw [map_mul, ← mul_assoc, h]
  rw [h2, Yf_iZ_mul D hf, Yf_toGU_eq_conj D hf]
  simp [ExtendedForm, act_trivial_one_dim_apply]

theorem Yf_mul_iZ_eq_char_mul (D : Dat hF hN π χ lam) {f} (hf : f ∈ π) (g : UnitarySimilitudeGroupType B C) (z : AdelicCentre₂ C) :
    ExtendedForm hF hN χ f (g * iZ z) = χ z * ExtendedForm hF hN χ f g := by
  rw [← iZ_mul_comm, Yf_iZ_mul D hf]

theorem eq_zero_of_Yf_eq_zero (D : Dat hF hN π χ lam) {f} (hf : f ∈ π) (h : ExtendedForm hF hN χ f = 0) : f = 0 := by
  refine funext fun u => funext fun i => ?_
  rw [Subsingleton.elim i 0]
  have := congrFun h (unitaryToSimilitude₃ u)
  rw [Yf_toGU_eq_conj D hf] at this
  simpa using this

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ}
  {hF : ReducedNormProperties N k B} {hN : Odd N} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)} {χ : AdelicCentre₂ C →* ℂˣ}
  {lam : U1 C →* ℂˣ}

theorem rightTranslation_apply_eq {Γ : Type} [Group Γ] (g : Γ) (f : Γ → ℂ) (x : Γ) : rt Γ g f x = f (x * g) := rfl

variable (hF hN π χ) in
def ExtendedFormSpace : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ) where
  carrier := {y | ∃ f ∈ π, y = ExtendedForm hF hN χ f}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
    exact ⟨f + f', add_mem hf hf', (Yf_map_add f f').symm⟩
  zero_mem' := ⟨0, zero_mem _, funext fun g => by simp [ExtendedForm]⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨starRingEnd ℂ c • f, π.smul_mem _ hf, by rw [Yf_smul_eq_conj_smul, Complex.conj_conj]⟩

theorem mem_extendedFormSpace {y} : y ∈ ExtendedFormSpace hF hN π χ ↔ ∃ f ∈ π, y = ExtendedForm hF hN χ f := Iff.rfl

theorem rt_Yf_eq_smul (D : Dat hF hN π χ lam) {f} (hf : f ∈ π) (g : UnitarySimilitudeGroupType B C) :
    rt _ g (ExtendedForm hF hN χ f) = (χ (zh hF hN g) : ℂ) • ExtendedForm hF hN χ (act (tr1 _) (uh hF hN g) f) := by
  funext x
  have h := dec hF hN g
  rw [rightTranslation_apply_eq, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← h, iZ_mul_comm, ← mul_assoc, Yf_mul_iZ_eq_char_mul D hf, Yf_mul_toGU_eq_act D hf]

theorem rt_toGU_Yf (D : Dat hF hN π χ lam) {f} (hf : f ∈ π) (u : FiniteAdelicUnitaryGroup₄ B C) :
    rt _ (unitaryToSimilitude₃ u) (ExtendedForm hF hN χ f) = ExtendedForm hF hN χ (act (tr1 _) u f) := funext fun x => by
  rw [rightTranslation_apply_eq, Yf_mul_toGU_eq_act D hf]

theorem rt_mem_Pm (D : Dat hF hN π χ lam) (g : UnitarySimilitudeGroupType B C) {y} (hy : y ∈ ExtendedFormSpace hF hN π χ) : rt _ g y ∈ ExtendedFormSpace hF hN π χ := by
  obtain ⟨f, hf, rfl⟩ := hy
  rw [rt_Yf_eq_smul D hf]
  exact Submodule.smul_mem _ _ ⟨_, D.hπ.2.2.1 _ _ hf, rfl⟩

theorem Pm_irreducible (D : Dat hF hN π χ lam) {P' : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hle : P' ≤ ExtendedFormSpace hF hN π χ)
    (hst : ∀ g, ∀ y ∈ P', rt _ g y ∈ P') : P' = ⊥ ∨ P' = ExtendedFormSpace hF hN π χ := by
  let π' : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) :=
    { carrier := {f | f ∈ π ∧ ExtendedForm hF hN χ f ∈ P'}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by rw [Yf_map_add]; exact add_mem ha.2 hb.2⟩
      zero_mem' := ⟨zero_mem _, by
        have : ExtendedForm hF hN χ (0 : FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) = 0 := funext fun g => by simp [ExtendedForm]
        rw [this]; exact zero_mem _⟩
      smul_mem' := fun c f hf => ⟨π.smul_mem _ hf.1, by rw [Yf_smul_eq_conj_smul]; exact P'.smul_mem _ hf.2⟩ }
  have h1 : π' ≤ π := fun f hf => hf.1
  have h2 : ∀ g, ∀ f ∈ π', act (tr1 _) g f ∈ π' := fun g f hf =>
    ⟨D.hπ.2.2.1 g f hf.1, by rw [← rt_toGU_Yf D hf.1]; exact hst _ _ hf.2⟩
  rcases D.hπ.2.2.2 π' h1 h2 with h | h
  · left
    refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
    obtain ⟨f, hf, rfl⟩ := hle hy
    have : f ∈ π' := ⟨hf, hy⟩
    rw [h] at this
    have e : f = 0 := (Submodule.mem_bot ℂ).1 this
    rw [e]
    exact funext fun g => by simp [ExtendedForm]
  · right
    refine le_antisymm hle ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [← h] at hf
    exact hf.2

theorem extendedFormSpace_ne_bot (D : Dat hF hN π χ lam) : ExtendedFormSpace hF hN π χ ≠ ⊥ := by
  obtain ⟨f₀, h₀, n₀⟩ := (Submodule.ne_bot_iff _).1 D.hπ.2.1
  refine (Submodule.ne_bot_iff _).2 ⟨_, ⟨f₀, h₀, rfl⟩, fun e => n₀ (eq_zero_of_Yf_eq_zero D h₀ e)⟩

theorem Yf_mem_AF (D : Dat hF hN π χ lam) {M : ℕ} (hM : 0 < M) (hW : ∀ z : AdelicCentre₂ C, z.1 ∈ WM k M → χ z = 1)
    {f} (hf : f ∈ π) {V : Subgroup (FiniteAdelicUnitaryGroup₄ B C)} (hV : ∀ u ∈ V, ∀ x, f (x * u) = f x) :
    ExtendedForm hF hN χ f ∈ DoubleCosetFunctions (lev hF hN V M) (Del B C) := by
  refine ⟨Hk.mem_subgroupFixedVectors₂.2 fun b hb => ?_, fun γ hγ x => ?_⟩
  · funext x
    rw [rightTranslation_apply_eq]
    have := hV _ (mem_lev.1 hb).1 (uh hF hN x)
    simp only [ExtendedForm, map_mul]
    rw [this, hW _ (mem_lev.1 hb).2]
    simp
  · have := (form_left_invariant_and_smooth (D.hπ.1 hf)).1 _ (uh_mem_rationalPoints hF hN hγ) (uh hF hN x)
    simp only [ExtendedForm, map_mul]
    rw [this, D.hq _ (zh_mem_Zq hF hN hγ)]
    simp

theorem ConstU_Pm (D : Dat hF hN π χ lam) {M : ℕ} (hM : 0 < M) (hW : ∀ z : AdelicCentre₂ C, z.1 ∈ WM k M → χ z = 1) :
    ConstU (ExtendedFormSpace hF hN π χ) := by
  refine ⟨?_, extendedFormSpace_ne_bot D, fun g f hf => rt_mem_Pm D g hf, fun P' h1 h2 => Pm_irreducible D h1 h2⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨-, h0 | ⟨V, hV, -, hfix⟩⟩ := form_left_invariant_and_smooth (D.hπ.1 hf)
  · refine ⟨⊤, by simp, ?_⟩
    have : ExtendedForm hF hN χ f = 0 := by rw [h0]; exact funext fun g => by simp [ExtendedForm]
    rw [this]
    exact zero_mem _
  · exact ⟨_, lev_open hF hN hV hM, Yf_mem_AF D hM hW hf hfix⟩

theorem IsExt_Pm (D : Dat hF hN π χ lam) : IsExt π (ExtendedFormSpace hF hN π χ) := by
  constructor
  · rintro _ ⟨f, hf, rfl⟩
    have : (fun u (_ : Fin 1) => starRingEnd ℂ (ExtendedForm hF hN χ f (unitaryToSimilitude₃ u))) = f := funext fun u => funext fun i => by
      rw [Subsingleton.elim i 0, Yf_toGU_eq_conj D hf, Complex.conj_conj]
    rw [this]; exact hf
  · rintro _ ⟨f, hf, rfl⟩ h
    have : f = 0 := by
      refine funext fun u => funext fun i => ?_
      rw [Subsingleton.elim i 0]
      have := h u
      rw [Yf_toGU_eq_conj D hf] at this
      simpa using this
    rw [this]
    exact funext fun g => by simp [ExtendedForm]

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ}
  {hF : ReducedNormProperties N k B} {hN : Odd N} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)} {χ : AdelicCentre₂ C →* ℂˣ}
  {lam : U1 C →* ℂˣ}

theorem MultU_Pm (D : Dat hF hN π χ lam) (h1 : MultOne C (tr1 _) π)
    {V₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)} (hVo : IsOpen (V₀ : Set (FiniteAdelicUnitaryGroup₄ B C))) (hVc : IsCompact (V₀ : Set (FiniteAdelicUnitaryGroup₄ B C))) :
    HasMultiplicityOneRegular (ExtendedFormSpace hF hN π χ) := by
  intro P' hP' φ hφ
  let y₀ : π → ExtendedFormSpace hF hN π χ := fun f => ⟨ExtendedForm hF hN χ f.1, f.1, f.2, rfl⟩
  let Φ : π →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) :=
    { toFun := fun f u _ => starRingEnd ℂ ((φ (y₀ f) : UnitarySimilitudeGroupType B C → ℂ) (unitaryToSimilitude₃ u))
      map_add' := fun a b => by
        have : y₀ (a + b) = y₀ a + y₀ b := Subtype.ext (Yf_map_add _ _)
        funext u i
        simp only [this, map_add]
        simp
      map_smul' := fun c a => by
        have : y₀ (c • a) = starRingEnd ℂ c • y₀ a := Subtype.ext (Yf_smul_eq_conj_smul _ _)
        funext u i
        simp only [this, map_smul]
        simp }
  have Φ_apply : ∀ f u i, Φ f u i = starRingEnd ℂ ((φ (y₀ f) : UnitarySimilitudeGroupType B C → ℂ) (unitaryToSimilitude₃ u)) := fun _ _ _ => rfl
  have hsf : ∀ f, Φ f ∈ SmoothAlgebraicForms (RationalPoints B C) (tr1 _) := fun f => by
    obtain ⟨K', hK'o, hK'⟩ := hP'.1 _ (φ (y₀ f)).2
    refine Submodule.subset_span ⟨fun γ hγ x => ?_, V₀ ⊓ K'.comap unitaryToSimilitude₃, hVo.inter (hK'o.preimage continuous_toGU), ?_, fun u hu => ?_⟩
    · funext i
      rw [Φ_apply, Φ_apply, map_mul]
      congr 1
      exact hK'.2 _ (toGU_mem_of_mem_rationalPoints hγ) _
    · exact hVc.inter_right (Subgroup.isClosed_of_isOpen _ (hK'o.preimage continuous_toGU))
    · funext x i
      rw [act_trivial_one_dim_apply, Φ_apply, Φ_apply, map_mul]
      congr 1
      have := Hk.mem_subgroupFixedVectors₂.1 hK'.1 _ hu.2
      exact congrFun this _
  have heq : ∀ (g : FiniteAdelicUnitaryGroup₄ B C) (f f' : π), (f' : FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) = act (tr1 _) g f → Φ f' = act (tr1 _) g (Φ f) := by
    intro g f f' e
    have e1 : ((y₀ f' : ExtendedFormSpace hF hN π χ) : UnitarySimilitudeGroupType B C → ℂ) = rt _ (unitaryToSimilitude₃ g) (y₀ f) := by
      change ExtendedForm hF hN χ f'.1 = rt _ (unitaryToSimilitude₃ g) (ExtendedForm hF hN χ f.1)
      rw [e, rt_toGU_Yf D f.2]
    have e2 := hφ (unitaryToSimilitude₃ g) (y₀ f) (y₀ f') e1
    funext x i
    rw [act_trivial_one_dim_apply, Φ_apply, Φ_apply, e2, rightTranslation_apply_eq, map_mul]
  have hΦ := h1 Φ hsf heq
  have hle : P' ≤ ExtendedFormSpace hF hN π χ := fun y hy => by
    obtain ⟨f, hf, e⟩ := (φ.symm ⟨y, hy⟩).2
    let f' : π := ⟨f, hf⟩
    have e0 : φ.symm ⟨y, hy⟩ = y₀ f' := Subtype.ext e
    have e1 : φ (y₀ f') = ⟨y, hy⟩ := by rw [← e0]; simp
    refine ⟨Φ f', hΦ f', funext fun g => ?_⟩
    have hz : ∀ z : AdelicCentre₂ C, rt _ (iZ z) y = (χ z : ℂ) • y := fun z => by
      have e2 : (((χ z : ℂ) • y₀ f' : ExtendedFormSpace hF hN π χ) : UnitarySimilitudeGroupType B C → ℂ) = rt _ (iZ z) (y₀ f') := by
        funext x
        rw [rightTranslation_apply_eq]
        change _ = ExtendedForm hF hN χ f (x * iZ z)
        rw [Yf_mul_iZ_eq_char_mul D hf]
        rfl
      have e3 := hφ (iZ z) (y₀ f') _ e2
      rw [map_smul, e1] at e3
      exact e3.symm
    have hd := dec hF hN g
    have : y g = χ (zh hF hN g) * y (unitaryToSimilitude₃ (uh hF hN g)) := by
      have := congrFun (hz (zh hF hN g)) (unitaryToSimilitude₃ (uh hF hN g))
      rw [rightTranslation_apply_eq, ← iZ_mul_comm, hd] at this
      exact this
    rw [this]
    change _ = (χ (zh hF hN g) : ℂ) * starRingEnd ℂ (Φ f' (uh hF hN g) 0)
    rw [Φ_apply, e1, Complex.conj_conj]
  rcases Pm_irreducible D hle hP'.2.2.1 with h | h
  · exact absurd h hP'.2.1
  · exact h

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ}

theorem hpoly_conj (N q : ℕ) (t : ℕ → ℂ) : (hpoly N q t).map (starRingEnd ℂ) = hpoly N q fun i => conj (t i) := by
  simp [hpoly, Polynomial.map_sum, Polynomial.map_monomial, map_mul, map_pow]

theorem regular_of_isExtension {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)} {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hext : IsExt π P)
    (hg : Gen C N (tr1 _) π) : HasGenericSplitParameters N P := by
  intro w ψ a y α hw hI hy y0 hE i i'
  obtain ⟨j, Jj⟩ := HeckeEigenvectors.exists_isLocalSection (B := B) (C := C) (N := N) hw ψ
  have aj : ∀ g, a g = unitaryToSimilitude₃ (j g) := fun g => LocalHeckeLift.isLocalAtPlace_ext ψ (hI g).1 ⟨j g, Jj.gv g, rfl⟩
    ((hI g).2.trans (Jj.ii g).symm)
  obtain ⟨hfix, t, ht, hp⟩ := hE
  have hA : ∀ g v, HeckeEigenvectors.barU (B := B) (C := C) (((rt _).comp a) g v) = ((rt _).comp j) g (HeckeEigenvectors.barU v) := fun g v => by
    funext u
    simp only [MonoidHom.comp_apply, HeckeEigenvectors.rightTranslation_apply₈, HeckeEigenvectors.conjRestriction_apply, aj, map_mul]
  have hmem : (HeckeEigenvectors.ev0 _).symm (HeckeEigenvectors.barU y) ∈ π := hext.1 y hy
  have b0 : HeckeEigenvectors.barU y ≠ 0 := fun h => y0 (hext.2 y hy fun u => by
    have := congrFun h u
    simpa [HeckeEigenvectors.conjRestriction_apply] using this)
  have hfix' : HeckeEigenvectors.barU y ∈ subgroupFixedVectors (KOs w N) ((rt _).comp j) := Hk.mem_subgroupFixedVectors₂.2 fun c hc' => by
    rw [← hA, Hk.mem_subgroupFixedVectors₂.1 hfix c hc']
  have hcj : ∀ i ≤ N, hk (KOs w N) ((rt _).comp j) (HeckeIndicator₂ w N i) (HeckeEigenvectors.barU y) = conj (t i) • HeckeEigenvectors.barU y := fun i hi => by
    rw [← HeckeEigenvectors.hecke_map_of_additive_intertwiner HeckeEigenvectors.barU hA (LocalHeckeLift.heckeFunction_heckeIndicator i), ht i hi, HeckeEigenvectors.conjRestriction_smul]
  have hq := HeckeEigenvectors.hpoly_of Jj hmem b0 hfix' hcj
  have e : hpoly N (qw w) (fun i => conj (t i)) = ∏ i, (X - Polynomial.C (conj (α i))) := by
    rw [← hpoly_conj, hp, Polynomial.map_prod]
    simp
  have root : ∀ m, (hpoly N (qw w) fun i => conj (t i)).IsRoot (conj (α m)) := fun m => by
    rw [e, IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
  intro h
  refine hg w ψ _ hw hq _ _ (root i') (root i) ?_
  rw [h, map_mul, map_natCast]

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ} {E₀ : Fld}

def mulCentralLevel (K₃ : Subgroup (UnitarySimilitudeGroupType B C)) (T : Subgroup (AdelicCentre₂ C)) : Subgroup (UnitarySimilitudeGroupType B C) where
  carrier := {g | ∃ t ∈ T, (iZ t)⁻¹ * g ∈ K₃}
  one_mem' := ⟨1, one_mem _, by simp [one_mem]⟩
  mul_mem' := by
    rintro g h ⟨s, hs, a⟩ ⟨t, ht, b⟩
    refine ⟨s * t, mul_mem hs ht, ?_⟩
    have e : (iZ (s * t))⁻¹ * (g * h) = ((iZ s)⁻¹ * g) * ((iZ t)⁻¹ * h) := by
      have c : (iZ (B := B) t)⁻¹ * ((iZ s)⁻¹ * g) = ((iZ s)⁻¹ * g) * (iZ t)⁻¹ := by
        rw [← map_inv]; exact iZ_mul_comm _ _
      calc _ = ((iZ (B := B) t)⁻¹ * ((iZ s)⁻¹ * g)) * h := by rw [map_mul]; group
        _ = _ := by rw [c]; group
    rw [e]
    exact mul_mem a b
  inv_mem' := by
    rintro g ⟨t, ht, a⟩
    refine ⟨t⁻¹, inv_mem ht, ?_⟩
    have e : (iZ (B := B) t⁻¹)⁻¹ * g⁻¹ = ((iZ t)⁻¹ * g)⁻¹ := by
      rw [map_inv, inv_inv, mul_inv_rev, inv_inv]
      exact iZ_mul_comm _ _
    rw [e]
    exact inv_mem a

theorem isOpen_mulCentralLevel {K₃ : Subgroup (UnitarySimilitudeGroupType B C)} (h : IsOpen (K₃ : Set (UnitarySimilitudeGroupType B C))) (T : Subgroup (AdelicCentre₂ C)) :
    IsOpen (mulCentralLevel K₃ T : Set (UnitarySimilitudeGroupType B C)) :=
  Subgroup.isOpen_mono (fun g hg => ⟨1, one_mem _, by simpa using hg⟩) h

theorem isCompact_mulCentralLevel {K₃ : Subgroup (UnitarySimilitudeGroupType B C)} (h : IsCompact (K₃ : Set (UnitarySimilitudeGroupType B C))) {T : Subgroup (AdelicCentre₂ C)}
    (hT : IsCompact (T : Set (AdelicCentre₂ C))) : IsCompact (mulCentralLevel K₃ T : Set (UnitarySimilitudeGroupType B C)) := by
  have := (hT.prod h).image (f := fun p : AdelicCentre₂ C × UnitarySimilitudeGroupType B C => iZ (B := B) p.1 * p.2)
    ((continuous_centreInclusion.comp continuous_fst).mul continuous_snd)
  convert this using 1
  ext g
  constructor
  · rintro ⟨t, ht, a⟩
    exact ⟨(t, _), ⟨ht, a⟩, by simp⟩
  · rintro ⟨⟨t, c⟩, ⟨ht, hc⟩, rfl⟩
    exact ⟨t, ht, by simpa using hc⟩

theorem Ysub_le_WM_one {w₀ : Pl k} : OppositeSimilitudeUnits C E₀ w₀ ≤ (WM k 1).subgroupOf (AdelicCentre₂ C) := fun y hy => by
  have hU := IsU_of_mem_Ysub hy
  have h1 : ∀ z : (Ad k)ˣ, IsEverywhereUnit z → (z : Ad k) - 1 ∈ IntegralMultiples k 1 := fun z hz v => by
    rw [ad_sub, Nat.cast_one, map_one]
    have e1 : (1 : Ad k) v = 1 := rfl
    rw [e1]
    exact (Valuation.map_sub _ _ _).trans (max_le (hz v).le (le_of_eq (map_one _)))
  exact Subgroup.mem_subgroupOf.2 ⟨h1 _ hU, h1 _ hU.inv⟩

theorem sub_cpt {M : ℕ} (hM : 0 < M) : IsCompact (((WM k M).subgroupOf (AdelicCentre₂ C) : Subgroup (AdelicCentre₂ C)) : Set (AdelicCentre₂ C)) :=
  (isClosed_adelicCentre.isClosedEmbedding_subtypeVal).isCompact_preimage (isCompact_WM hM)

theorem isCompact_closure_oppositeSimilitudeUnits (w₀ : Pl k) : IsCompact (((OppositeSimilitudeUnits C E₀ w₀).topologicalClosure : Subgroup (AdelicCentre₂ C)) : Set (AdelicCentre₂ C)) :=
  (sub_cpt one_pos).of_isClosed_subset (Subgroup.isClosed_topologicalClosure _)
    (Subgroup.topologicalClosure_minimal _ Ysub_le_WM_one (sub_cpt one_pos).isClosed)

theorem chi_closure {χ : AdelicCentre₂ C →* ℂˣ} {M : ℕ} (hM : 0 < M) (hW : ∀ z : AdelicCentre₂ C, z.1 ∈ WM k M → χ z = 1)
    {T : Subgroup (AdelicCentre₂ C)} (hT : ∀ y ∈ T, χ y = 1) : ∀ y ∈ T.topologicalClosure, χ y = 1 := by
  have ho : IsOpen ((WM k M).subgroupOf (AdelicCentre₂ C) : Set (AdelicCentre₂ C)) :=
    (isOpen_WM hM).preimage continuous_subtype_val
  have h1 : IsOpen (χ.ker : Set (AdelicCentre₂ C)) := Subgroup.isOpen_mono (fun z hz => hW z (Subgroup.mem_subgroupOf.1 hz)) ho
  exact fun y hy => Subgroup.topologicalClosure_minimal _ (fun y hy => hT y hy)
    (Subgroup.isClosed_of_isOpen _ h1) hy

theorem exists_adelicCentre_of_val_eq_tmul_one {δ : UnitarySimilitudeGroupType B C} {z : Ad k} (h : (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = z ⊗ₜ[k] (1 : B)) :
    ∃ y : AdelicCentre₂ C, ((y.1 : (Ad k)ˣ) : Ad k) = z ∧ iZ y = δ := by
  have h1 := nu_spec δ
  rw [h, dag_tmul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h1
  have h2 : C.c z * z = nu δ := tmul_inj h1
  let zu : (Ad k)ˣ := ⟨z, C.c z * (((nu δ)⁻¹ : (Ad k)ˣ) : Ad k), by
      rw [← mul_assoc, mul_comm z, h2, Units.mul_inv], by
      rw [mul_comm, ← mul_assoc, mul_comm z, h2, Units.mul_inv]⟩
  refine ⟨⟨zu, nuQ δ, Units.ext ?_⟩, rfl, Subtype.ext (Units.ext h.symm)⟩
  change z * C.c z = nu δ
  rw [mul_comm, h2]

theorem opp_self (w : Pl k) : ¬ Opp E₀ w w := fun h => by
  obtain ⟨-, x, h1, -, h2⟩ := h
  exact h2 h1

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ} {E₀ : Fld}
  {hF : ReducedNormProperties N k B} {hN : Odd N} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)} {χ : AdelicCentre₂ C →* ℂˣ}
  {lam : U1 C →* ℂˣ}

theorem good_lev (D : Dat hF hN π χ lam) {M : ℕ} (hM : 0 < M) (hW : ∀ z : AdelicCentre₂ C, z.1 ∈ WM k M → χ z = 1)
    {w : Pl k} (hY : ∀ y ∈ OppositeSimilitudeUnits C E₀ w, χ y = 1) (ψ : Spl B N w) {a : GLw w N →* UnitarySimilitudeGroupType B C}
    (hI : IsInc ψ a) (ha : Continuous a) (hcw : Continuous (cwG (C := C) ψ))
    (hcomm : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ) {f : FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ} (hf : f ∈ π) (f0 : f ≠ 0)
    (hK : ∀ u ∈ Kw C ψ, act (tr1 _) u f = f) :
    ∃ K : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K : Set (UnitarySimilitudeGroupType B C)) ∧ IsCompact (K : Set (UnitarySimilitudeGroupType B C)) ∧ GoodAt E₀ K ψ ∧
      ExtendedFormSpace hF hN π χ ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ := by
  obtain ⟨-, h0 | ⟨V, hVo, hVc, hfix⟩⟩ := form_left_invariant_and_smooth (D.hπ.1 hf)
  · exact absurd h0 f0
  set T := (OppositeSimilitudeUnits C E₀ w).topologicalClosure with hT
  set K₄ := mulCentralLevel (lev hF hN V M) T with hK₄
  have pa : ∀ g, cwG ψ (a g) = g := fun g => (hI g).2
  let K := HeckeEigenvectors.lev (cwG ψ) a pa hcomm (KOs w N) K₄
  have o₄ : IsOpen (K₄ : Set (UnitarySimilitudeGroupType B C)) := isOpen_mulCentralLevel (lev_open hF hN hVo hM) _
  have c₄ : IsCompact (K₄ : Set (UnitarySimilitudeGroupType B C)) := isCompact_mulCentralLevel (lev_cpt hF hN hVo hVc hM) (isCompact_closure_oppositeSimilitudeUnits w)
  have hc3 : ∀ {δ : UnitarySimilitudeGroupType B C}, cwG ψ δ = 1 → δ ∈ K₄ → δ ∈ K := fun {δ} h1 h2 => by
    refine HeckeEigenvectors.mem_lev.2 ⟨by rw [h1]; exact one_mem _, ?_⟩
    rw [h1, map_one, inv_one, one_mul]
    exact h2
  refine ⟨K, HeckeEigenvectors.lev_open hcw ha HeckeEigenvectors.kos_open o₄, HeckeEigenvectors.lev_cpt hcw ha HeckeEigenvectors.kos_cpt c₄, ⟨fun δ hδ => ?_, fun δ hx h1 h2 => ?_,
    fun b δ hb hz => ?_⟩, ?_⟩
  · exact ((LocalHeckeLift.mem_kos _).1 (HeckeEigenvectors.mem_lev.1 hδ).1).1
  · have e : a (cwG ψ δ) = δ := LocalHeckeLift.isLocalAtPlace_ext ψ (hI _).1 hx (hI _).2
    refine HeckeEigenvectors.mem_lev.2 ⟨(LocalHeckeLift.mem_kos _).2 ⟨h1, ?_⟩, ?_⟩
    · rw [← map_inv]; exact h2
    · rw [e, inv_mul_cancel]; exact one_mem _
  · obtain ⟨z, hz1, hz2⟩ := hz
    obtain ⟨y, e1, rfl⟩ := exists_adelicCentre_of_val_eq_tmul_one hz1
    have hy : y ∈ OppositeSimilitudeUnits C E₀ w := ⟨b, hb, by rw [e1]; exact hz2⟩
    have h1 : cwG ψ (iZ y) = 1 := by
      refine Units.ext ?_
      change ψ (pr B w (((iZ (B := B) y).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val)) = 1
      rw [hz1, localComponent_tmul, hz2, if_neg (opp_self w)]
      change ψ 1 = 1
      exact map_one ψ
    exact hc3 h1 ⟨y, subset_closure hy, by simp [one_mem]⟩
  · obtain ⟨f₁, f₂⟩ := (⟨hf, f0⟩ : f ∈ π ∧ f ≠ 0)
    refine (Submodule.ne_bot_iff _).2 ⟨ExtendedForm hF hN χ f, ⟨⟨f, hf, rfl⟩, ?_⟩, fun e => f0 (eq_zero_of_Yf_eq_zero D hf e)⟩
    refine HeckeEigenvectors.fix_lev (fun g hg => ?_) (Hk.mem_subgroupFixedVectors₂.2 fun b hb => ?_)
    · obtain ⟨u, hu, e⟩ := (hI g).1
      have e1 : a g = unitaryToSimilitude₃ u := Subtype.ext e.symm
      have e2 : splitPlaceProjection C ψ u = g := by
        have := (hI g).2
        rw [e1] at this
        exact this
      rw [e1, rt_toGU_Yf D hf, hK u ⟨hu, by rw [e2]; exact (LocalHeckeLift.mem_kos _).1 hg⟩]
    · obtain ⟨t, ht, hc⟩ := hb
      have hb' : b = ((iZ t)⁻¹ * b) * iZ t := by
        rw [mul_assoc, ← iZ_mul_comm, ← mul_assoc]; simp
      funext x
      rw [rightTranslation_apply_eq, hb', ← mul_assoc, Yf_mul_iZ_eq_char_mul D hf, chi_closure hM hW hY t ht, Units.val_one, one_mul]
      have := Hk.mem_subgroupFixedVectors₂.1 (Yf_mem_AF D hM hW hf hfix).1 _ hc
      exact congrFun this x

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter WeilDeligneTheory.F WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k E₀ : Fld} [NumberField k] [IsCMField k] [NumberField E₀]

abbrev cI (hB : Base k E₀) : E₀ →+* k := (IntermediateField.inclusion hB.le).toRingHom

theorem pow_small {x γ : ℤᵐ⁰} (h0 : x ≠ 0) (h1 : x < 1) (hγ : γ ≠ 0) : ∃ n : ℕ, 0 < n ∧ x ^ n ≤ γ := by
  have hy : 1 < x⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 h0)).2 h1
  obtain ⟨j, hj⟩ := MulArchimedean.arch γ⁻¹ hy
  refine ⟨j + 1, Nat.succ_pos _, ?_⟩
  rw [inv_pow] at hj
  have h2 : x ^ j ≤ γ := (inv_le_inv₀ (zero_lt_iff.2 hγ) (pow_pos (zero_lt_iff.2 h0) j)).1 hj
  rw [pow_succ]
  exact (mul_le_of_le_one_right' h1.le).trans h2

theorem approx0 (hB : Base k E₀) {w : Pl k} (hs : SplitE E₀ w) {v : Pl E₀} (hv : PlaceLiesOverAlong₂ (cI hB) v w) {M : ℕ} (hM : 0 < M)
    (y : 𝓞 E₀) : ∃ a : ℚ, v.valuation E₀ ((y : E₀) - (a : E₀)) ≤ v.valuation E₀ (M : E₀) := by
  obtain ⟨x₀, h1, h2, h3⟩ := hs
  obtain ⟨e, e0, he⟩ := hv.val
  set Y : 𝓞 k := RingOfIntegers.mapRingHom (cI hB) y with hYd
  have hYk : (Y : k) = cI hB (y : E₀) := rfl
  have hY : ((Y : k) : Qb) ∈ E₀ := (y : E₀).2
  have x0 : (x₀ : k) ≠ 0 := fun e => h3 (by
    have : x₀ = 0 := RingOfIntegers.ext e
    rw [this]; exact zero_mem _)
  have hv0 : w.valuation k (x₀ : k) ≠ 0 := (Valuation.ne_zero_iff _).2 x0
  have hv1 : w.valuation k (x₀ : k) < 1 := (w.valuation_lt_one_iff_mem _).2 h1
  have hγ : w.valuation k (M : k) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hM.ne')
  obtain ⟨n, n0, hn⟩ := pow_small hv0 hv1 hγ
  set A : 𝓞 k := x₀ ^ n with hA
  set Bc : 𝓞 k := AdelicSimilitudeGroup.cc x₀ ^ n with hBc
  have cmul : ∀ a b : 𝓞 k, AdelicSimilitudeGroup.cc (a * b) = AdelicSimilitudeGroup.cc a * AdelicSimilitudeGroup.cc b := fun a b =>
    map_mul (IsCMField.ringOfIntegersComplexConj k) a b
  have cpow : ∀ (a : 𝓞 k) (m : ℕ), AdelicSimilitudeGroup.cc (a ^ m) = AdelicSimilitudeGroup.cc a ^ m := fun a m =>
    map_pow (IsCMField.ringOfIntegersComplexConj k) a m
  have hcA : AdelicSimilitudeGroup.cc A = Bc := cpow _ _
  have hcB : AdelicSimilitudeGroup.cc Bc = A := by
    rw [hBc, cpow, AdelicSimilitudeGroup.cc_cc]
  have hAE : ((A : k) : Qb) ∈ E₀ := by
    have : ((A : k) : Qb) = ((x₀ : k) : Qb) ^ n := by simp [hA]
    rw [this]; exact pow_mem h2 n
  obtain ⟨hBE, ⟨mT, hmT⟩, -⟩ := AdelicSimilitudeGroup.conj_mem_and_trace_norm_int hB A hAE
  rw [hcA] at hBE hmT
  have hBY : (((Bc * Y : 𝓞 k) : k) : Qb) ∈ E₀ := by
    have : (((Bc * Y : 𝓞 k) : k) : Qb) = ((Bc : k) : Qb) * ((Y : k) : Qb) := by simp
    rw [this]; exact mul_mem hBE hY
  obtain ⟨-, ⟨mt, hmt⟩, -⟩ := AdelicSimilitudeGroup.conj_mem_and_trace_norm_int hB (Bc * Y) hBY
  have hAw : A ∈ w.asIdeal := Ideal.pow_mem_of_mem _ h1 n n0
  have hBw : Bc ∉ w.asIdeal := fun h => h3 (AdelicSimilitudeGroup.mem_cPl.2 (w.isPrime.mem_of_pow_mem _ h))
  have hTw : (mT : 𝓞 k) ∉ w.asIdeal := fun h => hBw (by
    rw [← hmT] at h
    exact (Ideal.add_mem_iff_right _ hAw).1 h)
  have hvT : w.valuation k (((mT : 𝓞 k)) : k) = 1 :=
    le_antisymm (w.valuation_le_one (K := k) _) (not_lt.1 fun e => hTw ((w.valuation_lt_one_iff_mem _).1 e))
  have mT0 : (mT : ℚ) ≠ 0 := by
    intro h
    have : mT = 0 := by exact_mod_cast h
    rw [this] at hTw
    exact hTw (by simp)
  have key : (mT : 𝓞 k) * Y - (mt : 𝓞 k) = A * (Y - AdelicSimilitudeGroup.cc Y) := by
    rw [← hmT, ← hmt, cmul, hcB]; ring
  refine ⟨(mt : ℚ) / mT, ?_⟩
  have ek : cI hB ((y : E₀) - (((mt : ℚ) / mT : ℚ) : E₀)) * ((mT : 𝓞 k) : k) = ((A * (Y - AdelicSimilitudeGroup.cc Y) : 𝓞 k) : k) := by
    rw [← key, map_sub, map_ratCast]
    have h4 : (((mT : 𝓞 k)) : k) = (mT : k) := by simp
    have h5 : (((mt : 𝓞 k)) : k) = (mt : k) := by simp
    have h6 : (mT : k) ≠ 0 := by exact_mod_cast mT0
    have e3 : (((mT : 𝓞 k) * Y - (mt : 𝓞 k) : 𝓞 k) : k) = (((mT : 𝓞 k)) : k) * (Y : k) - (((mt : 𝓞 k)) : k) := rfl
    rw [e3, ← hYk, h4, h5]
    push_cast
    field_simp
  have e4 := congrArg (w.valuation k) ek
  rw [map_mul, hvT, mul_one, he] at e4
  have hle : w.valuation k ((A * (Y - AdelicSimilitudeGroup.cc Y) : 𝓞 k) : k) ≤ w.valuation k (M : k) := by
    have e5 : ((A * (Y - AdelicSimilitudeGroup.cc Y) : 𝓞 k) : k) = (A : k) * ((Y - AdelicSimilitudeGroup.cc Y : 𝓞 k) : k) := rfl
    rw [e5, map_mul]
    refine (mul_le_of_le_one_right' (w.valuation_le_one (K := k) _)).trans ?_
    have e6 : (A : k) = (x₀ : k) ^ n := rfl
    rw [e6, map_pow]; exact hn
  rw [← e4] at hle
  have e7 : w.valuation k (M : k) = v.valuation E₀ (M : E₀) ^ e := by
    rw [← he, map_natCast (cI hB)]
  rw [e7] at hle
  exact (pow_le_pow_iff_left₀ zero_le' zero_le' e0).1 hle

theorem approx (hB : Base k E₀) {w : Pl k} (hs : SplitE E₀ w) {v : Pl E₀} (hv : PlaceLiesOverAlong₂ (cI hB) v w) {M : ℕ} (hM : 0 < M)
    {u : FinitePlaceCompletion v} (hu : Valued.v u ≤ 1) : ∃ a : ℚ, Valued.v (u - (a : FinitePlaceCompletion v)) ≤ Valued.v (M : FinitePlaceCompletion v) := by
  have hc : Valued.v (M : FinitePlaceCompletion v) ≠ 0 := valuation_natCast_ne_zero hM v
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Valued.v (M : FinitePlaceCompletion v) = exp n := ⟨log _, (exp_log hc).symm⟩
  let S : Set (FinitePlaceCompletion v) := {x | ∃ a : ℚ, Valued.v (x - (a : FinitePlaceCompletion v)) ≤ Valued.v (M : FinitePlaceCompletion v)}
  have hS : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have ho : {z : FinitePlaceCompletion v | Valued.v (z - x) ≤ exp n} ∈ 𝓝 x :=
      ((open_le v n).preimage (continuous_sub_right x)).mem_nhds (by simp)
    filter_upwards [ho] with z hz hzS
    obtain ⟨a, ha⟩ := hzS
    refine hx ⟨a, ?_⟩
    have : x - (a : FinitePlaceCompletion v) = (z - (a : FinitePlaceCompletion v)) - (z - x) := by ring
    rw [this]
    refine (Valuation.map_sub _ _ _).trans (max_le ha ?_)
    rw [hn]; exact hz
  refine int_dense hS (fun y => ?_) hu
  obtain ⟨a, ha⟩ := approx0 hB hs hv hM y
  refine ⟨a, ?_⟩
  have e1 : algebraMap E₀ (FinitePlaceCompletion v) (y : E₀) - (a : FinitePlaceCompletion v) = algebraMap E₀ (FinitePlaceCompletion v) ((y : E₀) - (a : E₀)) := by
    rw [map_sub, map_ratCast]
  have e2 : (M : FinitePlaceCompletion v) = algebraMap E₀ (FinitePlaceCompletion v) (M : E₀) := by rw [map_natCast]
  rw [e1, e2, v_alg, v_alg]
  exact ha

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter WeilDeligneTheory.F WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
section gen
variable {K : Type} [Field K] [NumberField K]

theorem int_mem' {p : ℕ} (hp : p.Prime) {u : Pl K} (hu : (p : 𝓞 K) ∈ u.asIdeal) (m : ℤ) :
    (m : 𝓞 K) ∈ u.asIdeal ↔ (p : ℤ) ∣ m := by
  constructor
  · intro h
    by_contra hd
    have hco : IsCoprime (p : ℤ) m :=
      (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp).irreducible).2 hd
    obtain ⟨a, b, hab⟩ := hco.map (Int.castRingHom (𝓞 K))
    have h1 : (1 : 𝓞 K) ∈ u.asIdeal := by
      rw [← hab]
      refine add_mem (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ h)
      simpa using hu
    exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · rintro ⟨t, rfl⟩
    push_cast
    exact Ideal.mul_mem_right _ _ (by exact_mod_cast hu)

theorem v_int' {p : ℕ} (hp : p.Prime) {w : Pl K} (hw : (p : 𝓞 K) ∈ w.asIdeal) {m : ℤ} (h : ¬ (p : ℤ) ∣ m) :
    Valued.v (m : Ew K w) = 1 := by
  have h1 : ¬ (m : 𝓞 K) ∈ w.asIdeal := fun e => h ((int_mem' hp hw m).1 e)
  have h2 := v_alg w (((m : 𝓞 K) : K))
  have h3 : algebraMap K (Ew K w) (((m : 𝓞 K) : K)) = (m : Ew K w) := by
    rw [show (((m : 𝓞 K) : K)) = (m : K) by simp, map_intCast]
  rw [h3] at h2
  rw [h2]
  refine le_antisymm (w.valuation_le_one (K := K) _) (not_lt.1 fun e => h1 ?_)
  exact (w.valuation_lt_one_iff_mem _).1 e

theorem v_p' {p : ℕ} {w : Pl K} (hw : (p : 𝓞 K) ∈ w.asIdeal) : Valued.v (p : Ew K w) < 1 := by
  have h2 := v_alg w ((((p : ℕ) : 𝓞 K) : K))
  have h3 : algebraMap K (Ew K w) ((((p : ℕ) : 𝓞 K) : K)) = (p : Ew K w) := by
    rw [show ((((p : ℕ) : 𝓞 K) : K)) = (p : K) by simp, map_natCast]
  rw [h3] at h2
  rw [h2]
  exact (w.valuation_lt_one_iff_mem _).2 hw

theorem v_form' {p : ℕ} (hp : p.Prime) {w : Pl K} (hw : (p : 𝓞 K) ∈ w.asIdeal) {e b c : ℤ} (hb : ¬ (p : ℤ) ∣ b)
    (hc : ¬ (p : ℤ) ∣ c) {a : ℚ} (h : a = (p : ℚ) ^ e * b / c) : Valued.v (a : Ew K w) = Valued.v (p : Ew K w) ^ e := by
  rw [h]
  push_cast
  rw [map_div₀, map_mul, map_zpow₀, v_int' hp hw hb, v_int' hp hw hc, mul_one, div_one]

theorem card_res {p : ℕ} (hp : p.Prime) {u : Pl K} (hu : (p : 𝓞 K) ∈ u.asIdeal)
    (hs : ∀ y : 𝓞 K, ∃ m : ℤ, y - (m : 𝓞 K) ∈ u.asIdeal) : qw u = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let g : Fin p → 𝓞 K ⧸ u.asIdeal := fun i => Ideal.Quotient.mk _ ((i.1 : ℤ) : 𝓞 K)
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      have h1 : (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : 𝓞 K) ∈ u.asIdeal := by
        have := Ideal.Quotient.eq.1 h
        push_cast
        simpa using this
      have h2 := (int_mem' hp hu _).1 h1
      have hi := i.2
      have hj := j.2
      apply Fin.ext
      obtain ⟨t, ht⟩ := h2
      have h3 : t = 0 := by
        by_contra h0
        have : (p : ℤ) ≤ |(p : ℤ) * t| := by
          rw [abs_mul, abs_of_pos hpz]
          exact le_mul_of_one_le_right hpz.le (Int.one_le_abs h0)
        rw [← ht] at this
        have : |(i.1 : ℤ) - (j.1 : ℤ)| < p := by
          rw [abs_lt]; constructor <;> omega
        omega
      rw [h3] at ht
      omega
    · intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨m, hm⟩ := hs y
      refine ⟨⟨(m % p).toNat, ?_⟩, ?_⟩
      · have := Int.emod_lt_of_pos m hpz
        have := Int.emod_nonneg m hpz.ne'
        omega
      · refine Ideal.Quotient.eq.2 ?_
        have h0 := Int.emod_nonneg m hpz.ne'
        have e1 : (((m % p).toNat : ℕ) : ℤ) = m % p := Int.toNat_of_nonneg h0
        have e2 : (m : 𝓞 K) - ((m % p : ℤ) : 𝓞 K) ∈ u.asIdeal := by
          have : (((m - m % p : ℤ)) : 𝓞 K) ∈ u.asIdeal := (int_mem' hp hu _).2 (Int.dvd_self_sub_emod)
          simpa using this
        simp only [e1]
        have : ((m % p : ℤ) : 𝓞 K) - y = -((y - (m : 𝓞 K)) + ((m : 𝓞 K) - ((m % p : ℤ) : 𝓞 K))) := by ring
        rw [this]
        exact neg_mem (add_mem hm e2)
  have := Nat.card_eq_of_bijective g hg
  rw [qw, ← this, Nat.card_eq_fintype_card, Fintype.card_fin]

end gen
variable {k E₀ : Fld} [NumberField k] [IsCMField k] [NumberField E₀]

theorem p_under (hB : Base k E₀) {w : Pl k} {v : Pl E₀} (hv : PlaceLiesOverAlong₂ (cI hB) v w) {p : ℕ}
    (hp : (p : 𝓞 k) ∈ w.asIdeal) : (p : 𝓞 E₀) ∈ v.asIdeal := by
  rw [← hv]
  change RingOfIntegers.mapRingHom (cI hB) (p : 𝓞 E₀) ∈ w.asIdeal
  rw [map_natCast]
  exact hp

theorem v_split (hB : Base k E₀) {w : Pl k} (hs : SplitE E₀ w) {v : Pl E₀} (hv : PlaceLiesOverAlong₂ (cI hB) v w) {p : ℕ}
    (hp : p.Prime) (hw : (p : 𝓞 k) ∈ w.asIdeal) : Valued.v (p : Ew E₀ v) = exp (-1 : ℤ) := by
  have hpv := p_under hB hv hw
  obtain ⟨ϖ, hϖ⟩ := HeckeEigenvectors.ex_pi (E := E₀) (w := v)
  have h1 := v_p' hpv
  have h0 : Valued.v (p : Ew E₀ v) ≠ 0 := valuation_natCast_ne_zero hp.pos v
  obtain ⟨r, hr⟩ : ∃ r : ℤ, Valued.v (p : Ew E₀ v) = exp r := ⟨log _, (exp_log h0).symm⟩
  rw [hr] at h1 ⊢
  have r0 : r < 0 := by
    have : exp r < exp (0 : ℤ) := by rwa [exp_zero]
    exact exp_lt_exp.1 this
  by_contra hne
  have r1 : r < -1 := by
    have : r ≠ -1 := fun e => hne (by rw [e])
    omega
  obtain ⟨a, ha⟩ := approx hB hs hv hp.pos (u := (ϖ : Ew E₀ v)) (by rw [hϖ]; exact exp_le_exp.2 (by omega))
  have hlt : Valued.v ((ϖ : Ew E₀ v) - (a : Ew E₀ v)) < Valued.v (ϖ : Ew E₀ v) := by
    rw [hϖ]
    refine ha.trans_lt ?_
    rw [hr]
    exact exp_lt_exp.2 r1
  have hva : Valued.v (a : Ew E₀ v) = exp (-1 : ℤ) := by
    have e1 : (a : Ew E₀ v) = (ϖ : Ew E₀ v) - ((ϖ : Ew E₀ v) - (a : Ew E₀ v)) := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_left _ hlt, hϖ]
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, map_zero] at hva
    exact exp_ne_zero hva.symm
  obtain ⟨e, b, c, hb, hc, e1⟩ := rat_form hp a0
  rw [v_form' hp hpv hb hc e1, hr, ← exp_zsmul] at hva
  have := exp_injective hva
  have h2 : r * e = -1 := by simpa [mul_comm] using this
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' h2 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

theorem qw_eq_prime_of_split (hB : Base k E₀) {w : Pl k} (hs : SplitE E₀ w) {v : Pl E₀} (hv : PlaceLiesOverAlong₂ (cI hB) v w) {p : ℕ}
    (hp : p.Prime) (hw : (p : 𝓞 k) ∈ w.asIdeal) : qw v = p := by
  have hpv := p_under hB hv hw
  refine card_res hp hpv fun y => ?_
  obtain ⟨a, ha⟩ := approx0 hB hs hv hp.pos y
  have hpl : v.valuation E₀ (p : E₀) < 1 := by
    have := (v.valuation_lt_one_iff_mem (K := E₀) (p : 𝓞 E₀)).2 hpv
    simpa using this
  have ha' := ha.trans_lt hpl
  have mem : ∀ z : 𝓞 E₀, v.valuation E₀ (z : E₀) < 1 → z ∈ v.asIdeal := fun z h => (v.valuation_lt_one_iff_mem _).1 h
  by_cases a0 : a = 0
  · refine ⟨0, ?_⟩
    rw [a0] at ha'
    simpa using mem y (by simpa using ha')
  obtain ⟨e, b, c, hb, hc, e1⟩ := rat_form hp a0
  have hco : IsCoprime (p : ℤ) c :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp).irreducible).2 hc
  have hva : v.valuation E₀ (a : E₀) ≤ 1 := by
    have e2 : (a : E₀) = (y : E₀) - ((y : E₀) - (a : E₀)) := by ring
    rw [e2]
    exact (Valuation.map_sub _ _ _).trans (max_le (v.valuation_le_one (K := E₀) y) ha'.le)
  have hvv : v.valuation E₀ (a : E₀) = Valued.v (p : Ew E₀ v) ^ e := by
    rw [← v_form' hp hpv hb hc e1, ← v_alg, map_ratCast]
  have e0 : 0 ≤ e := by
    by_contra hn
    push Not at hn
    have h1 := v_p' hpv
    have h2 := one_lt_zpow_of_neg₀ (zero_lt_iff.2 (valuation_natCast_ne_zero hp.pos v)) h1 hn
    rw [hvv] at hva
    exact absurd hva (not_le.2 h2)
  obtain ⟨f, rfl⟩ := Int.eq_ofNat_of_zero_le e0
  obtain ⟨s, t, hst⟩ := hco
  let m₀ : ℤ := (p : ℤ) ^ f * b
  have c0 : (c : ℚ) ≠ 0 := by
    intro h
    have : c = 0 := by exact_mod_cast h
    exact hc (this ▸ dvd_zero _)
  have ea : (a : E₀) * c = m₀ := by
    have : a * c = m₀ := by
      rw [e1, zpow_natCast]; simp only [m₀]; push_cast
      field_simp
    exact_mod_cast congrArg (fun q : ℚ => (q : E₀)) this
  have hm : (c : 𝓞 E₀) * y - (m₀ : 𝓞 E₀) ∈ v.asIdeal := by
    refine mem _ ?_
    have e3 : (((c : 𝓞 E₀) * y - (m₀ : 𝓞 E₀) : 𝓞 E₀) : E₀) = ((y : E₀) - (a : E₀)) * (c : E₀) := by
      have h1 : (((c : 𝓞 E₀)) : E₀) = (c : E₀) := by simp
      have h2 : (((m₀ : 𝓞 E₀)) : E₀) = (m₀ : E₀) := by simp
      have h3 : (((c : 𝓞 E₀) * y - (m₀ : 𝓞 E₀) : 𝓞 E₀) : E₀) = ((c : 𝓞 E₀) : E₀) * (y : E₀) - ((m₀ : 𝓞 E₀) : E₀) := rfl
      rw [h3, h1, h2, sub_mul, ea]
      ring
    rw [e3, map_mul]
    refine (mul_le_of_le_one_right' ?_).trans_lt ha'
    have := v.valuation_le_one (K := E₀) (c : 𝓞 E₀)
    simpa using this
  refine ⟨t * m₀, ?_⟩
  have e4 : y - ((t * m₀ : ℤ) : 𝓞 E₀) = (s : 𝓞 E₀) * (p : 𝓞 E₀) * y + (t : 𝓞 E₀) * ((c : 𝓞 E₀) * y - (m₀ : 𝓞 E₀)) := by
    have : ((s : 𝓞 E₀) * (p : 𝓞 E₀) + (t : 𝓞 E₀) * (c : 𝓞 E₀)) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 E₀) hst
    push_cast
    linear_combination (-y) * this
  rw [e4]
  exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hpv)) (Ideal.mul_mem_left _ _ hm)

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter WeilDeligneTheory.F WeilDeligneTheory.A WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k E₀ : Fld} [NumberField k] [IsCMField k] [NumberField E₀] {C : AdConj k}

def phi (hB : Base k E₀) : Ad E₀ →+* Ad k := letI := (cI hB).toAlgebra; UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ E₀ k

theorem phi_at (hB : Base k E₀) {v : Pl E₀} {u : Pl k} {f : FinitePlaceCompletion v →+* FinitePlaceCompletion u} (hf : Ex (cI hB) f) (h : PlaceLiesOverAlong₂ (cI hB) v u)
    (x : Ad E₀) : phi hB x u = f (x v) := by
  let _ := (cI hB).toAlgebra
  exact UnitaryTraceComparison.CMClassFieldTheory.Ph_apply_place hf h x

theorem phi_alg (hB : Base k E₀) (e : E₀) : phi hB (algebraMap E₀ (Ad E₀) e) = algebraMap k (Ad k) (cI hB e) := by
  refine FiniteAdeleRing.ext _ fun u => ?_
  obtain ⟨f, hf⟩ := (liesOver_placeBelow₂ (cI hB) u).ex
  rw [phi_at hB hf (liesOver_placeBelow₂ _ u)]
  exact hf.2 e

theorem adeleMap_mem_integralMultiples (hB : Base k E₀) {M : ℕ} {x : Ad E₀} (hx : x ∈ IntegralMultiples E₀ M) : phi hB x ∈ IntegralMultiples k M := fun u => by
  obtain ⟨f, hf⟩ := (liesOver_placeBelow₂ (cI hB) u).ex
  obtain ⟨e, -, he⟩ := hf.val (liesOver_placeBelow₂ _ u)
  rw [phi_at hB hf (liesOver_placeBelow₂ _ u), he]
  have : (M : Ew k u) = f (M : Ew E₀ (und (cI hB) u)) := (map_natCast f M).symm
  rw [this, he]
  exact pow_le_pow_left' (hx _) e

theorem phi_cont (hB : Base k E₀) : Continuous (phi hB) := by
  refine continuous_of_continuousAt_zero (phi hB).toAddMonoidHom ?_
  intro U hU
  have h0 : (phi hB).toAddMonoidHom 0 = 0 := map_zero _
  rw [h0] at hU
  obtain ⟨M, hM, hs⟩ := nb0 hU
  refine Filter.mem_map.2 (mem_of_superset ((isOpen_OM hM).mem_nhds zero_mem_OM) fun x hx => hs (adeleMap_mem_integralMultiples hB hx))

theorem exists_rat_complexConj_mul_self (hB : Base k E₀) (e : E₀) : ∃ r : ℚ, IsCMField.complexConj k (cI hB e) * cI hB e = algebraMap ℚ k r := by
  obtain ⟨d, δ, d0, h2, hδ, hr, δk, hδk, hc⟩ := AdelicSimilitudeGroup.conj_delta hB
  obtain ⟨α, β, e1⟩ := hr _ e.2
  have ey : cI hB e = (α : k) + (β : k) * δk := Subtype.ext (by
    change (e : Qb) = _
    rw [e1]; simp [hδk])
  refine ⟨α ^ 2 + d * β ^ 2, ?_⟩
  rw [ey, map_add, map_mul, map_ratCast, map_ratCast, hc]
  have h3 : δk ^ 2 = -(d : k) := Subtype.ext (by simpa [hδk] using h2)
  rw [eq_ratCast (algebraMap ℚ k)]
  push_cast
  linear_combination (-(β : k) ^ 2) * h3

theorem conj_mul_adeleMap_mem_rationalFiniteAdeles (hB : Base k E₀) (x : Ad E₀) : C.c (phi hB x) * phi hB x ∈ RationalFiniteAdeles k := by
  refine DenseRange.induction_on (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := E₀)) x
    (isClosed_rationalFiniteAdeles.preimage ((cont_c C |>.comp (phi_cont hB)).mul (phi_cont hB))) fun e => ?_
  obtain ⟨r, hr⟩ := exists_rat_complexConj_mul_self hB e
  change C.c (phi hB (algebraMap E₀ (Ad E₀) e)) * phi hB (algebraMap E₀ (Ad E₀) e) ∈ RationalFiniteAdeles k
  rw [phi_alg, C.ext, ← map_mul, hr]
  exact subset_closure ⟨r, rfl⟩

variable (C) in
def ConjIdeleMap (hB : Base k E₀) : (Ad E₀)ˣ →* (Ad k)ˣ := C.u.comp (Units.map (phi hB).toMonoidHom)

theorem Gm_val (hB : Base k E₀) (a : (Ad E₀)ˣ) : ((ConjIdeleMap C hB a : (Ad k)ˣ) : Ad k) = C.c (phi hB a) := rfl

theorem conjIdeleMap_mem_adelicCentre (hB : Base k E₀) (a : (Ad E₀)ˣ) : ConjIdeleMap C hB a ∈ AdelicCentre₂ C := by
  have key : ∀ b : (Ad E₀)ˣ, ((ConjIdeleMap C hB b * C.u (ConjIdeleMap C hB b) : (Ad k)ˣ) : Ad k) ∈ RationalFiniteAdeles k := fun b => by
    have e : ((ConjIdeleMap C hB b * C.u (ConjIdeleMap C hB b) : (Ad k)ˣ) : Ad k) = C.c (phi hB b) * phi hB b := by
      change C.c (phi hB b) * C.c (C.c (phi hB b)) = _
      rw [C.invol]
    rw [e]; exact conj_mul_adeleMap_mem_rationalFiniteAdeles hB _
  obtain ⟨ν, hν⟩ := unit_sub (RationalFiniteAdeles k) (ConjIdeleMap C hB a * C.u (ConjIdeleMap C hB a)) (key a) (by
    have := key a⁻¹
    rwa [map_inv, map_inv, ← mul_inv] at this)
  exact ⟨ν, hν.symm⟩

variable (C) in
def IdeleToCentre (hB : Base k E₀) : (Ad E₀)ˣ →* AdelicCentre₂ C := (ConjIdeleMap C hB).codRestrict (AdelicCentre₂ C) (conjIdeleMap_mem_adelicCentre hB)

theorem coe_ZG (hB : Base k E₀) (a : (Ad E₀)ˣ) : (IdeleToCentre C hB a).1 = ConjIdeleMap C hB a := rfl

theorem Gm_at (hB : Base k E₀) (a : (Ad E₀)ˣ) (u : Pl k) :
    ((ConjIdeleMap C hB a : (Ad k)ˣ) : Ad k) u = DefiniteUnitaryGroup.cw C (cPl_cPl u) (phi hB a (conjPlace k u)) := by
  rw [Gm_val, c_apply C (cPl_cPl u)]

theorem in_E₀ (hB : Base k E₀) {z : 𝓞 k} (h : ((z : k) : Qb) ∈ E₀) : ∃ t : 𝓞 E₀, RingOfIntegers.mapRingHom (cI hB) t = z := by
  let x : E₀ := ⟨_, h⟩
  have h1 : IsIntegral ℤ x := by
    have hz : IsIntegral ℤ (cI hB x) := z.2
    exact (isIntegral_algHom_iff ((IntermediateField.inclusion hB.le).restrictScalars ℤ)
      (cI hB).injective).1 hz
  exact ⟨⟨x, h1⟩, RingOfIntegers.ext rfl⟩

theorem opp_iff (hB : Base k E₀) {w : Pl k} (hs : SplitE E₀ w) {v : Pl E₀} (hv : PlaceLiesOverAlong₂ (cI hB) v w) (u : Pl k) :
    Opp E₀ w u ↔ PlaceLiesOverAlong₂ (cI hB) v (conjPlace k u) := by
  constructor
  · rintro ⟨⟨p, hp, hpw, hpu⟩, x, hx, hxE, hxu⟩
    have key : ∀ z ∈ w.asIdeal, ((z : k) : Qb) ∈ E₀ → z * AdelicSimilitudeGroup.cc z ∈ u.asIdeal := fun z hz hzE => by
      obtain ⟨-, -, m, hm⟩ := AdelicSimilitudeGroup.conj_mem_and_trace_norm_int hB z hzE
      rw [hm]
      refine (AdelicSimilitudeGroup.int_mem_iff hp hpu m).2 ((AdelicSimilitudeGroup.int_mem_iff hp hpw m).1 ?_)
      rw [← hm]
      exact Ideal.mul_mem_right _ _ hz
    have hcx : AdelicSimilitudeGroup.cc x ∈ u.asIdeal := (u.isPrime.mem_or_mem (key x hx hxE)).resolve_left hxu
    have hle : v.asIdeal ≤ (conjPlace k u).asIdeal.comap (RingOfIntegers.mapRingHom (cI hB)) := fun y hy => by
      set Y := RingOfIntegers.mapRingHom (cI hB) y with hYd
      have hYw : Y ∈ w.asIdeal := by
        rw [← hv] at hy
        exact hy
      have hYE : ((Y : k) : Qb) ∈ E₀ := (y : E₀).2
      change Y ∈ (conjPlace k u).asIdeal
      refine AdelicSimilitudeGroup.mem_cPl.2 ?_
      rcases u.isPrime.mem_or_mem (key Y hYw hYE) with h | h
      · have hxy : ((((x + Y : 𝓞 k)) : k) : Qb) ∈ E₀ := add_mem hxE hYE
        have h1 := (u.isPrime.mem_or_mem (key (x + Y) (add_mem hx hYw) hxy)).resolve_left fun e =>
          hxu ((Ideal.add_mem_iff_left _ h).1 e)
        have e2 : AdelicSimilitudeGroup.cc (x + Y) = AdelicSimilitudeGroup.cc x + AdelicSimilitudeGroup.cc Y := map_add (IsCMField.ringOfIntegersComplexConj k) x Y
        rw [e2] at h1
        exact (Ideal.add_mem_iff_right _ hcx).1 h1
      · exact h
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    exact (hmax.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) hle).symm
  · intro h
    obtain ⟨x₀, h1, h2, h3⟩ := hs
    obtain ⟨p, hp, hpw⟩ := AdelicSimilitudeGroup.ex_prime w
    have hpv := p_under hB hv hpw
    have hpu : (p : 𝓞 k) ∈ u.asIdeal := by
      rw [← h] at hpv
      have h4 : (RingOfIntegers.mapRingHom (cI hB) (p : 𝓞 E₀)) ∈ (conjPlace k u).asIdeal := hpv
      rw [map_natCast] at h4
      have h5 := AdelicSimilitudeGroup.mem_cPl.1 h4
      have e : AdelicSimilitudeGroup.cc (p : 𝓞 k) = (p : 𝓞 k) := map_natCast (IsCMField.ringOfIntegersComplexConj k) p
      rwa [e] at h5
    refine ⟨⟨p, hp, hpw, hpu⟩, x₀, h1, h2, fun hu => h3 ?_⟩
    obtain ⟨hE, -, -⟩ := AdelicSimilitudeGroup.conj_mem_and_trace_norm_int hB x₀ h2
    obtain ⟨t, ht⟩ := in_E₀ hB hE
    have h4 : AdelicSimilitudeGroup.cc x₀ ∈ (conjPlace k u).asIdeal := AdelicSimilitudeGroup.mem_cPl.2 (by rwa [AdelicSimilitudeGroup.cc_cc])
    have h5 : t ∈ v.asIdeal := by
      rw [← h]
      change RingOfIntegers.mapRingHom (cI hB) t ∈ (conjPlace k u).asIdeal
      rw [ht]; exact h4
    rw [← hv] at h5
    have h6 : RingOfIntegers.mapRingHom (cI hB) t ∈ w.asIdeal := h5
    rw [ht] at h6
    exact AdelicSimilitudeGroup.mem_cPl.2 h6

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.L WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k E₀ : Fld} [NumberField k] [IsCMField k] [NumberField E₀] {C : AdConj k}

theorem mem_over (hB : Base k E₀) {w : Pl k} {v : Pl E₀} (hv : PlaceLiesOverAlong₂ (cI hB) v w) : w ∈ placesOver₅ hB.le v :=
  (mem_plOver hB.le v).2 hv

theorem exists_qw_eq_pow_and_od_nW (hB : Base k E₀) {w : Pl k} {v : Pl E₀} (hv : PlaceLiesOverAlong₂ (cI hB) v w) :
    ∃ f : ℕ, 0 < f ∧ qw w = qw v ^ f ∧ ∀ b, od (ClassFieldsTheory.B.localNormAtPlace hB.le v w b) = f * od b := by
  have hw := mem_over hB hv
  let x := mvP (ptV E₀ v) _ (ptV k w).max (ClassFieldsTheory.B.over_of hw)
  have l : x.IsLocalExtension (ptV k w) := ⟨hB.le, rfl⟩
  obtain ⟨-, f, f0, hf, -⟩ := weil.sub _ _ l
  refine ⟨f, f0, ?_, fun b => WeilDeligneTheory.L.ord_localNorm l f0 (hf.trans rfl) (ClassFieldsTheory.B.coe_localUnitNorm hw b)⟩
  have e1 : (ptV k w).q = qw w := by
    change Nat.card (𝓞 k ⧸ (ptV k w).P.under (𝓞 k)) = _
    rw [show (ptV k w).P.under (𝓞 k) = w.asIdeal from (ptV k w).ov]; rfl
  have e2 : x.q = qw v := by
    change Nat.card (𝓞 E₀ ⧸ (ptV k w).P.under (𝓞 E₀)) = _
    rw [ClassFieldsTheory.B.over_of hw]; rfl
  rw [← e1, ← e2]; exact hf

variable {w : Pl k} {v : Pl E₀}

theorem G_opp (hB : Base k E₀) (hs : SplitE E₀ w) (hv : PlaceLiesOverAlong₂ (cI hB) v w) (x : (FinitePlaceCompletion v)ˣ) {u : Pl k} (ho : Opp E₀ w u)
    {f : FinitePlaceCompletion v →+* FinitePlaceCompletion (conjPlace k u)} (hf : Ex (cI hB) f) :
    ((ConjIdeleMap C hB (atI v x).2 : (Ad k)ˣ) : Ad k) u = DefiniteUnitaryGroup.cw C (cPl_cPl u) (f x) := by
  rw [Gm_at, phi_at hB hf ((opp_iff hB hs hv u).1 ho)]
  congr 2
  exact (isLocalIdeleAtFinitePlace_localIdele v x).2.1

theorem component_eq_one_of_not_opposite (hB : Base k E₀) (hs : SplitE E₀ w) (hv : PlaceLiesOverAlong₂ (cI hB) v w) (x : (FinitePlaceCompletion v)ˣ) {u : Pl k} (ho : ¬ Opp E₀ w u) :
    ((ConjIdeleMap C hB (atI v x).2 : (Ad k)ˣ) : Ad k) u = 1 := by
  obtain ⟨f, hf⟩ := (liesOver_placeBelow₂ (cI hB) (conjPlace k u)).ex
  rw [Gm_at, phi_at hB hf (liesOver_placeBelow₂ _ _)]
  have hne : und (cI hB) (conjPlace k u) ≠ v := fun e =>
    ho ((opp_iff hB hs hv u).2 (e ▸ liesOver_placeBelow₂ _ _))
  rw [show ((atI v x).2 : Ad E₀) (und (cI hB) (conjPlace k u)) = 1 from (isLocalIdeleAtFinitePlace_localIdele v x).2.2 _ hne, map_one, map_one]

def rU (v : Pl E₀) (a : ℚ) (ha : a ≠ 0) : (FinitePlaceCompletion v)ˣ := Units.mk0 (a : FinitePlaceCompletion v) (Rat.cast_ne_zero.2 ha)

theorem G_rat (hB : Base k E₀) (hs : SplitE E₀ w) (hv : PlaceLiesOverAlong₂ (cI hB) v w) {a : ℚ} (ha : a ≠ 0) (u : Pl k) :
    ((ConjIdeleMap C hB (atI v (rU v a ha)).2 : (Ad k)ˣ) : Ad k) u = if Opp E₀ w u then (a : Ew k u) else 1 := by
  split_ifs with ho
  · obtain ⟨f, hf⟩ := ((opp_iff hB hs hv u).1 ho).ex
    rw [G_opp hB hs hv _ ho hf]
    change DefiniteUnitaryGroup.cw C (cPl_cPl u) (f (a : FinitePlaceCompletion v)) = _
    rw [map_ratCast, map_ratCast]
  · exact component_eq_one_of_not_opposite hB hs hv _ ho

theorem conjIdeleMap_sub_one_mem_integralMultiples (hB : Base k E₀) (hs : SplitE E₀ w) (hv : PlaceLiesOverAlong₂ (cI hB) v w) {M : ℕ} {x : (FinitePlaceCompletion v)ˣ}
    (h : Valued.v ((x : FinitePlaceCompletion v) - 1) ≤ Valued.v (M : FinitePlaceCompletion v)) : ((ConjIdeleMap C hB (atI v x).2 : (Ad k)ˣ) : Ad k) - 1 ∈ IntegralMultiples k M := by
  intro u
  rw [ad_sub]
  by_cases ho : Opp E₀ w u
  · obtain ⟨f, hf⟩ := ((opp_iff hB hs hv u).1 ho).ex
    obtain ⟨e, -, he⟩ := hf.val ((opp_iff hB hs hv u).1 ho)
    rw [G_opp hB hs hv _ ho hf]
    have e1 : DefiniteUnitaryGroup.cw C (cPl_cPl u) (f x) - (1 : Ad k) u = DefiniteUnitaryGroup.cw C (cPl_cPl u) (f ((x : FinitePlaceCompletion v) - 1)) := by
      rw [map_sub, map_sub, map_one, map_one]; rfl
    rw [e1, valuation_localConj, he]
    have e2 : (M : Ew k u) = DefiniteUnitaryGroup.cw C (cPl_cPl u) (f (M : FinitePlaceCompletion v)) := by rw [map_natCast, map_natCast]
    rw [e2, valuation_localConj, he]
    exact pow_le_pow_left' h e
  · rw [component_eq_one_of_not_opposite hB hs hv _ ho]
    have : (1 : Ew k u) - (1 : Ad k) u = 0 := sub_self _
    rw [this, map_zero]
    exact zero_le

theorem conjIdeleMap_mem_congruenceIdeles (hB : Base k E₀) (hs : SplitE E₀ w) (hv : PlaceLiesOverAlong₂ (cI hB) v w) {M : ℕ} {x : (FinitePlaceCompletion v)ˣ}
    (h : Valued.v ((x : FinitePlaceCompletion v) - 1) ≤ Valued.v (M : FinitePlaceCompletion v))
    (h' : Valued.v (((x⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1) ≤ Valued.v (M : FinitePlaceCompletion v)) : ConjIdeleMap C hB (atI v x).2 ∈ WM k M := by
  refine ⟨conjIdeleMap_sub_one_mem_integralMultiples hB hs hv h, ?_⟩
  have e : (ConjIdeleMap C hB (atI v x).2)⁻¹ = ConjIdeleMap C hB (atI v x⁻¹).2 := by
    rw [map_inv (atI v), Prod.snd_inv, map_inv]
  rw [e]
  exact conjIdeleMap_sub_one_mem_integralMultiples hB hs hv h'

theorem chi_unit (hB : Base k E₀) (hs : SplitE E₀ w) (hv : PlaceLiesOverAlong₂ (cI hB) v w) {χ : AdelicCentre₂ C →* ℂˣ} {M : ℕ} (hM : 0 < M)
    (hW : ∀ z : AdelicCentre₂ C, z.1 ∈ WM k M → χ z = 1) (hY : ∀ y ∈ OppositeSimilitudeUnits C E₀ w, χ y = 1) {x : (FinitePlaceCompletion v)ˣ} (hx : x ∈ CompletionUnits v) :
    χ (IdeleToCentre C hB (atI v x).2) = 1 := by
  obtain ⟨p, hp, hpw⟩ := AdelicSimilitudeGroup.ex_prime w
  have hpv := p_under hB hv hpw
  have hv1 := mem_completionUnits_iff_valued.1 hx
  obtain ⟨a, ha⟩ := approx hB hs hv (Nat.mul_pos hM hp.pos) (u := (x : FinitePlaceCompletion v)) hv1.le
  have hle : Valued.v ((x : FinitePlaceCompletion v) - (a : FinitePlaceCompletion v)) ≤ Valued.v (M : FinitePlaceCompletion v) := by
    refine ha.trans ?_
    push_cast
    rw [map_mul]
    exact mul_le_of_le_one_right' (v_nat v p)
  have hlt : Valued.v ((x : FinitePlaceCompletion v) - (a : FinitePlaceCompletion v)) < 1 := by
    refine ha.trans_lt ?_
    push_cast
    rw [map_mul]
    exact (mul_le_of_le_one_left' (v_nat v M)).trans_lt (v_p' hpv)
  have hva : Valued.v (a : FinitePlaceCompletion v) = 1 := by
    have e1 : (a : FinitePlaceCompletion v) = (x : FinitePlaceCompletion v) - ((x : FinitePlaceCompletion v) - (a : FinitePlaceCompletion v)) := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_left _ (by rwa [hv1]), hv1]
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, map_zero] at hva
    exact zero_ne_one hva
  set ta := rU v a a0 with hta
  set x' := x * ta⁻¹ with hx'
  have hta' : (ta : FinitePlaceCompletion v) = a := rfl
  have vta : Valued.v (ta : FinitePlaceCompletion v) = 1 := hva
  have e0 : x = ta * x' := by rw [hx', mul_comm x, mul_inv_cancel_left]
  have h1 : Valued.v ((x' : FinitePlaceCompletion v) - 1) ≤ Valued.v (M : FinitePlaceCompletion v) := by
    have : (x' : FinitePlaceCompletion v) - 1 = ((x : FinitePlaceCompletion v) - (a : FinitePlaceCompletion v)) * ((ta⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) := by
      have e : ((ta⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) * (a : FinitePlaceCompletion v) = 1 := by rw [← hta']; exact Units.inv_mul ta
      rw [hx', Units.val_mul]
      linear_combination e
    rw [this, map_mul, Units.val_inv_eq_inv_val, map_inv₀, vta, inv_one, mul_one]
    exact hle
  have h2 : Valued.v (((x'⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1) ≤ Valued.v (M : FinitePlaceCompletion v) := by
    have : ((x'⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1 = -(((x : FinitePlaceCompletion v) - (a : FinitePlaceCompletion v)) * ((x⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v)) := by
      have : x'⁻¹ = ta * x⁻¹ := by rw [hx']; group
      have e : (x : FinitePlaceCompletion v) * ((x⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) = 1 := Units.mul_inv x
      rw [this, Units.val_mul, hta']
      linear_combination e
    rw [this, Valuation.map_neg, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hv1, inv_one, mul_one]
    exact hle
  have hwa : Valued.v (a : Ew k w) = 1 := by
    obtain ⟨f, hf⟩ := hv.ex
    obtain ⟨e, -, he⟩ := hf.val hv
    have := he (a : FinitePlaceCompletion v)
    rw [map_ratCast, hva, one_pow] at this
    exact this
  have hyy : IdeleToCentre C hB (atI v ta).2 ∈ OppositeSimilitudeUnits C E₀ w := ⟨a, hwa, G_rat hB hs hv a0⟩
  have hww : (IdeleToCentre C hB (atI v x').2).1 ∈ WM k M := conjIdeleMap_mem_congruenceIdeles hB hs hv h1 h2
  rw [e0, map_mul, Prod.snd_mul, map_mul, map_mul, hY _ hyy, hW _ hww, one_mul]

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.L WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k E₀ : Fld} [NumberField k] [IsCMField k] [NumberField E₀] {C : AdConj k} {w : Pl k}

def om (hB : Base k E₀) (χ : AdelicCentre₂ C →* ℂˣ) : IdeleGroup₄ k →* ℂˣ :=
  (((χ.comp (IdeleToCentre C hB)).comp (MonoidHom.snd _ _)).comp (ClassFieldsTheory.B.nI hB.le))⁻¹

theorem ideleCharacter_apply (hB : Base k E₀) (χ : AdelicCentre₂ C →* ℂˣ) (y : IdeleGroup₄ k) :
    om hB χ y = (χ (IdeleToCentre C hB (ClassFieldsTheory.B.nI hB.le y).2))⁻¹ := rfl

theorem Hk_om (hB : Base k E₀) {χ : AdelicCentre₂ C →* ℂˣ} {M : ℕ} (hM : 0 < M) (hW : ∀ z : AdelicCentre₂ C, z.1 ∈ WM k M → χ z = 1)
    (hq : ∀ z ∈ RationalCentre C, χ z = 1) : ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ (om hB χ) := by
  refine ⟨?_, fun u => ?_⟩
  · have hc : Continuous fun y : IdeleGroup₄ k => ConjIdeleMap C hB (ClassFieldsTheory.B.nI hB.le y).2 :=
      continuous_conj_ideles.comp ((Continuous.units_map _ (phi_cont hB)).comp (continuous_snd.comp ClassFieldsTheory.B.continuous_ideleNormMap))
    have ho : IsOpen ((fun y : IdeleGroup₄ k => ConjIdeleMap C hB (ClassFieldsTheory.B.nI hB.le y).2) ⁻¹' (WM k M : Set (Ad k)ˣ)) :=
      (isOpen_WM hM).preimage hc
    have h1 : (1 : IdeleGroup₄ k) ∈ (fun y : IdeleGroup₄ k => ConjIdeleMap C hB (ClassFieldsTheory.B.nI hB.le y).2) ⁻¹' (WM k M : Set (Ad k)ˣ) := by
      change ConjIdeleMap C hB (ClassFieldsTheory.B.nI hB.le 1).2 ∈ WM k M
      rw [map_one, Prod.snd_one, map_one]
      exact one_mem _
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (ho.mem_nhds h1) fun y hy => ?_)
    change om hB χ y = 1
    have hy' : (IdeleToCentre C hB (ClassFieldsTheory.B.nI hB.le y).2).1 ∈ WM k M := hy
    rw [ideleCharacter_apply, hW _ hy', inv_one]
  · letI := (cI hB).toAlgebra
    let a : E₀ˣ := Units.map (Algebra.norm E₀ : k →* E₀) u
    have hC := (ClassFieldsTheory.B.isN hB.le).2.1 u a rfl
    have h1 : (ClassFieldsTheory.B.nI hB.le (principalIdele₄ k u)).2 = (principalIdele₄ E₀ a).2 := by
      have := hC.1
      rw [Prod.snd_mul, Prod.snd_inv] at this
      exact mul_inv_eq_one.1 this
    rw [ideleCharacter_apply, h1, hq _ ?_, inv_one]
    refine mem_rationalCentre.2 ⟨Units.map (IsCMField.complexConj k : k →* k) (Units.map (cI hB).toMonoidHom a), Units.ext ?_⟩
    change algebraMap k (Ad k) (IsCMField.complexConj k (cI hB a)) = C.c (phi hB (algebraMap E₀ (Ad E₀) a))
    rw [phi_alg, C.ext]

theorem ideleCharacter_pow_eq_one (hB : Base k E₀) {χ : AdelicCentre₂ C →* ℂˣ} {m : ℕ} (h : ∀ z, χ z ^ m = 1) (y : IdeleGroup₄ k) : om hB χ y ^ m = 1 := by
  rw [ideleCharacter_apply, inv_pow, h, inv_one]

theorem UnrAt_om (hB : Base k E₀) (hs : SplitE E₀ w) {χ : AdelicCentre₂ C →* ℂˣ} {M : ℕ} (hM : 0 < M)
    (hW : ∀ z : AdelicCentre₂ C, z.1 ∈ WM k M → χ z = 1) (hY : ∀ y ∈ OppositeSimilitudeUnits C E₀ w, χ y = 1) : ClassFieldsTheory.UnrAt (om hB χ) w := by
  intro u hu
  have hv := liesOver_placeBelow₂ (cI hB) w
  rw [ideleCharacter_apply, ClassFieldsTheory.B.ideleNormMap_localIdele (mem_over hB hv), chi_unit hB hs hv hM hW hY (ClassFieldsTheory.B.localUnitNorm_mem_integerUnits hu), inv_one]

theorem ideleCharacter_uniformizer (hB : Base k E₀) (hs : SplitE E₀ w) {χ : AdelicCentre₂ C →* ℂˣ} {M : ℕ} (hM : 0 < M)
    (hW : ∀ z : AdelicCentre₂ C, z.1 ∈ WM k M → χ z = 1) (hY : ∀ y ∈ OppositeSimilitudeUnits C E₀ w, χ y = 1) {y₀ : AdelicCentre₂ C}
    (hy₀ : ∀ u, ((y₀.1 : (Ad k)ˣ) : Ad k) u = if Opp E₀ w u then ((((qw w : ℚ))⁻¹ : ℚ) : Ew k u) else 1)
    {b : (FinitePlaceCompletion w)ˣ} (hb : od b = 1) : χ y₀ = om hB χ (atI w b) := by
  have hv := liesOver_placeBelow₂ (cI hB) w
  set v := und (cI hB) w with hvd
  obtain ⟨p, hp, hpw⟩ := AdelicSimilitudeGroup.ex_prime w
  obtain ⟨f, f0, hqw, hod⟩ := exists_qw_eq_pow_and_od_nW hB hv
  rw [qw_eq_prime_of_split hB hs hv hp hpw] at hqw
  set x := ClassFieldsTheory.B.localNormAtPlace hB.le v w b with hx
  have hodx : od x = f := by rw [hx, hod, hb, mul_one]
  have q0 : ((qw w : ℕ) : ℚ) ≠ 0 := by
    rw [hqw]
    exact_mod_cast pow_ne_zero _ hp.ne_zero
  set rq := rU v ((qw w : ℕ) : ℚ) q0 with hrq
  have hodq : od rq = f := by
    refine completion_ord_eq_iff.2 ?_
    have e1 : ((rq : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) = (p : FinitePlaceCompletion v) ^ f := by
      change ((((qw w : ℕ) : ℚ)) : FinitePlaceCompletion v) = _
      rw [hqw]; push_cast; rfl
    rw [e1, map_pow, v_split hB hs hv hp hpw, ← zpow_natCast, ← exp_zsmul]
    simp
  set x' := x * rq⁻¹ with hx'
  have e0 : x = rq * x' := by rw [hx', mul_comm x, mul_inv_cancel_left]
  have hx'U : x' ∈ CompletionUnits v := by
    refine mem_completionUnits_iff_ord.2 ?_
    have := completion_ord_mul rq x'
    rw [← e0, hodx, hodq] at this
    omega
  have h1 := chi_unit hB hs hv hM hW hY hx'U
  have hprod : IdeleToCentre C hB (atI v rq).2 * y₀ = 1 := by
    refine Subtype.ext (Units.ext (FiniteAdeleRing.ext _ fun u => ?_))
    change ((ConjIdeleMap C hB (atI v rq).2 : (Ad k)ˣ) : Ad k) u * ((y₀.1 : (Ad k)ˣ) : Ad k) u = 1
    rw [G_rat hB hs hv q0, hy₀]
    split_ifs
    · rw [Rat.cast_inv, mul_inv_cancel₀]
      exact Rat.cast_ne_zero.2 q0
    · exact one_mul _
  have h2 : χ (IdeleToCentre C hB (atI v rq).2) * χ y₀ = 1 := by rw [← map_mul, hprod, map_one]
  rw [ideleCharacter_apply, ClassFieldsTheory.B.ideleNormMap_localIdele (mem_over hB hv), ← hx, e0, map_mul, Prod.snd_mul, map_mul, map_mul, h1, mul_one]
  exact eq_inv_of_mul_eq_one_right h2

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ}

theorem conj_unit {c : ℂˣ} {m : ℕ} (hm : 0 < m) (h : c ^ m = 1) : (starRingEnd ℂ) (c : ℂ) = ((c⁻¹ : ℂˣ) : ℂ) := by
  have h1 : (c : ℂ) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  have h2 : ‖(c : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 hm.ne'
  have h3 : (starRingEnd ℂ) (c : ℂ) * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]; simp
  rw [Units.val_inv_eq_inv_val]
  exact eq_inv_of_mul_eq_one_left h3

theorem continuous_normOneInclusion : Continuous (iU : U1 C → FiniteAdelicUnitaryGroup₄ B C) :=
  Continuous.subtype_mk (continuous_subtype_val.comp (continuous_centreInclusion.comp (Continuous.subtype_mk continuous_subtype_val _))) _

theorem exists_M {lam : U1 C →* ℂˣ} {V₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)} (hVo : IsOpen (V₀ : Set (FiniteAdelicUnitaryGroup₄ B C)))
    (hV : ∀ z, iU z ∈ V₀ → lam z = 1) : ∃ M, 0 < M ∧ ∀ z : U1 C, z.1 ∈ WM k M → lam z = 1 := by
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 (hVo.preimage (continuous_normOneInclusion (B := B) (C := C)))
  have h1 : (1 : (Ad k)ˣ) ∈ O := by
    have : (1 : U1 C) ∈ Subtype.val ⁻¹' O := by
      rw [e]
      change iU (1 : U1 C) ∈ V₀
      rw [map_one]
      exact one_mem _
    exact this
  obtain ⟨M, hM, hs⟩ := nb1 (hO.mem_nhds h1)
  refine ⟨M, hM, fun z hz => hV z ?_⟩
  have : z ∈ Subtype.val ⁻¹' O := hs hz
  rw [e] at this
  exact this

end Ex

open Ex in
theorem eExt (hS : StSoft) : ExtensionToSimilitudeGroup := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S π hH hc hm hg w₀ ψ₀ H₀ hs _ hp
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN := hH.odd
  have hB := hH.base
  have hF : ReducedNormProperties N k B := reducedNormStatement_holds N k B hn hH.dat.central hH.dat.dim
  have fdE : FiniteDimensional ℚ E₀ := FiniteDimensional.of_injective
    (IntermediateField.inclusion hB.le).toLinearMap (IntermediateField.inclusion hB.le).injective
  haveI : NumberField E₀ := { to_finiteDimensional := fdE }
  obtain ⟨-, -, hsplit, -, hK⟩ := hS k E₀ B N C S hH
  obtain ⟨a, hI, ha, hcw, hcomm⟩ := hsplit w₀ ψ₀ (HeckeEigenvectors.split_ne hs)
  obtain ⟨lam, hl1, hl2, ⟨V₀, hVo, hVc, hVl⟩, m, hm0, hlm⟩ := exists_lam hc
  obtain ⟨M, hM, hW⟩ := exists_M hVo hVl
  have hKo := lev_open hF hN hVo hM
  have hKc := lev_cpt hF hN hVo hVc hM
  obtain ⟨X, hX⟩ := (hK _ hKo hKc).1
  obtain ⟨χ, h1, h2, h3, h4, m', hm', h5⟩ := exists_chi hF hN hB hl2 hW w₀ hm0 hlm
    (fun b hb => (mem_lev.1 hb).2) hX
  have D : Dat hF hN π χ lam := ⟨hc, hl1, h1, fun u => conj_unit hm0 (hlm u), h2⟩
  obtain ⟨f, hf, f0, hKw, -⟩ := hp
  refine ⟨ExtendedFormSpace hF hN π χ, om hB χ, ConstU_Pm D hM h3, IsExt_Pm D, MultU_Pm D hm hVo hVc, regular_of_isExtension (IsExt_Pm D) hg,
    Hk_om hB hM h3 h2, ⟨m', hm', ideleCharacter_pow_eq_one hB h5⟩, ?_, ?_⟩
  · obtain ⟨K, a1, a2, a3, a4⟩ := good_lev D hM h3 h4 ψ₀ hI ha hcw hcomm hf f0 hKw
    exact ⟨K, a1, a2, a3, a4⟩
  · intro w ψ K hsw _ _ hG hne
    obtain ⟨y₀, ⟨⟨f₁, hf₁, rfl⟩, hfix⟩, y0⟩ := (Submodule.ne_bot_iff _).1 hne
    have hY : ∀ y ∈ OppositeSimilitudeUnits C E₀ w, χ y = 1 := fun y hy => by
      obtain ⟨b, hb, hcomp⟩ := hy
      have hmem : iZ (B := B) y ∈ K := hG.2.2 b _ hb ⟨_, coe_iZ y, hcomp⟩
      have e := Hk.mem_subgroupFixedVectors₂.1 hfix _ hmem
      obtain ⟨x, hx⟩ := Function.ne_iff.1 y0
      have e2 := congrFun e x
      rw [rightTranslation_apply_eq, Yf_mul_iZ_eq_char_mul D hf₁] at e2
      refine Units.ext (mul_right_cancel₀ hx ?_)
      rw [e2, Units.val_one, one_mul]
    refine ⟨UnrAt_om hB hsw hM h3 hY, fun c b hcz hb y hy => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := hcz
    obtain ⟨y₁, e1, rfl⟩ := exists_adelicCentre_of_val_eq_tmul_one hz1
    obtain ⟨f₂, hf₂, rfl⟩ := hy
    rw [← ideleCharacter_uniformizer hB hsw hM h3 hY (y₀ := y₁) (by rw [e1]; exact hz2) hb]
    funext x
    rw [rightTranslation_apply_eq, Yf_mul_iZ_eq_char_mul D hf₂]
    rfl

end UnitarySimilitudeShimura
end
end
