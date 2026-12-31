import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Descent
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open GeneralLinearForms.Local (sm)
open Automorphic (IsChar)

namespace Quad
variable {k : Type} [Field k] [NumberField k]

theorem recip {p ℓ : ℕ} (hp : p % 2 = 1) (h : ℓ % 4 = 3) : jacobiSym p ℓ = jacobiSym (-ℓ) p := by
  rw [jacobiSym.neg _ (Nat.odd_iff.2 hp)]
  obtain h1 | h3 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four h1 (Nat.odd_iff.2 (by omega))]
  · rw [ZMod.χ₄_nat_three_mod_four h3, neg_one_mul, jacobiSym.quadratic_reciprocity_three_mod_four h3 h]

theorem euler {p : ℕ} (pp : p.Prime) (hp : p % 2 = 1) (a : ℤ) (f : ℕ) : (p : ℤ) ∣ a ^ (p ^ f / 2) - jacobiSym a p ^ f := by
  have := Fact.mk pp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← jacobiSym.legendreSym.to_jacobiSym]
  push_cast
  rw [sub_eq_zero, legendreSym.eq_pow]
  induction f with
  | zero => simp
  | succ f ih =>
    obtain ⟨x, hx⟩ := (Nat.odd_iff.2 hp).pow (n := f)
    have e : p ^ (f + 1) / 2 = p ^ f / 2 * p + p / 2 := by
      rw [pow_succ, hx, show (2 * x + 1) / 2 = x by omega, add_mul, mul_assoc]; omega
    rw [e, pow_add, pow_mul, ZMod.pow_card, ih, pow_succ]

theorem above (p : Nat.Primes) : (∃ T : Finset (Pl k), {v : Pl k | ((p : ℕ) : 𝓞 k) ∈ v.asIdeal} = T) ∧
    ∀ v : Pl k, ((p : ℕ) : 𝓞 k) ∈ v.asIdeal → Ideal.absNorm v.asIdeal = (p : ℕ) ^ primeDegreeK v ∧ ∀ a : ℤ, (a : 𝓞 k) ∈ v.asIdeal → ((p : ℕ) : ℤ) ∣ a := by
  refine ⟨(number_field_places_third_quadratic_statement k p (by exact_mod_cast p.2.ne_zero)).imp fun T h => Set.ext fun v => (h.1 v).symm, fun v hv => ⟨?_, fun a ha => ?_⟩⟩
  · obtain ⟨e, he⟩ := rational_places_aux_one
    have := ((numberFieldPlaces_aux_holds ℚ k).2.2 v).2
    rw [((degs k).mem p _ (((he p).2 p).1.2 dvd_rfl) v).1 hv, q, q, (he p).1, ← ((degs k).deg v).1] at this
    exact_mod_cast this
  · by_contra h
    obtain ⟨x, y, e⟩ := (Nat.prime_iff_prime_int.1 p.2).irreducible.coprime_iff_not_dvd.2 h
    refine v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have : (1 : 𝓞 k) = x * (p : ℕ) + y * a := by exact_mod_cast congrArg (Int.cast (R := 𝓞 k)) e.symm
    exact this ▸ add_mem (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_left _ _ ha)

theorem leg_int (p : Nat.Primes) (hp : (p : ℕ) % 2 = 1) {a : ℤ} (ha : ¬((p : ℕ) : ℤ) ∣ 2 * a) (j : jacobiSym a p = 1 ∨ jacobiSym a p = -1) (v : Pl k)
    (hv : ((p : ℕ) : 𝓞 k) ∈ v.asIdeal) : leg (a : 𝓞 k) v = (jacobiSym a p : ℂ) ^ primeDegreeK v := by
  obtain ⟨n, d⟩ := (above p).2 v hv
  have h2 : ¬((p : ℕ) : ℤ) ∣ 2 := fun h => ha (h.mul_right _)
  obtain ⟨e, he, l, m⟩ := ((number_field_places_legendre_statement k v).2.2 fun h => h2 (d 2 (by simpa using h))).2.2 a fun h => ha ((d a h).mul_left _)
  have := dvd_sub (euler p.2 hp a (primeDegreeK v)) (d (a ^ ((p : ℕ) ^ primeDegreeK v / 2) - e) (by simpa [n] using m))
  rw [sub_sub_sub_cancel_left] at this
  have j' : jacobiSym a p ^ primeDegreeK v = 1 ∨ jacobiSym a p ^ primeDegreeK v = -1 := by
    obtain j | j := j <;> simp [j, neg_one_pow_eq_or]
  rw [l, ← Int.cast_pow]
  obtain rfl | rfl := he <;> obtain j | j := j' <;> rw [j] at this ⊢
  · exact absurd this h2
  · exact absurd (dvd_neg.1 this) h2

theorem ps_pow (i f : ℕ) (a : Multiset ℂ) : ps i (a.map (· ^ f)) = ps (f * i) a := by simp [FunctorialLifts₂.ps, pow_mul]

end Quad
open Quad

theorem s_quad : St_quad := fun k K _ _ _ _ _ ℓ pl l4 ⟨rk, z, hz, nz⟩ α => by
  obtain ⟨T, hT, -⟩ := number_field_places_third_quadratic_statement k (2 * ((-ℓ : ℤ) : 𝓞 k)) (by simp [pl.ne_zero])
  have law := number_field_places_sqrt_statement k K ((-ℓ : ℤ) : 𝓞 k) z rk (by simpa using hz) (fun ⟨x, hx⟩ => by
    have : z ^ 2 = algebraMap k K x ^ 2 := by rw [hz, ← map_pow, sq, ← hx]; simp
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.1 this
    exacts [nz ⟨x, h.symm⟩, nz ⟨-x, by simp [h]⟩]) T fun v => (hT v).2
  filter_upwards [eventually_cofinite_ne (⟨2, Nat.prime_two⟩ : Nat.Primes), eventually_cofinite_ne (⟨ℓ, pl⟩ : Nat.Primes)] with p p2 pℓ
  have odd : (p : ℕ) % 2 = 1 := p.2.eq_two_or_odd.resolve_left fun h => p2 (Subtype.ext h)
  have cp : (p : ℕ).Coprime ℓ := (Nat.coprime_primes p.2 pl).2 fun h => pℓ (Subtype.ext h)
  have nd : ¬((p : ℕ) : ℤ) ∣ 2 * (-ℓ : ℤ) := fun h => by
    rw [mul_neg, dvd_neg] at h
    exact p2 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).1 (cp.dvd_of_dvd_mul_right (by exact_mod_cast h))))
  have J : jacobiSym (p : ℕ) ℓ = 1 ∨ jacobiSym (p : ℕ) ℓ = -1 := jacobiSym.eq_one_or_neg_one (by simpa using cp)
  obtain ⟨⟨A, hA⟩, ov⟩ := above (k := k) p
  obtain ⟨B, hB⟩ := (above (k := K) p).1
  have AB : ∀ w : Pl K, w ∈ B ↔ w.under (𝓞 k) ∈ A := fun w => by
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← hA, ← hB]
    show _ ↔ algebraMap (𝓞 k) (𝓞 K) _ ∈ w.asIdeal
    simp
  have dg : ∀ w : Pl K, primeDegreeK w = w.asIdeal.inertiaDeg (𝓞 k) * primeDegreeK (w.under (𝓞 k)) := fun w => by
    have : Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 k)).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 k) := by
      have := ((numberFieldPlaces_aux_holds k K).2.2 w).2
      rw [q, q] at this
      exact_mod_cast this
    rw [primeDegreeK, this, ArithmeticFunction.cardFactors_pow, primeDegreeK]
  funext j
  simp only [smT, sm, hA, hB, finsum_mem_coe_finset, Pi.mul_apply, Pi.add_apply, Pi.one_apply, legendre, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to fun w => (AB w).1]
  refine Finset.sum_congr rfl fun v hv => ?_
  have pv := hA.ge hv
  have lg := leg_int p odd nd (recip odd l4 ▸ J) v pv
  rw [← recip odd l4] at lg
  have f0 : 0 < primeDegreeK v := ((degs k).deg v).1 ▸ ((numberFieldPlaces_aux_holds ℚ k).2.2 v).1
  obtain ⟨e, w, w', ne, h, f, f'⟩ | ⟨e, w, h, f⟩ := law v fun h => nd ((ov v pv).2 _ (by simpa using (hT v).1 h))
  · have u := (h w).2 (.inl rfl)
    have u' := (h w').2 (.inr rfl)
    rw [show B.filter (·.under (𝓞 k) = v) = {w, w'} from Finset.ext fun x => by
      simp only [Finset.mem_filter, AB, Finset.mem_insert, Finset.mem_singleton, ← h]; exact ⟨And.right, fun h => ⟨h ▸ hv, h⟩⟩, Finset.sum_pair ne]
    simp only [dg, res, f, f', u, u', ps_pow, one_mul]
    split_ifs with d
    · obtain ⟨i, hi⟩ := d
      rw [hi, pow_mul, ← lg, e]; ring
    · simp
  · have u := (h w).2 rfl
    rw [show B.filter (·.under (𝓞 k) = v) = {w} from Finset.ext fun x => by
      simp only [Finset.mem_filter, AB, Finset.mem_singleton, ← h]; exact ⟨And.right, fun h => ⟨h ▸ hv, h⟩⟩, Finset.sum_singleton]
    simp only [dg, res, f, u, ps_pow]
    by_cases d : primeDegreeK v ∣ j
    · obtain ⟨i, hi⟩ := d
      rw [hi, pow_mul, ← lg, e, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ f0, mul_comm 2 (primeDegreeK v), Nat.mul_div_mul_left _ _ f0]
      simp only [Nat.mul_dvd_mul_iff_left f0]
      split_ifs with t
      · rw [Nat.mul_div_cancel' t, (even_iff_two_dvd.2 t).neg_one_pow]; push_cast; ring
      · rw [(Nat.not_even_iff_odd.1 (mt even_iff_two_dvd.1 t)).neg_one_pow]; ring
    · rw [if_neg d, if_neg fun h => d (dvd_of_mul_left_dvd h), mul_zero]

end GeneralLinearForms.Converse
