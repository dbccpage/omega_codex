import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.QuadraticRestriction

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Descent GeneralLinearForms.Converse.Quad
namespace Decomp
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem recip' {p : ℕ} {D : ℤ} (hp : p % 2 = 1) (h : D % 4 = 1) : jacobiSym p D.natAbs = jacobiSym D p := by
  obtain ⟨n, rfl | rfl⟩ := D.eq_nat_or_neg
  · rw [Int.natAbs_natCast, jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.2 hp) (by omega)]
  · rw [Int.natAbs_neg, Int.natAbs_natCast, recip hp (by omega)]

theorem below (v : Pl k) : ∃ p : Nat.Primes, ((p : ℕ) : 𝓞 k) ∈ v.asIdeal := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  obtain ⟨p, hp⟩ := e.surjective (v.under (𝓞 ℚ))
  have : algebraMap (𝓞 ℚ) (𝓞 k) ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    have := ((he p).2 p).1.2 dvd_rfl
    rwa [hp] at this
  exact ⟨p, by rwa [map_natCast] at this⟩

theorem le_rank (s : Finset (Pl K)) (v : Pl k) (h : ∀ w ∈ s, w.under (𝓞 k) = v) :
    ∑ w ∈ s, w.asIdeal.ramificationIdx (𝓞 k) * w.asIdeal.inertiaDeg (𝓞 k) ≤ Module.finrank k K := by
  obtain ⟨T, hT, e, -⟩ := s_GodementJacquet_St_fib k K v
  exact e ▸ Finset.sum_le_sum_of_subset fun w hw => (hT w).2 (h w hw)

theorem pos (w : Pl K) : 0 < w.asIdeal.ramificationIdx (𝓞 k) ∧ 0 < w.asIdeal.inertiaDeg (𝓞 k) := by
  obtain ⟨T, hT, -, e, -⟩ := s_GodementJacquet_St_fib k K (w.under (𝓞 k))
  exact ⟨e w ((hT w).2 rfl), ((numberFieldPlaces_aux_holds k K).2.2 w).1⟩

theorem two (rk : Module.finrank k K = 2) {w w' : Pl K} (ne : w ≠ w') (h : w'.under (𝓞 k) = w.under (𝓞 k)) :
    w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 k) = 1 := by
  have := le_rank {w, w'} (w.under (𝓞 k)) (by simp [h])
  rw [Finset.sum_pair ne, rk] at this
  have a := Nat.mul_pos (pos (k := k) w).1 (pos (k := k) w).2
  have b := Nat.mul_pos (pos (k := k) w').1 (pos (k := k) w').2
  exact mul_eq_one.1 (by omega)

theorem even {c : ℤ} {x : K} (rk : Module.finrank k K = 2) (hx : x ^ 2 = (8 * c + 1 : ℤ)) (nx : x ∉ Set.range (algebraMap k K)) (w : Pl K)
    (hw : 2 ∈ w.asIdeal) : ∃ w' ≠ w, w'.under (𝓞 k) = w.under (𝓞 k) := by
  have : Algebra.IsQuadraticExtension k K := ⟨rk⟩
  obtain ⟨σ, hσ⟩ := not_forall.1 (mt (IsGalois.mem_range_algebraMap_iff_fixed x).2 nx)
  have s : σ x = -x := (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hx, map_intCast])).resolve_left hσ
  have e : ((1 + x) / 2) ^ 2 - (1 + x) / 2 - 2 * c = 0 := by push_cast at hx; linear_combination hx / 4
  let t : 𝓞 K := ⟨(1 + x) / 2, Polynomial.X ^ 2 - Polynomial.X - Polynomial.C (2 * c), by monicity!, by simpa [-eq_intCast, -map_mul] using e⟩
  have ht : t * (1 - t) = 2 * -c := RingOfIntegers.ext (by
    change (1 + x) / 2 * (1 - (1 + x) / 2) = 2 * -(c : K)
    linear_combination -e)
  let ρ := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have r : ρ t = 1 - t := RingOfIntegers.ext (by
    change σ ((1 + x) / 2) = 1 - (1 + x) / 2
    rw [map_div₀, map_add, map_one, s, map_ofNat]; ring)
  refine ⟨HeightOneSpectrum.comap ρ.toRingHom ρ.surjective w, fun E => ?_, ?_⟩
  · have i : ρ t ∈ w.asIdeal ↔ t ∈ w.asIdeal := SetLike.ext_iff.1 (congrArg HeightOneSpectrum.asIdeal E) t
    rw [r] at i
    have : t ∈ w.asIdeal := (w.isPrime.mem_or_mem (ht ▸ w.asIdeal.mul_mem_right _ hw)).elim id i.1
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem this (i.2 this)))
  · ext y
    have : ρ (algebraMap (𝓞 k) (𝓞 K) y) = algebraMap (𝓞 k) (𝓞 K) y := RingOfIntegers.ext (σ.commutes (y : k))
    change ρ (algebraMap (𝓞 k) (𝓞 K) y) ∈ w.asIdeal ↔ algebraMap (𝓞 k) (𝓞 K) y ∈ w.asIdeal
    rw [this]

end Decomp
open Decomp

theorem s_law : St_law := fun k K _ _ _ _ _ D z D8 rk hz nz => by
  refine ⟨rk, fun w hw => ?_⟩
  obtain ⟨p, pv⟩ := below (w.under (𝓞 k))
  obtain ⟨n, d⟩ := (above p).2 _ pv
  have f0 : 0 < primeDegreeK (w.under (𝓞 k)) := ((degs k).deg _).1 ▸ ((numberFieldPlaces_aux_holds ℚ k).2.2 _).1
  have jc : jac D (w.under (𝓞 k)) = jacobiSym (p : ℕ) D.natAbs ^ primeDegreeK (w.under (𝓞 k)) := by
    rw [jac, n, Nat.cast_pow, jacobiSym.pow_left]
  obtain p2 | odd := p.2.eq_two_or_odd
  · replace p2 : (p : ℕ) = 2 := p2
    obtain ⟨c, hc⟩ : ∃ c, D = 8 * c + 1 := ⟨D / 8, by omega⟩
    obtain ⟨w', ne, h⟩ := even rk (hc ▸ hz) nz w (by
      have : algebraMap (𝓞 k) (𝓞 K) ((p : ℕ) : 𝓞 k) ∈ w.asIdeal := pv
      simpa [p2, map_ofNat] using this)
    have j : jacobiSym (p : ℕ) D.natAbs = 1 := by
      rw [p2, Nat.cast_ofNat, jacobiSym.at_two (Nat.odd_iff.2 (by omega)), ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega), ite_eq_left (by omega)]
    obtain ⟨a, b⟩ := two rk ne.symm h
    exact ⟨a, by simp [b, jc, j]⟩
  · replace odd : (p : ℕ) % 2 = 1 := odd
    rw [recip' odd (by omega)] at jc
    have J : jacobiSym D p = 1 ∨ jacobiSym D p = -1 := (jacobiSym.trichotomy _ _).resolve_left fun h => hw (by rw [jc, h, zero_pow f0.ne'])
    have nd : ¬((p : ℕ) : ℤ) ∣ 2 * D := fun h => by
      obtain h | h := (Nat.prime_iff_prime_int.1 p.2).dvd_or_dvd h
      · have := (Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).1 (by exact_mod_cast h)
        omega
      · rw [jacobiSym.mod_left, Int.emod_eq_zero_of_dvd h, jacobiSym.zero_left p.2.one_lt] at J
        omega
    obtain ⟨T, hT, -⟩ := number_field_places_third_quadratic_statement k (2 * (D : 𝓞 k)) (mul_ne_zero two_ne_zero (Int.cast_ne_zero.2 (by omega)))
    have law := number_field_places_sqrt_statement k K (D : 𝓞 k) z rk (by simpa using hz) (fun ⟨x, hx⟩ => by
      have : z ^ 2 = algebraMap k K x ^ 2 := by rw [hz, ← map_pow, sq, ← hx]; simp
      obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.1 this
      exacts [nz ⟨x, h.symm⟩, nz ⟨-x, by simp [h]⟩]) T fun v => (hT v).2
    have lg := leg_int p odd nd J _ pv
    rw [← Int.cast_pow, ← jc] at lg
    obtain ⟨e, w₁, w₂, ne, h, -⟩ | ⟨e, w₁, h, f⟩ := law (w.under (𝓞 k)) fun h => nd (d _ (by exact_mod_cast (hT _).1 h))
    · have j : jac D (w.under (𝓞 k)) = 1 := by exact_mod_cast lg.symm.trans e
      obtain ⟨a, b⟩ : w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 k) = 1 := by
        obtain rfl | rfl := (h w).1 rfl
        exacts [two rk ne ((h _).2 (.inr rfl)), two rk ne.symm ((h _).2 (.inl rfl))]
      exact ⟨a, by simp [b, j]⟩
    · have j : jac D (w.under (𝓞 k)) = -1 := by exact_mod_cast lg.symm.trans e
      obtain rfl := (h w).1 rfl
      have := le_rank {w} (w.under (𝓞 k)) (by simp)
      rw [Finset.sum_singleton, f, rk] at this
      have := (pos (k := k) w).1
      exact ⟨by omega, by simp [f, j]⟩

end GeneralLinearForms.NoTransfers
