import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerProducts.LargePowerSum
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.PrimePower

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LogarithmPowerSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k]

theorem q_le (p : ℕ) (v : Pl k) (hv : (p : 𝓞 k) ∈ v.asIdeal) (hp : 0 < p) : q v ≤ (p : ℝ) ^ Module.finrank ℤ (𝓞 k) := by
  have hdvd : Ideal.absNorm v.asIdeal ∣ p ^ Module.finrank ℤ (𝓞 k) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hv)
  have := Nat.le_of_dvd (pow_pos hp _) hdvd
  unfold q
  exact_mod_cast this

theorem conj_sum (a : Multiset ℂ) (j : ℕ) : ((a.map conj).map (· ^ j)).sum = conj ((a.map (· ^ j)).sum) := by
  rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp

theorem term (P : EulerProductPoles.PowerSumTensorRules) (S : Finset (Pl k)) (a : Sys k) (x : ℝ) (v : Pl k) (j : ℕ+) (hv : v ∉ S) (hq : 0 < q v) :
    ‖ls S (fun v => ten (a v) (cj a v)) x (v, j)‖ = ‖((a v).map (· ^ (j : ℕ))).sum‖ ^ 2 / (j : ℕ) * (q v ^ (j : ℕ)) ^ (-x) := by
  have hQ : 0 < q v ^ (j : ℕ) := pow_pos hq _
  rw [ls, if_neg hv, ps]
  simp only [one_mul]
  rw [P.powerSumTensor, cj, conj_sum, norm_mul, norm_div, norm_mul, RCLike.norm_conj, Complex.norm_natCast, Qp,
    Complex.norm_cpow_eq_rpow_re_of_pos hQ]
  simp [sq]

theorem main : NumberFieldPlaces.St_q1 → EulerProductPoles.St_ps → St_lp := by
  intro Q P k _ _ S a n hn ha
  set d := Module.finrank ℤ (𝓞 k) with hd
  have d0 : 0 < d := Module.finrank_pos
  have hq2 := (Q k).1
  refine ⟨1 / ((n : ℝ) * d), by positivity, fun hs => ?_⟩
  set x : ℝ := 1 / ((n : ℝ) * d) with hx
  choose V hV using fun p : Nat.Primes => GeneralLinearForms.Proofs₂.PlaceNormsFirst.exists_place (k := k) p.1 p.2
  have Vinj : Function.Injective V := by
    intro p p' e
    obtain ⟨u, u1, hu⟩ := GeneralLinearForms.Proofs₂.PlaceNormsFirst.norm_pow p.1 p.2 (V p) (hV p)
    obtain ⟨u', _, hu'⟩ := GeneralLinearForms.Proofs₂.PlaceNormsFirst.norm_pow p'.1 p'.2 (V p') (hV p')
    rw [e, hu'] at hu
    exact Subtype.ext (GeneralLinearForms.Proofs₂.PlaceNormsFirst.pp p.2 p'.2 u1 hu.symm)
  have hj : ∀ v : Pl k, ∃ j : ℕ+, v ∉ S → (j : ℕ) ≤ n ∧ 1 ≤ ‖((a v).map (· ^ (j : ℕ))).sum‖ := by
    intro v
    by_cases hv : v ∈ S
    · exact ⟨1, fun h => absurd hv h⟩
    · obtain ⟨j, j1, j2, j3⟩ := big (a v) n hn (ha v hv).1 (ha v hv).2
      exact ⟨⟨j, j1⟩, fun _ => ⟨j2, j3⟩⟩
  choose J hJ using hj
  have φinj : Function.Injective fun p : Nat.Primes => ((V p, J (V p)) : PlaceExponentPair k) := fun p p' e => Vinj (congrArg Prod.fst e)
  have h1 := (hs.comp_injective φinj).mul_left (n : ℝ)
  have fin : {p : Nat.Primes | V p ∈ S}.Finite := Set.Finite.preimage Vinj.injOn S.finite_toSet
  have h2 : Summable fun p : Nat.Primes => if V p ∈ S then (1 / p : ℝ) else 0 := by
    refine summable_of_hasFiniteSupport (fin.subset fun p hp => ?_)
    by_contra hc
    exact hp (if_neg hc)
  refine Nat.Primes.not_summable_one_div ((h1.add h2).of_nonneg_of_le (fun p => by positivity) fun p => ?_)
  by_cases hv : V p ∈ S
  · rw [if_pos hv]
    have : 0 ≤ (n : ℝ) * ((fun p => ‖ls S (fun v => ten (a v) (cj a v)) x p‖) ∘ fun p : Nat.Primes => ((V p, J (V p)) : PlaceExponentPair k)) p :=
      mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    linarith
  · rw [if_neg hv, add_zero]
    obtain ⟨j1, j2⟩ := hJ (V p) hv
    have q0 : 0 < q (V p) := by have := hq2 (V p); linarith
    have q1 : 1 ≤ q (V p) := by have := hq2 (V p); linarith
    show _ ≤ (n : ℝ) * ‖ls S (fun v => ten (a v) (cj a v)) x (V p, J (V p))‖
    rw [term P S a x (V p) (J (V p)) hv q0]
    have p0 : (0 : ℝ) < p.1 := by exact_mod_cast p.2.pos
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have dd : (0 : ℝ) < d := by exact_mod_cast d0
    have J0 : (0 : ℝ) < ((J (V p) : ℕ) : ℝ) := by exact_mod_cast (J (V p)).pos
    have Jn : ((J (V p) : ℕ) : ℝ) ≤ n := by exact_mod_cast j1
    have b1 : q (V p) ^ (J (V p) : ℕ) ≤ ((p.1 : ℝ) ^ d) ^ n :=
      (pow_le_pow_right₀ q1 j1).trans (pow_le_pow_left₀ q0.le (q_le p.1 (V p) (hV p) p.2.pos) n)
    have b2 : (((p.1 : ℝ) ^ d) ^ n) ^ (-x) ≤ (q (V p) ^ (J (V p) : ℕ)) ^ (-x) :=
      Real.rpow_le_rpow_of_nonpos (pow_pos q0 _) b1 (by rw [hx]; simp; positivity)
    have b3 : (((p.1 : ℝ) ^ d) ^ n) ^ (-x) = 1 / p.1 := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul p0.le, hx]
      have : ((d * n : ℕ) : ℝ) * -(1 / ((n : ℝ) * d)) = -1 := by
        push_cast; field_simp
      rw [this, Real.rpow_neg_one, one_div]
    have b4 : 1 / (n : ℝ) ≤ ‖((a (V p)).map (· ^ (J (V p) : ℕ))).sum‖ ^ 2 / ((J (V p) : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ n0 J0]
      have s1 : 1 ≤ ‖((a (V p)).map (· ^ (J (V p) : ℕ))).sum‖ ^ 2 := one_le_pow₀ j2
      nlinarith
    have b5 : (0 : ℝ) ≤ 1 / p.1 := by positivity
    calc (1 / (p : ℕ) : ℝ) = n * (1 / (n : ℝ) * (1 / p.1)) := by field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ n0.le
        exact mul_le_mul b4 (b3 ▸ b2) b5 (le_trans (by positivity) b4)

end GeneralLinearForms.Proofs₂.LogarithmPowerSums
