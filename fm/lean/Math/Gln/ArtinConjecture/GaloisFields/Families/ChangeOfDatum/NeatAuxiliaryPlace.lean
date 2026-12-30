import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.AlteredDatum
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup

set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
noncomputable section
namespace ArtinGaloisProofs.F9_two
open ArtinGalois.Fam

section mat
variable {L : Type} [Field L] (v : Valuation L (WithZero (Multiplicative ℤ))) {N : ℕ}

theorem int_mul {a b : Matrix (Fin N) (Fin N) L} {x y : WithZero (Multiplicative ℤ)} (ha : ∀ i j, v (a i j) ≤ x)
    (hb : ∀ i j, v (b i j) ≤ y) (i j : Fin N) : v ((a * b) i j) ≤ x * y := by
  rw [Matrix.mul_apply]
  exact v.map_sum_le fun l _ => by rw [map_mul]; exact mul_le_mul' (ha i l) (hb l j)

theorem one_int (i j : Fin N) : v ((1 : Matrix (Fin N) (Fin N) L) i j) ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem nat_int (n : ℕ) : v (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih v.map_one.le

theorem pow_exp {a : Matrix (Fin N) (Fin N) L} (ha : ∀ i j, v (a i j) ≤ 1) :
    ∀ n : ℕ, ∃ Q : Matrix (Fin N) (Fin N) L, (∀ i j, v (Q i j) ≤ 1) ∧ (1 + a) ^ n = 1 + (n : L) • a + a * a * Q := by
  intro n
  induction n with
  | zero => exact ⟨0, fun i j => by simp, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ, e⟩ := ih
    refine ⟨(n : L) • 1 + Q + Q * a, fun i j => ?_, ?_⟩
    · refine v.map_add_le (v.map_add_le ?_ (hQ i j)) ((int_mul v hQ ha i j).trans (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, map_mul]
      exact (mul_le_mul' (nat_int v n) (one_int v i j)).trans (by simp)
    · rw [pow_succ, e, Nat.cast_succ, add_smul, one_smul]
      simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      abel

theorem tors_free [CharZero L] {ε : WithZero (Multiplicative ℤ)} (hε1 : ε ≤ 1) (hε : ∀ ℓ : ℕ, ℓ.Prime → ε < v (ℓ : L)) :
    ∀ (m : ℕ), 0 < m → ∀ a : Matrix (Fin N) (Fin N) L, (∀ i j, v (a i j) ≤ ε) → (1 + a) ^ m = 1 → a = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm a ha e
    rcases Nat.lt_or_ge 1 m with h1 | h1
    swap
    · obtain rfl : m = 1 := by omega
      simpa using e
    obtain ⟨ℓ, hℓ, k, rfl⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt h1)
    have ha1 : ∀ i j, v (a i j) ≤ 1 := fun i j => (ha i j).trans hε1
    have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hm
    obtain ⟨Q, hQ, eQ⟩ := pow_exp v ha1 k
    rw [mul_comm, pow_mul, eQ, add_assoc] at e
    set b := (k : L) • a + a * a * Q
    have hb : ∀ i j, v (b i j) ≤ ε := fun i j => by
      refine v.map_add_le ?_ ((int_mul v (int_mul v ha ha1) hQ i j).trans (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, map_mul]
      exact (mul_le_mul' (nat_int v k) (ha i j)).trans (by simp)
    have hb0 : b = 0 := by
      obtain ⟨R, hR, eR⟩ := pow_exp v (fun i j => (hb i j).trans hε1) ℓ
      rw [eR, add_assoc, add_eq_left] at e
      rcases isEmpty_or_nonempty (Fin N) with hN | hN
      · exact Subsingleton.elim _ _
      obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ (fun p : Fin N × Fin N => v (b p.1 p.2)) Finset.univ_nonempty
      by_contra hne
      have hμ : v (b p.1 p.2) ≠ 0 := fun h0 => hne (Matrix.ext fun i j =>
        v.zero_iff.1 (le_antisymm ((hp (i, j) (Finset.mem_univ _)).trans h0.le) zero_le))
      have hpair : ∀ i j, v (b i j) ≤ v (b p.1 p.2) := fun i j => hp (i, j) (Finset.mem_univ _)
      have e' : (ℓ : L) * b p.1 p.2 = -((b * b * R) p.1 p.2) := by
        have := congrFun (congrFun e p.1) p.2
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
        exact eq_neg_of_add_eq_zero_left this
      have h2 : v (ℓ : L) * v (b p.1 p.2) ≤ v (b p.1 p.2) * v (b p.1 p.2) := by
        rw [← map_mul, e', Valuation.map_neg]
        exact (int_mul v (int_mul v hpair hpair) hR p.1 p.2).trans (by simp)
      exact absurd ((le_of_mul_le_mul_right h2 (zero_lt_iff.2 hμ)).trans (hb _ _)) (not_le.2 (hε ℓ hℓ))
    refine ih k (lt_mul_of_one_lt_left hk hℓ.one_lt) hk a ha ?_
    rw [eQ, add_assoc]
    exact (add_eq_left.2 hb0)

end mat

theorem prime_bound {K : Fld} [NumberField K] (w : RamanujanSelberg.Pl K) : ∃ k : ℕ, ∀ ℓ : ℕ, ℓ.Prime →
    WithZero.exp (-(k : ℤ)) < Valued.v ((ℓ : ℕ) : w.adicCompletion K) := by
  have : CharZero (w.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  set N := Ideal.absNorm w.asIdeal with hN
  have hN0 : (N : w.adicCompletion K) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  obtain ⟨z, hz⟩ : ∃ z : ℤ, Valued.v (N : w.adicCompletion K) = WithZero.exp z :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hN0)).symm⟩
  refine ⟨(-z).toNat + 1, fun ℓ hℓ => lt_of_lt_of_le (b := Valued.v (N : w.adicCompletion K))
    (by rw [hz, WithZero.exp_lt_exp]; omega) ?_⟩
  rcases (Nat.coprime_or_dvd_of_prime hℓ N).symm with ⟨j, hj⟩ | hco
  · rw [hj, Nat.cast_mul, map_mul]
    exact (mul_le_mul' le_rfl (nat_int Valued.v j)).trans (by simp)
  · refine (nat_int Valued.v N).trans (le_of_eq ?_)
    refine le_antisymm ?_ (nat_int Valued.v ℓ) 
    by_contra hlt
    push Not at hlt
    have hmem : ∀ x : ℕ, Valued.v (x : w.adicCompletion K) < 1 ↔ (x : 𝓞 K) ∈ w.asIdeal := fun x => by
      rw [← map_natCast (algebraMap K (w.adicCompletion K)) x, ← map_natCast (algebraMap (𝓞 K) K) x]
      erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact HeightOneSpectrum.valuation_lt_one_iff_mem w _
    have h1 : (ℓ : 𝓞 K) ∈ w.asIdeal := (hmem ℓ).1 hlt
    have h2 : (N : 𝓞 K) ∈ w.asIdeal := Ideal.absNorm_mem _
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 hco).map (Int.castRingHom (𝓞 K))
      rw [← e]
      exact add_mem (Ideal.mul_mem_left _ _ (by simpa using h1)) (Ideal.mul_mem_left _ _ (by simpa using h2))))

variable {B : Base} {D : Datum B}

theorem sigma_ex (v1 : RamanujanSelberg.Pl D.F) : ∃ σ : ℕ → ℕ, Function.Injective σ ∧ (∀ n, n ≤ σ n) ∧ (∀ᶠ n in NatHyperfilter₂, σ n = n) ∧
    ∀ i n, D.q i (σ n) ≠ v1 := by
  by_cases h : ∃ i n, D.q i n = v1
  swap
  · push Not at h
    exact ⟨id, Function.injective_id, fun n => le_refl n, Filter.Eventually.of_forall fun _ => rfl, fun i n => h i n⟩
  obtain ⟨i0, n0, h0⟩ := h
  obtain ⟨ε, hε, hev⟩ : ∃ ε, ε < 2 ∧ ∀ᶠ n in NatHyperfilter₂, n % 2 ≠ ε := by
    rcases (Filter.hyperfilter ℕ).em (fun n => n % 2 = 0) with h | h
    · exact ⟨1, by omega, h.mono fun n hn => by omega⟩
    · exact ⟨0, by omega, h.mono fun n hn => hn⟩
  let σ : ℕ → ℕ := fun n => if n = n0 then (if (n0 + 1) % 2 = ε then n0 + 1 else n0 + 2)
    else if n0 < n ∧ n % 2 = ε then n + 2 else n
  have hne : ∀ᶠ n in NatHyperfilter₂, n ≠ n0 :=
    (Filter.eventually_cofinite_ne n0).filter_mono Filter.hyperfilter_le_cofinite
  refine ⟨σ, fun a b e => ?_, fun n => ?_, ?_, fun i n e => ?_⟩
  · simp only [σ] at e
    split_ifs at e <;> omega
  · simp only [σ]
    split_ifs <;> omega
  · filter_upwards [hev, hne] with n hn hn'
    simp only [σ]
    rw [if_neg hn', if_neg (fun h => hn h.2)]
  · have : σ n = n0 := (Prod.ext_iff.1 (D.hq (a₁ := (i, σ n)) (a₂ := (i0, n0)) (e.trans h0.symm))).2
    simp only [σ] at this
    split_ifs at this <;> omega

end ArtinGaloisProofs.F9_two
