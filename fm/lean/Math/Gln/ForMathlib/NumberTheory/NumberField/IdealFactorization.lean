import Gln.ForMathlib.NumberTheory.NumberField.Primes

noncomputable section
namespace AlgebraicNumberTheory
open NumberField IsDedekindDomain
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

def idealOfExponents (n : NonzeroPrime K →₀ ℕ) : Ideal (𝓞 K) := n.prod fun v k => v.asIdeal ^ k

theorem idealOfExponents_ne_zero (n : NonzeroPrime K →₀ ℕ) : idealOfExponents n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot

theorem idealOfExponents_add (a b : NonzeroPrime K →₀ ℕ) : idealOfExponents (a + b) = idealOfExponents a * idealOfExponents b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem idealOfExponents_single (v : NonzeroPrime K) (k : ℕ) : idealOfExponents (Finsupp.single v k) = v.asIdeal ^ k :=
  Finsupp.prod_single_index (pow_zero _)

theorem exists_eq_idealOfExponents (I : Ideal (𝓞 K)) (hI : I ≠ 0) : ∃ n, I = idealOfExponents n := by
  revert hI
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h
  | h₂ x hx => exact fun _ => ⟨0, by rw [isUnit_iff_eq_one.1 hx]; simp [idealOfExponents]⟩
  | h₃ a p ha hp ih =>
    intro _
    obtain ⟨n, rfl⟩ := ih ha
    exact ⟨Finsupp.single ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ 1 + n,
      by rw [idealOfExponents_add, idealOfExponents_single, pow_one]⟩

theorem not_asIdeal_dvd_asIdeal_of_ne {v w : NonzeroPrime K} (h : v ≠ w) : ¬ v.asIdeal ∣ w.asIdeal := fun hd =>
  h (HeightOneSpectrum.ext (associated_iff_eq.1 (v.prime.associated_of_dvd w.prime hd)))

theorem multiplicity_asIdeal_mul (v : NonzeroPrime K) {I J : Ideal (𝓞 K)} (hI : I ≠ 0) (hJ : J ≠ 0) :
    multiplicity v.asIdeal (I * J) = multiplicity v.asIdeal I + multiplicity v.asIdeal J :=
  multiplicity_mul v.prime (FiniteMultiplicity.of_prime_left v.prime (mul_ne_zero hI hJ))

theorem multiplicity_idealOfExponents (v : NonzeroPrime K) (n : NonzeroPrime K →₀ ℕ) : multiplicity v.asIdeal (idealOfExponents n) = n v := by
  induction n using Finsupp.induction_linear with
  | zero =>
    simpa [idealOfExponents] using multiplicity_asIdeal_eq_zero (fun h => v.prime.not_isUnit (isUnit_of_dvd_one h))
  | add a b ha hb => rw [idealOfExponents_add, multiplicity_asIdeal_mul v (idealOfExponents_ne_zero a) (idealOfExponents_ne_zero b), ha, hb, Finsupp.add_apply]
  | single w k =>
    rw [idealOfExponents_single]
    rcases eq_or_ne v w with rfl | h
    · rw [multiplicity_pow_self v.prime.ne_zero v.prime.not_isUnit, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h]
      exact multiplicity_asIdeal_eq_zero fun hd => not_asIdeal_dvd_asIdeal_of_ne h (v.prime.dvd_of_dvd_pow hd)

def idealExponents (I : Ideal (𝓞 K)) : NonzeroPrime K →₀ ℕ := if h : ∃ n, I = idealOfExponents n then h.choose else 0

theorem idealOfExponents_idealExponents {I : Ideal (𝓞 K)} (hI : I ≠ 0) : idealOfExponents (idealExponents I) = I := by
  have h := exists_eq_idealOfExponents I hI
  rw [idealExponents, dif_pos h]
  exact h.choose_spec.symm

theorem multiplicity_eq_idealExponents {I : Ideal (𝓞 K)} (hI : I ≠ 0) (v : NonzeroPrime K) :
    multiplicity v.asIdeal I = idealExponents I v := by
  conv_lhs => rw [← idealOfExponents_idealExponents hI]
  exact multiplicity_idealOfExponents v _

theorem idealExponents_idealOfExponents (n : NonzeroPrime K →₀ ℕ) : idealExponents (idealOfExponents n) = n :=
  Finsupp.ext fun v => by rw [← multiplicity_eq_idealExponents (idealOfExponents_ne_zero n), multiplicity_idealOfExponents]

theorem dvd_iff_idealExponents_le {I J : Ideal (𝓞 K)} (hI : I ≠ 0) (hJ : J ≠ 0) : I ∣ J ↔ idealExponents I ≤ idealExponents J := by
  constructor
  · rintro ⟨C, rfl⟩
    intro v
    rw [← multiplicity_eq_idealExponents hI, ← multiplicity_eq_idealExponents hJ, multiplicity_asIdeal_mul v hI (right_ne_zero_of_mul hJ)]
    exact Nat.le_add_right _ _
  · intro h
    rw [← idealOfExponents_idealExponents hI, ← idealOfExponents_idealExponents hJ, ← add_tsub_cancel_of_le h, idealOfExponents_add]
    exact dvd_mul_right _ _

theorem exists_forall_multiplicity_le (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    ∃ k : ℕ, ∀ v : NonzeroPrime K, v.asIdeal ∣ m → multiplicity v.asIdeal m ≤ k := by
  have hf : {v : NonzeroPrime K | v.asIdeal ∣ m}.Finite := Ideal.finite_factors hm
  exact ⟨hf.toFinset.sup fun v => multiplicity v.asIdeal m,
    fun v hv => Finset.le_sup (f := fun v : NonzeroPrime K => multiplicity v.asIdeal m) (hf.mem_toFinset.2 hv)⟩

theorem prod_absNorm_pow_multiplicity_le (n : ℕ) (hn : 0 < n) (S : Finset (NonzeroPrime K)) :
    ∏ v ∈ S, Ideal.absNorm v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)}) ≤ n ^ Module.finrank ℚ K := by
  have h0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hn.ne'
  have hdvd : ∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)}) ∣
      Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ hvw => IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.2
      (v.isMaximal.coprime_of_ne w.isMaximal fun h => hvw (HeightOneSpectrum.ext h))))
      (fun v _ => pow_multiplicity_dvd _ _)
  have h := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h
  simp only [map_pow] at h
  exact Nat.le_of_dvd (pow_pos hn _) h

theorem idealOfExponents_eq_prod_toMultiset (f : NonzeroPrime K →₀ ℕ) : idealOfExponents f = ((Finsupp.toMultiset f).map HeightOneSpectrum.asIdeal).prod := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    fun _ _ _ => pow_add _ _ _]
  rfl

theorem idealOfExponents_injective : Function.Injective (idealOfExponents (K := K)) :=
  Function.LeftInverse.injective idealExponents_idealOfExponents

theorem isCoprime_asIdeal_iff_not_dvd (w : NonzeroPrime K) (m : Ideal (𝓞 K)) : IsCoprime w.asIdeal m ↔ ¬ w.asIdeal ∣ m := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.dvd_iff_le]
  constructor
  · intro h hle
    rw [sup_eq_left.mpr hle] at h
    exact w.isPrime.ne_top h
  · intro h
    by_contra hne
    exact h (le_sup_right.trans (w.isMaximal.eq_of_le hne le_sup_left).ge)

theorem map_eq_map_of_forall_prime_not_dvd (f g : Ideal (𝓞 K) →* ℂ) (R : Ideal (𝓞 K))
    (h : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ R → f v.asIdeal = g v.asIdeal) (J : Ideal (𝓞 K)) :
    J ≠ ⊥ → IsCoprime J R → f J = g J := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h0; exact absurd rfl h0
  | h₂ x hx =>
    intro _ _
    have : x = 1 := by rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.1 hx
    rw [this, map_one, map_one]
  | h₃ a p ha hp ih =>
    intro _ hc
    rw [map_mul, map_mul, ih ha hc.of_mul_left_right]
    congr 1
    refine h ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ fun hd => hp.not_isUnit ?_
    exact hc.of_mul_left_left.isUnit_of_dvd' dvd_rfl hd

theorem ext_of_forall_prime_not_dvd (m : Ideal (𝓞 K)) (Ψ Ψ' : Ideal (𝓞 K) →*₀ ℂ) (h : ∀ I, ¬ IsCoprime I m → Ψ I = 0)
    (h' : ∀ I, ¬ IsCoprime I m → Ψ' I = 0)
    (he : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → Ψ v.asIdeal = Ψ' v.asIdeal) : Ψ = Ψ' := by
  ext I
  rcases eq_or_ne I 0 with rfl | h0
  · rw [map_zero, map_zero]
  by_cases hc : IsCoprime I m
  · exact map_eq_map_of_forall_prime_not_dvd Ψ Ψ' m he I h0 hc
  · rw [h I hc, h' I hc]

theorem norm_map_le_one_of_forall_prime (Φ : Ideal (𝓞 K) →*₀ ℂ) (h : ∀ P : NonzeroPrime K, ‖Φ P.asIdeal‖ ≤ 1) (J : Ideal (𝓞 K)) :
    ‖Φ J‖ ≤ 1 := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => rw [map_zero, norm_zero]; exact zero_le_one
  | h₂ x hx => rw [isUnit_iff_eq_one] at hx; rw [hx, map_one, norm_one]
  | h₃ a p ha hp ih =>
    rw [map_mul, norm_mul]
    exact mul_le_one₀ (h (.ofPrime hp)) (norm_nonneg _) ih

end AlgebraicNumberTheory
