import Gln.AutomorphicForms.UnramifiedPlaces.Hermite.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.Main
import Gln.GaussianModel.Foundations.Motives.Arithmetic.SerreDiscriminantBound

namespace FormsAsCovers.Close.Hermite
open GaussianFoundations GaussianFoundations.Integers Filter Topology MeasureTheory NumberField LanglandsGroupTheory
open GaussianFoundations.Motives (GalQ Qbar)
open GaussianFoundations.Motives.Conductors
open Maass.Legs (CoverPoint)
open Module (finrank)

theorem not_dvd_discr {K : Type} [Field K] [NumberField K] {p j : ℕ} (hp : p.Prime)
    (h : (1 : GaussianFoundations.Statement.Hecke K).mangoldt (p ^ j) = Real.log p * finrank ℚ K) : ¬(p : ℤ) ∣ discr K := by
  classical
  rw [mangoldt_one] at h
  have size {x} (m : x ∈ HeckeCharacters₂.powers K (p ^ j)) : x.1.asIdeal.absNorm ^ (x.2 : ℕ) = p ^ j := HeckeCharacters₂.mem_powers.1 m
  generalize HeckeCharacters₂.powers K (p ^ j) = s at *
  have lt := HeightOneSpectrum.one_lt_absNorm (R := 𝓞 K)
  have norm : ∏ x ∈ s, x.1.asIdeal.absNorm = p ^ finrank ℚ K := by
    have e : ∑ x ∈ s, Real.log x.1.asIdeal.absNorm = finrank ℚ K * Real.log p := by rw [mul_comm]; exact_mod_cast h
    have := congrArg Real.exp e
    simp only [Real.exp_sum, Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 hp.pos), Real.exp_log (Nat.cast_pos.2 (zero_lt_one.trans (lt _)))] at this
    exact_mod_cast this
  have cop : (s : Set (HeckeCharacters₂.Power K)).Pairwise fun x y => IsCoprime x.1.asIdeal y.1.asIdeal := fun x a y b n =>
    x.1.isCoprime_of_ne _ fun e => n (Prod.ext e (PNat.eq (Nat.pow_right_injective (lt x.1) ((size a).trans (e ▸ size b).symm))))
  obtain ⟨J, e⟩ := Finset.prod_dvd_of_coprime (z := Ideal.span {(p : 𝓞 K)}) cop fun x m => Ideal.dvd_span_singleton.2 <| x.1.isPrime.mem_of_pow_mem j <| by
    rw [← Nat.cast_pow, ← size m, Nat.cast_pow]; exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ x.2.2
  obtain rfl : J = ⊤ := by
    have := congrArg Ideal.absNorm e
    rw [map_mul, map_prod, norm, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
    exact Ideal.absNorm_eq_one_iff.1 ((mul_eq_left₀ (pow_ne_zero _ hp.ne_zero)).1 this.symm)
  have free : Squarefree ((Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K))) := by
    simpa [Ideal.map_span, e] using Finset.squarefree_prod_of_pairwise_isCoprime (cop.mono' fun _ _ => IsCoprime.isRelPrime) fun x _ => x.1.prime.squarefree
  refine (not_dvd_discr_iff_forall_liesOver K (𝓞 K) (Nat.prime_iff_prime_int.1 hp)).2 fun P m o => Ideal.ramificationIdx_eq_one_iff.1 ?_
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count _ _ free.ne_zero, UniqueFactorizationMonoid.factors_eq_normalizedFactors]
  exact Multiset.count_eq_one_of_mem ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors free.ne_zero).1 free)
    ((Ideal.mem_normalizedFactors_iff free.ne_zero).2 ⟨m.isPrime, Ideal.map_le_iff_le_comap.2 o.1.le⟩)

theorem eventually_fixes (S : Finset ℕ) (z : 0 ∉ S) (n : ℕ) : ∀ᶠ g : GalQ in 𝓝 1, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E],
    finrank ℚ E ≤ n → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ S) → g ∈ E.fixingSubgroup := by
  filter_upwards [(finite_of_discr_bdd Qbar ((n * ∏ p ∈ S, p) ^ n)).eventually_all.2 fun E _ =>
    have : FiniteDimensional ℚ E.1 := E.2; E.1.fixingSubgroup_isOpen.eventually_mem E.1.fixingSubgroup.one_mem] with g h E _ _ le k
  have a : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p m => Nat.pos_of_ne_zero fun e => z (e ▸ m)
  have b : 0 < finrank ℚ E := Module.finrank_pos
  refine h ⟨E, NumberField.to_finiteDimensional⟩ ((Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.2 ?_))
  exact (Nat.le_of_dvd (by positivity) (Motives.Arithmetic.discr_dvd E S k)).trans (by gcongr; exact Nat.mul_pos (b.trans_le le) a)

variable {L Ω Ω' : Lin} [World L] [Integers.Large L] [Tensor Ω] [Tensor Ω'] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {p : Nat.Primes} {j : ℕ}

theorem periods_extend {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R : Realisation N L') (x : CoverPoint N Ω) :
    R.curve.periods (R.extend x) = x.periods := Subgroup.ext fun _ => R.mem_periods_extend x

theorem mem_classes {x : CoverPoint N Ω} {y : CoverPoint N Ω'} (l : Z.HasLength x.periods (Real.log p)) (k : Z.HasLength y.periods (Real.log p))
    (pos : 0 < j) {z} (m : z ∈ y.periods) (e : Z.pos z = j * Real.log p) : z ∈ Cross.classes x.periods (j * Real.log p) := by
  have := Zeros.riemann GaussianFoundations.Main.riemann
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have := Crossings.arith (Motives.GaloisCurveConstruction.arithmetic R)
  have q : 0 < Z.pos z := e ▸ mul_pos (Nat.cast_pos.2 pos) l.pos
  rw [← periods_extend R] at l k m ⊢
  refine Measure.support_subset_of_isClosed (Cross.isCompact_classes (R.curve.isClosed_periods _) _).isClosed (Maass.Legs.Frobenius.ae_classes _ p.2 l j pos) ?_
  rw [slice, ← e]
  exact Maass.Legs.Frobenius.mem_support (Cross.orbits_point _ k) R.curve.crosses_total m (Cross.weight_one (Crossings.binomial R.curve _ _) q.le) l.pos q.ne'

theorem eventually_mem_of_unramified (eq : Equipped L) (abs : IsAbsolute N) {S : Set Nat.Primes} (fin : S ∈ cofinite) {n : ℕ} (ne : n ≠ 0) :
    ∀ᶠ z in 𝓝 1, ∀ V : Subgroup Z, V.Normal → IsOpen (V : Set Z) → V.index ∣ n →
      (∀ p ∈ S, ∀ (Ω : Lin) [Tensor Ω] (x : CoverPoint N Ω), Z.HasLength x.periods (Real.log p) → ∀ u ∈ x.periods, Z.pos u = 0 → u ∈ V) → z ∈ V :=
  UnramifiedPlaces.eventually_mem_of_unramified eq abs fin ne

end FormsAsCovers.Close.Hermite
