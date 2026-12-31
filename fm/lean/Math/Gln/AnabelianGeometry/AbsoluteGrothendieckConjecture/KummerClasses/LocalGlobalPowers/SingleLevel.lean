import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.PointClasses
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.NN
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]

theorem nn_dvd {M : ℕ} [NeZero M] {ζ : F} (hζ : IsPrimitiveRoot ζ M)
    (R : HeightOneSpectrum (𝓞 F)) (hR : R ∈ D1 F) (hM : ¬ Ideal.absNorm R.asIdeal ∣ M) :
    M ∣ Ideal.absNorm R.asIdeal - 1 := by
  have hp : (Ideal.absNorm R.asIdeal).Prime := hR
  have h1 := hζ.toInteger_isPrimitiveRoot.idealQuotient_mk hp.ne_one
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hM)
  have := R.isMaximal
  let := Ideal.Quotient.field R.asIdeal
  have hf : Finite (𝓞 F ⧸ R.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ R.ne_bot
  let := Fintype.ofFinite (𝓞 F ⧸ R.asIdeal)
  refine h1.dvd_of_pow_eq_one _ ?_
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one _ (h1.ne_zero (NeZero.ne M))

theorem nn_mul {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1) (hb : b < 1) :
    a * b < 1 := lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

theorem nn_pow {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a - b) < 1) (n : ℕ) : v (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) := by ring
    rw [this]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      exact nn_mul ha ih
    · rw [map_mul, map_pow]
      exact nn_mul (pow_le_one' hb n) h

theorem nn_unit {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F}
    (ha : v a = 1) (h : v (b - a) < 1) : v b = 1 := by
  have : b = a + (b - a) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ (by rwa [ha]), ha]

theorem nn_loc (x : Hat F) (y : Fˣ) (M : ℕ+) (R : HeightOneSpectrum (𝓞 F)) (hR : R ∈ D1 F)
    (hM : (M : ℕ) ∣ Ideal.absNorm R.asIdeal - 1) (hx : R.valuation F (x.1 M : F) = 1) (a : 𝓞 F)
    (ha : Res x R a) (hy : R.valuation F ((y : F) - a) < 1) :
    ∃ b : 𝓞 F, R.valuation F ((x.1 M : F) / y - (b : F) ^ (M : ℕ)) < 1 := by
  have hp : (Ideal.absNorm R.asIdeal).Prime := hR
  have h2 := hp.two_le
  let N : ℕ+ := ⟨Ideal.absNorm R.asIdeal - 1, by omega⟩
  obtain ⟨z, hz⟩ := ha.2.2 N (by change _ - 1 + 1 = _; omega)
  obtain ⟨w, hw⟩ := x.2 M N (PNat.dvd_iff.2 hM)
  obtain ⟨c, hc⟩ := hM
  have hN : (N : ℕ) = M * c := hc
  have hva : R.valuation F (a : F) = 1 := R.valuation_eq_one_iff_notMem.2 ha.2.1
  have hvy := nn_unit _ hva hy
  let g : F := w * z ^ c
  have hg : ((x.1 N * z ^ (N : ℕ) : Fˣ) : F) = x.1 M * g ^ (M : ℕ) := by
    rw [hw, hN]
    simp only [g, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  rw [hg] at hz
  have hvg : R.valuation F g = 1 := by
    have := nn_unit _ hva hz
    rw [map_mul, hx, one_mul, map_pow] at this
    exact (pow_eq_one_iff_of_nonneg zero_le M.ne_zero).1 this
  have g0 : g ≠ 0 := fun h => by simp [h] at hvg
  obtain ⟨b, hb⟩ := R.exists_valuation_sub_lt_of_integer (x := g⁻¹) (by simp [hvg]) 1
  refine ⟨b, ?_⟩
  have h3 := nn_pow (R.valuation F) (R.valuation_le_one b) (b := g⁻¹) (by simp [hvg]) hb M
  have h4 : (x.1 M : F) / y - (b : F) ^ (M : ℕ) =
      ((x.1 M * g ^ (M : ℕ) - a) - (y - a)) / (y * g ^ (M : ℕ)) -
        ((b : F) ^ (M : ℕ) - g⁻¹ ^ (M : ℕ)) := by
    have := y.ne_zero
    rw [inv_pow]
    field_simp
    ring
  rw [h4]
  refine Valuation.map_sub_lt _ ?_ h3
  rw [map_div₀, map_mul, map_pow, hvy, hvg, one_pow, one_mul, div_one]
  exact Valuation.map_sub_lt _ hz hy

theorem nn_lev (h0 : ThinSetClosureProperties) (hS : PowersModDegreeOnePrimes) (x : Hat F) {t : ℕ} (y : Fin t → Fˣ) (S : Set ℕ)
    (hT : Thin S) (h : ∀ R ∈ D1 F, Ideal.absNorm R.asIdeal ∉ S →
      ∃ ν, ∃ a : 𝓞 F, Res x R a ∧ R.valuation F ((y ν : F) - (a : F)) < 1)
    (M : ℕ+) {ζ : F} (hζ : IsPrimitiveRoot ζ M) :
    ∃ ν, ∃ β : F, β ^ (M : ℕ) = ((x.1 M : F) / y ν) ^ t.factorial := by
  have hD : ∀ ν, ∃ D u : 𝓞 F, D ≠ 0 ∧ (u : F) = (D : F) ^ (M : ℕ) * ((x.1 M : F) / y ν) := by
    intro ν
    obtain ⟨⟨D, hD⟩, u, hu⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors (𝓞 F))
      ((x.1 M : F) / y ν)
    refine ⟨D, D ^ ((M : ℕ) - 1) * u, nonZeroDivisors.ne_zero hD, ?_⟩
    have e1 : (u : F) = (D : F) * ((x.1 M : F) / y ν) := by
      rw [Algebra.smul_def] at hu
      exact hu
    have e2 : (M : ℕ) = (M : ℕ) - 1 + 1 := by have := M.pos; omega
    have e3 : ((D ^ ((M : ℕ) - 1) * u : 𝓞 F) : F) = (D : F) ^ ((M : ℕ) - 1) * (u : F) := by
      simp
    rw [e3, e1, ← mul_assoc, ← pow_succ, ← e2]
  choose D u hD hu using hD
  have hD' : ∀ ν, (D ν : F) ≠ 0 := fun ν => by simpa using hD ν
  let S1 : Set ℕ := {r | r ∣ (M : ℕ)} ∪ (fun R : HeightOneSpectrum (𝓞 F) =>
    Ideal.absNorm R.asIdeal) '' {R | R.valuation F (x.1 M : F) ≠ 1}
  have hS1 : S1.Finite := ((Set.finite_le_nat M).subset fun r hr => Nat.le_of_dvd M.pos hr).union
    ((In.in_fin _).image _)
  obtain ⟨ν, β, hβ⟩ := hS F M ζ t u (S ∪ S1) M.pos hζ (fun ν h0 => by
      have := hu ν
      rw [h0] at this
      exact mul_ne_zero (pow_ne_zero _ (hD' ν))
        (div_ne_zero (x.1 M).ne_zero (y ν).ne_zero) this.symm)
    (h0.2.1 _ _ hT (h0.1 _ hS1)) (fun R hR hRS => by
      obtain ⟨ν, a, ha, hy⟩ := h R hR fun h => hRS (Or.inl h)
      obtain ⟨b, hb⟩ := nn_loc x (y ν) M R hR (nn_dvd hζ R hR fun h => hRS (Or.inr (Or.inl h)))
        (by by_contra h; exact hRS (Or.inr (Or.inr ⟨R, h, rfl⟩))) a ha hy
      refine ⟨ν, D ν * b, (R.valuation_lt_one_iff_mem (K := F) _).1 ?_⟩
      have : algebraMap (𝓞 F) F (u ν - (D ν * b) ^ (M : ℕ)) =
          (D ν : F) ^ (M : ℕ) * ((x.1 M : F) / y ν - (b : F) ^ (M : ℕ)) := by
        rw [mul_sub, ← hu ν, ← mul_pow, map_sub, map_pow, map_mul]
      change R.valuation F (algebraMap (𝓞 F) F _) < 1
      rw [this, map_mul, map_pow]
      exact nn_mul (pow_le_one' (R.valuation_le_one _) _) hb)
  refine ⟨ν, β / (D ν : F) ^ t.factorial, ?_⟩
  rw [div_pow, hβ, hu, mul_pow, ← pow_mul, ← pow_mul, mul_comm t.factorial,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (hD' ν))]
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.NN
