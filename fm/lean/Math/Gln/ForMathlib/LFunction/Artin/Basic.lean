import Gln.ForMathlib.LFunction.Artin.Frobenius
import Gln.ForMathlib.Representation.Character
later_mathlib

open IsDedekindDomain LSeries Module Complex
open scoped BigOperators

namespace NumberField

variable {K : Type*} (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [Fintype G] [MulSemiringAction G L]

noncomputable def artinVonMangoldt : (G → ℂ) →+ ℕ → ℂ :=
  .mk' (fun χ n => 𝔼 σ, χ σ * frobeniusVonMangoldt L σ n) fun _ _ =>
    funext fun n => by simp [add_mul, Finset.expect_add_distrib]

noncomputable def artinLSeries (χ : G → ℂ) (s : ℂ) : ℂ := ofLogDeriv (artinVonMangoldt L χ) s

omit [Fintype G] in
theorem isBigO_frobeniusVonMangoldt (σ : G) :
    (fun n => (frobeniusVonMangoldt L σ n : ℂ)) =O[⊤] ⇑ArithmeticFunction.vonMangoldt :=
  .of_const_mul_right <| .of_norm_le fun n =>
    (Complex.norm_of_nonneg (frobeniusVonMangoldt_nonneg L σ n)).trans_le
      (frobeniusVonMangoldt_le L σ n)

theorem isBigO_artinVonMangoldt (χ : G → ℂ) :
    artinVonMangoldt L χ =O[⊤] ⇑ArithmeticFunction.vonMangoldt :=
  (Asymptotics.IsBigO.fun_sum fun σ _ => (isBigO_frobeniusVonMangoldt L σ).const_mul_left (χ σ))
    |>.const_mul_left _ |>.congr_left fun _ => (NNRat.smul_def ..).symm

noncomputable def artinPrimeError (χ : G → ℂ) (Q : ℕ) (q u : ℝ) : ℂ :=
  𝔼 σ, χ σ * (primeError (roughPart Q (frobeniusVonMangoldt L σ)) q u * exp (u / 2))

open Mellin in
variable {L} in
theorem hasLaplaceSingularPart_artinPrimeError {χ : G → ℂ} {r : ℤ} (mean : 𝔼 σ, χ σ = r) {f : ℂ → ℂ}
    (eq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) ^ r * artinLSeries L χ s) {Q : ℕ} {q : ℝ} (hq : 1 < q)
    (hQ : (2 * q) ^ 2 ≤ Q) :
    HasLaplaceSingularPart (artinPrimeError L χ Q q)
      (-autocorrelationTransform q * logDeriv f) := by
  let a := roughPart Q (artinVonMangoldt L χ)
  let b (σ : G) := roughPart Q (frobeniusVonMangoldt L σ)
  have a_eq (m) : a m = 𝔼 σ, χ σ * b σ m := by
    by_cases mem : m ∈ (Q + 1).smoothNumbers <;> simp [a, b, mem, artinVonMangoldt]
  have termwise (t : ℝ) (pos : 0 < t) :
      ∑' m : ℕ, a m * autocorrelation q (m / t) = 𝔼 σ,
        χ σ * (∑' m : ℕ, b σ m * autocorrelation q (m / t) : ℝ) := by
    let S := Finset.Iic ⌊2 * q * t⌋₊
    have vanishes (m : ℕ) (hm : m ∉ S) : autocorrelation q (m / t) = 0 := by
      contrapose! hm
      exact Finset.mem_Iic.2 (Nat.le_floor ((div_le_iff₀ pos).1 (le_of_autocorrelation_ne_zero hm)))
    calc _ = ∑ m ∈ S, a m * autocorrelation q (m / t) :=
          tsum_eq_sum (by simp +contextual [vanishes])
      _ = 𝔼 σ, χ σ * (∑ m ∈ S, b σ m * autocorrelation q (m / t) : ℝ) := by
          simp [a_eq, Finset.mul_sum, Finset.expect_sum_comm, Finset.expect_mul, mul_assoc]
      _ = _ := by simp +contextual [tsum_eq_sum (s := S), vanishes]
  let K := autocorrelationTransform q
  have split (u : ℝ) := calc artinPrimeError L χ Q q u
    _ = 𝔼 σ, χ σ * ((∑' m : ℕ, b σ m * autocorrelation q (m / u.exp) : ℝ) - K 1 * (exp u + 1)) := by
        simp [artinPrimeError, primeError, b, K, autocorrelationTransform_one hq]
    _ = ∑' m : ℕ, a m * autocorrelation q (m / u.exp) + -r * (K 1 * exp (1 * u)) +
      -r * K 1 * 1 := by
        simp only [termwise _ u.exp_pos, mul_sub, Finset.expect_sub_distrib,
          ← Finset.expect_mul, mean,
          one_mul]
        ring
  have series := hasLaplaceSingularPart_tsum_mul_autocorrelation (isBigO_artinVonMangoldt L χ) hq hQ
  have pole : HasLaplaceSingularPart (fun u => K 1 * exp (1 * u)) fun s => K s / (s - 1) :=
    .const_mul_exp (differentiable_autocorrelationTransform q) le_rfl
  rw [funext split]
  refine ((series.add_mul _ pole).add_mul _ .one).congr fun s hs => ?_
  calc K s * LSeries (artinVonMangoldt L χ) s + -r * (K s / (s - 1)) + -r * K 1 * 0
      = -K s * (r / (s - 1) - LSeries (artinVonMangoldt L χ) s) := by ring
    _ = -K s * logDeriv f s := by
        rw [logDeriv_eq_of_eq_zpow_mul_ofLogDeriv (isBigO_artinVonMangoldt L χ) eq hs]

theorem artinVonMangoldt_inducedClassFun (H : Subgroup G) [Fintype H] (φ : H → ℂ) :
    artinVonMangoldt L (H.inducedClassFun φ) = artinVonMangoldt L φ := by
  ext n
  exact H.expect_inducedClassFun_mul φ fun σ τ => by rw [frobeniusVonMangoldt_conj]

theorem artinLSeries_zero (s : ℂ) : artinLSeries L (0 : G → ℂ) s = 1 := by
  simp [artinLSeries, ofLogDeriv, LSeries, term]

theorem artinLSeries_add (χ ψ : G → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries L (χ + ψ) s = artinLSeries L χ s * artinLSeries L ψ s := by
  simp only [artinLSeries, map_add, ofLogDeriv_add, isBigO_artinVonMangoldt, hs]

variable (K) [IsGaloisGroup G K L]

theorem artinVonMangoldt_one : artinVonMangoldt L (fun _ : G => 1) =
    fun n => (vonMangoldt K n : ℂ) :=
  funext fun n => by
    simp [artinVonMangoldt, Fintype.expect_eq_sum_div_card, ← ofReal_sum,
      sum_frobeniusVonMangoldt K]

theorem artinLSeries_one {s : ℂ} (hs : 1 < s.re) :
    artinLSeries L (fun _ : G => 1) s = dedekindZeta K s := by
  rw [artinLSeries, artinVonMangoldt_one K, dedekindZeta_eq_ofLogDeriv_vonMangoldt K hs]

open IsGaloisGroup in
variable (G) in
theorem artinVonMangoldt_comp_restrictHom (E : Type*) [Field E] [NumberField E] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] {Γ : Type*} [Group Γ] [Fintype Γ] [MulSemiringAction Γ E]
    [IsGaloisGroup Γ K E] {χ : Γ → ℂ} (hχ : ∀ σ τ, χ (τ * σ * τ⁻¹) = χ σ) :
    artinVonMangoldt L (χ ∘ restrictHom G Γ K E L) = artinVonMangoldt E χ := by
  classical
  set r := restrictHom G Γ K E L
  choose P under using under_surjective (K := K) L
  choose φ hφ using fun v => exists_actsAsPow K G (P v)
  simp only [under] at hφ
  let Q (v) := (P v).under (𝓞 E)
  let t (v) (j : ℕ) := 𝔼 τ : (Q v).asIdeal.inertia Γ, χ (τ * r (φ v) ^ j)
  have mean (v j) : 𝔼 τ : (P v).asIdeal.inertia G, χ (r τ * r (φ v) ^ j) = t v j :=
    Subgroup.expect_comp_of_map_eq (map_restrictHom_inertia K L G E Γ (P v)) (χ <| · * _)
  have upper (n) : 𝔼 σ, χ (r σ) * frobeniusVonMangoldt L σ n = weightedVonMangoldt t n :=
    expect_mul_frobeniusVonMangoldt (by simp [hχ]) fun v =>
      ⟨P v, φ v, under v, hφ v, by simp [mean]⟩
  have lower (n) : 𝔼 σ, χ σ * frobeniusVonMangoldt E σ n = weightedVonMangoldt t n :=
    expect_mul_frobeniusVonMangoldt hχ fun v =>
      ⟨Q v, r (φ v), (P v).under_under.trans (under v), (hφ v).restrictHom K E Γ, fun _ _ _ => rfl⟩
  exact funext fun n => (upper n).trans (lower n).symm

variable {K L}

theorem hasProd_artinLSeries {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) {W : HeightOneSpectrum (𝓞 K) → Submodule ℂ V} (A : ∀ v, End ℂ (W v))
    (frobenius : ∀ v, ∃ (Q : HeightOneSpectrum (𝓞 L)) (σ : G), Q.under (𝓞 K) = v ∧
      ActsAsPow σ (Ideal.absNorm v.asIdeal) Q ∧ W v = ρ.fixedSpace (Q.asIdeal.inertia G) ∧
        ∀ x, (A v x : V) = ρ σ x)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => (LinearMap.det (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) • A v))⁻¹)
      (artinLSeries L ρ.character s) := by
  classical
  choose Q σ under hσ hW hA using frobenius
  obtain rfl := funext hW
  have pow_apply (v) (j : ℕ) (x) : ((A v ^ j) x : V) = ρ (σ v ^ j) x := by
    induction j with
    | zero => simp
    | succ j ih => simp only [pow_succ', map_mul, Module.End.mul_apply, hA, ih]
  have finite_order (v) : IsOfFinOrder (A v) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨orderOf (σ v), orderOf_pos _, by ext x; simp [pow_apply]⟩
  have trace_eq (v) (j : ℕ) : 𝔼 τ : (Q v).asIdeal.inertia G, ρ.character (τ * σ v ^ j) =
      LinearMap.trace ℂ _ (A v ^ j) := by
    simp only [ρ.char_mul_comm (σ v ^ j)]
    simpa [Representation.character] using Representation.expect_trace_mul _ (pow_apply v j)
  obtain ⟨C, norm_le⟩ := Finite.exists_le fun g => ‖ρ.character g‖
  have bounded (v) (j : ℕ) : ‖LinearMap.trace ℂ _ (A v ^ j)‖ ≤ C := by
    grw [← trace_eq, RCLike.norm_expect_le (K := ℂ), norm_le, Fintype.expect_const]
  let t (v) (j : ℕ) := LinearMap.trace ℂ _ (A v ^ j)
  have coeff_eq (n : ℕ) : artinVonMangoldt L ρ.character n = weightedVonMangoldt t n :=
    expect_mul_frobeniusVonMangoldt ρ.char_conj
      fun v => ⟨Q v, σ v, under v, hσ v, fun j _ _ => trace_eq v j⟩
  have local_factor (v : HeightOneSpectrum (𝓞 K)) :
      (LinearMap.det (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) • A v))⁻¹ =
        exp (∑' j : ℕ, t v j * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ j / j) :=
    End.inv_det_one_sub_smul_eq_exp (finite_order v) (norm_absNorm_cpow_neg_lt_one _ hs)
  simp only [local_factor, artinLSeries, funext coeff_eq]
  exact (hasSum_LSeries_weightedVonMangoldt bounded hs).cexp

end NumberField
