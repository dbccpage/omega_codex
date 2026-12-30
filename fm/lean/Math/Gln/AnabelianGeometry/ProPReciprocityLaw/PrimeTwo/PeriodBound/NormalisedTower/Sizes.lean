import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.NormalisedTower.NormalisedCover
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.SizeFromValuations

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.NormalisedTower

open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Two.Dyadic

variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

theorem isNoetherianRing_polynomialFunctions [FiniteDimensional ℚ K] : IsNoetherianRing (Pol Φ K) := by
  have : NumberField K := {}
  have : IsNoetherianRing (IntegersAwayFrom₂ K 1) := isNoetherianRing_of_surjective (NumberField.RingOfIntegers K) _
    (((algebraMap K ℂ).comp (algebraMap _ K)).codRestrict (IntegersAwayFrom₂ K 1) fun x =>
      mem_localizedIntegers_one_iff.2 ⟨x.1.2, (isIntegral_algebraMap_iff (A := K) (B := ℂ) (x := x.1)).2 x.2⟩) fun x =>
    ⟨⟨⟨x, (mem_localizedIntegers_one_iff.1 x.2).1⟩, (isIntegral_algebraMap_iff (B := ℂ)).1 (mem_localizedIntegers_one_iff.1 x.2).2⟩, rfl⟩
  rw [← pol_range]
  infer_instance

theorem exists_denominator_of_dvd {A : Type} [CommRing A] {R S : Subring A} (le : R ≤ S) [IsDomain R]
    [IsDomain S] [IsNoetherianRing R] [IsIntegrallyClosed R] {a Δ Δ' c : A} {m : ℕ}
    (e : a * Δ ^ m = c * Δ') (ha : a ∈ R) (hΔ : Δ ∈ R) (hc : c ∈ R) (a0 : a ≠ 0) (Δ0 : Δ ≠ 0) :
    ∃ C₀, ∀ C ≥ C₀, ∀ s t : ℕ, ∀ f ∈ S, IsIntegral R (Δ ^ t * f) → IsIntegral R (Δ' ^ s * f) →
      IsIntegral R (Δ ^ (C * s) * f) := by
  let := (Subring.inclusion le).toAlgebra
  have : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (Subring.inclusion_injective le)
  have int (r : R) (u : S) : IsIntegral R (r • u) ↔ IsIntegral R (r.1 * u.1) :=
    (isIntegral_algHom_iff (⟨S.subtype, fun _ => rfl⟩ : S →ₐ[R] A) Subtype.val_injective).symm
  have mem {f} (m : f ∈ R) : IsIntegral R f := isIntegral_algebraMap (x := (⟨f, m⟩ : R))
  obtain ⟨C₁, bound⟩ := exists_denominator_bound (P := R) (a := ⟨a, ha⟩) (Δ := ⟨Δ, hΔ⟩) S
    (fun e => a0 (congrArg Subtype.val e)) fun e => Δ0 (congrArg Subtype.val e)
  refine ⟨C₁ + m, fun C hC s t f hf i i' => ?_⟩
  obtain ⟨C, rfl⟩ := Nat.exists_eq_add_of_le hC
  have := bound s t ⟨(Δ ^ m) ^ s * f, mul_mem (pow_mem (pow_mem (le hΔ) _) _) hf⟩
  simp only [int, SubmonoidClass.coe_pow] at this
  rw [← mul_assoc (a ^ s), ← mul_pow, e, mul_pow, mul_assoc, mul_left_comm (Δ ^ t)] at this
  convert ((mem hΔ).pow (C * s)).mul (this (((mem hc).pow s).mul i') ((((mem hΔ).pow m).pow s).mul i))
    using 1
  ring

theorem exists_denominator (h : Standing K l Φ) : ∃ C₀, ∀ C ≥ C₀, ∀ s f, IsAnalyticOnBase Φ f →
    IsIntegral (RegK Φ K) f → IsIntegral (Pol Φ K) (bd (invertTwo Φ) ^ s * f) →
      IsIntegral (Pol Φ K) (bd Φ ^ (C * s) * f) := by
  have fam := h.isFamily_of_standing
  have le : Pol Φ K ≤ AnalyticFunctionRing fam := pol_le.trans (regularSubring_le_analyticSubring fam)
  have := h.fin
  have := isDomain_of_le_analyticSubring fam le
  have := isDomain_of_le_analyticSubring fam le_rfl
  have := pol_closed h.base
  have := isNoetherianRing_polynomialFunctions (Φ := Φ) (K := K)
  obtain ⟨τ, hτ⟩ := fam.dom.2.1.1
  obtain ⟨D, hD, -⟩ := bd_pol h.base
  rw [map_mul, map_natCast] at hD
  have e : (2 : BaseFunction Φ) ^ cc (invertTwo Φ) * bd Φ ^ (cc (invertTwo Φ) + 1) =
      pol Φ K D ^ cc (invertTwo Φ) * Φ.b ^ cc Φ * bd (invertTwo Φ) := funext fun τ => by
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply, Pi.natCast_apply]
    rw [mul_assoc, baseDenominator_invertTwo_eq (Φ := Φ), ← hD, Pi.mul_apply, Pi.natCast_apply]
    ring
  obtain ⟨C₀, bound⟩ := exists_denominator_of_dvd le e (pow_mem (ofNat_mem _ 2) _) (bd_mem h.base)
    (mul_mem (pow_mem (pol_range.le ⟨D, rfl⟩) _) (pow_mem (natCast_mem _ _) _))
    (fun e => pow_ne_zero (cc (invertTwo Φ)) (two_ne_zero (α := ℂ)) (congrFun e ⟨τ, hτ⟩))
    fun e => bd_ne fam ⟨τ, hτ⟩ (congrFun e _)
  exact ⟨C₀, fun C hC s f an i => (int_clear h.base i).elim fun t => bound C hC s t f an⟩

theorem exists_size (h : Standing K l Φ) : ∃ C, 1 ≤ C ∧ ∀ N (X : Tow Φ K N) Y (L : Localises X Y) s f,
    Y.HasIntegralSize s (Subring.inclusion L.le f) → X.HasIntegralSize (C * s) f := by
  obtain ⟨C₀, denominator⟩ := exists_denominator h
  obtain ⟨C, hC⟩ : ∃ C, C = C₀ + (Φ.b ^ cc Φ + (cc (invertTwo Φ) ^ 2 + 1)) := ⟨_, rfl⟩
  refine ⟨C + 1, by omega, fun N X Y L s f ⟨u, hu, int, growth⟩ => ?_⟩
  let Δ : X.S := ⟨_, X.le (pol_le (bd_mem h.base))⟩
  refine ⟨Δ ^ ((C + 1) * s) * f, rfl,
    denominator _ (by omega) s f (X.an _ f.2) (X.int _ f.2) (by rwa [hu] at int), fun φ => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_extension L.le L.le_saturation (h.isUnit_two Y.le) two_ne_zero φ
  have small : ‖φ Δ‖ ≤ (2 + ‖fun i => φ (X.y i)‖) ^ (cc Φ ^ 2 - 1) := norm_map_bd_le_pow X h.base Δ rfl φ
  have growth : ‖ψ u‖ ≤ (2 + ‖fun i => φ (X.y i)‖) ^ ((cc (invertTwo Φ) ^ 2 + 1) * s) := by
    rw [← hψ]
    exact growth ψ
  have two : 2 ≤ 2 + ‖fun i => φ (X.y i)‖ := le_add_of_nonneg_right (norm_nonneg _)
  generalize 2 + ‖fun i => φ (X.y i)‖ = B at small growth two
  have e : (((2 * Φ.b) ^ cc (invertTwo Φ)) ^ s : ℕ) * Subring.inclusion L.le (Δ ^ s * f) =
      ((Φ.b ^ cc Φ) ^ s : ℕ) * u := Subtype.ext (funext fun τ => by
    change ((_ : ℕ) : ℂ) * (bd Φ τ ^ s * f.1 τ) = (_ : ℕ) * u.1 τ
    rw [show u.1 τ = bd (invertTwo Φ) τ ^ s * f.1 τ from congrFun hu τ]
    push_cast
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, baseDenominator_invertTwo_eq])
  replace e := congrArg (‖ψ ·‖) e
  simp only [map_mul ψ, map_natCast, norm_mul, Complex.norm_natCast] at e
  rw [← RingHom.comp_apply, hψ] at e
  have pos := h.model.odd.pos
  have main : ‖φ (Δ ^ s * f)‖ ≤ (B ^ Φ.b ^ cc Φ) ^ s * B ^ ((cc (invertTwo Φ) ^ 2 + 1) * s) := by
    refine ((le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (Nat.succ_le_of_lt (by positivity)))).trans_eq
      e).trans ?_
    rw [Nat.cast_pow]
    gcongr
    exact le_trans (mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two two _)
  rw [add_one_mul C, pow_add Δ, mul_assoc, map_mul, norm_mul, map_pow, norm_pow]
  grw [small, main]
  simp only [← pow_mul, ← pow_add]
  refine pow_le_pow_right₀ (by linarith) ?_
  grw [Nat.sub_le, ← add_mul, show Φ.b ^ cc Φ + (cc (invertTwo Φ) ^ 2 + 1) ≤ C by omega, ← add_one_mul]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem exists_size_bound_with_derivatives (h : Standing K l Φ) : ∃ C, 1 ≤ C ∧ ∀ N (X : Tow Φ K N) Y (L : Localises X Y) t s f,
    Y.Nice t s (Subring.inclusion L.le f) → X.Nice (C * t) (C * s) f :=
  (exists_size h).imp fun C k => ⟨k.1, fun N X Y L t s f nice β => by
    simpa only [mul_add, mul_assoc] using k.2 N X Y L _ (X.D β f) (nice β)⟩

end MainClauses.AnabelianReciprocity.ProP.Two.NormalisedTower
