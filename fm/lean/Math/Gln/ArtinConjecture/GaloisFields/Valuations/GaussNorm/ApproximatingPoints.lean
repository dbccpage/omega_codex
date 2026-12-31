import Gln.ArtinConjecture.GaloisFields.Valuations.GaussNorm.MonomialOrder
set_option autoImplicit false
noncomputable section
open MvPowerSeries Filter Topology
namespace ArtinGaloisProofs.F8A_gauss

section points
variable (p : ℕ) [Fact p.Prime] {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W]
  [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
  {K : Type} [Field K] [IsAlgClosed K] [Algebra W K] (v : Valuation K NNReal)

omit [IsDomain W] [IsDiscreteValuationRing W] [CharZero W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
  [IsAlgClosed K] in
theorem v_unit (hvW : ∀ w : W, v (algebraMap W K w) ≤ 1) (u : W) (hu : IsUnit u) : v (algebraMap W K u) = 1 := by
  obtain ⟨u, rfl⟩ := hu
  refine le_antisymm (hvW _) ?_
  have h1 : v (algebraMap W K ↑u) * v (algebraMap W K ↑u⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  by_contra H
  rw [not_le] at H
  have := mul_lt_one_of_lt_of_le H (hvW (↑u⁻¹ : W))
  rw [h1] at this
  exact lt_irrefl _ this

omit [IsAdicComplete (IsLocalRing.maximalIdeal W) W] [IsAlgClosed K] in
theorem exists_unif (hpW : (p : W) ∈ IsLocalRing.maximalIdeal W) (hvp : v (p : K) = (p : NNReal)⁻¹)
    (hvW : ∀ w : W, v (algebraMap W K w) ≤ 1) :
    ∃ ϖ : W, ϖ ∈ IsLocalRing.maximalIdeal W ∧ (∀ c ∈ IsLocalRing.maximalIdeal W, ϖ ∣ c) ∧
      v (algebraMap W K ϖ) < 1 ∧ ϖ ≠ 0 ∧ ∃ (n : ℕ) (u : Wˣ), ϖ ^ n * u = p := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hmax : IsLocalRing.maximalIdeal W = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hp0 : (p : W) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hp0 hϖ
  obtain ⟨u, hu⟩ := hn.symm
  refine ⟨ϖ, by rw [hmax]; exact Ideal.mem_span_singleton_self _, fun c hc => by
    rw [hmax] at hc; exact Ideal.mem_span_singleton.1 hc, ?_, hϖ.ne_zero, n, u, hu⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hu
    exact (IsLocalRing.mem_maximalIdeal _).1 hpW (hu ▸ u.isUnit)
  have hv : v (algebraMap W K ϖ) ^ n = (p : NNReal)⁻¹ := by
    rw [← hvp, ← map_natCast (algebraMap W K), ← hu, map_mul, map_mul, map_pow, map_pow,
      v_unit v hvW _ u.isUnit, mul_one]
  by_contra H
  rw [not_lt] at H
  have := one_le_pow₀ (n := n) H
  rw [hv] at this
  have h1 : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact absurd this (not_le.2 (inv_lt_one_of_one_lt₀ h1))

variable {e : ℕ}

def NN (e j : ℕ) : ℕ := e * (j + 1) + 1

theorem nn_le (i : Fin e) (j : ℕ) : nn i j + 1 ≤ NN e j := by
  simp only [nn, NN]
  have : i.val + 1 ≤ e := i.isLt
  have := Nat.mul_le_mul_right (j + 1) this
  omega

omit [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] in
theorem exists_prim (hvp : v (p : K) = (p : NNReal)⁻¹) (N : ℕ) : ∃ ζ : K, IsPrimitiveRoot ζ (p ^ N) := by
  have hp : (p : K) ≠ 0 := by
    intro h; rw [h, map_zero] at hvp
    exact (inv_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : NNReal) ≠ 0)) hvp.symm
  have : NeZero ((p ^ N : ℕ) : K) := ⟨by push_cast; exact pow_ne_zero _ hp⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot K (p ^ N)

end points


section points2
variable (p : ℕ) [Fact p.Prime] {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W]
  [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
  {K : Type} [Field K] [IsAlgClosed K] [Algebra W K] (v : Valuation K NNReal)
variable {e : ℕ}

def aS (k : Fin e → ℕ) : Fin e → MvPowerSeries Unit W := fun i => ((1 + PowerSeries.X) ^ k i - 1 : PowerSeries W)

omit [IsDomain W] [IsDiscreteValuationRing W] [CharZero W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] in
theorem aS_hasSubst (k : Fin e → ℕ) : HasSubst (aS (W := W) k) :=
  hasSubst_of_constantCoeff_zero fun i => by
    change PowerSeries.constantCoeff ((1 + PowerSeries.X) ^ k i - 1 : PowerSeries W) = 0
    simp

theorem points (hpW : (p : W) ∈ IsLocalRing.maximalIdeal W) (hvp : v (p : K) = (p : NNReal)⁻¹)
    (hvW : ∀ w : W, v (algebraMap W K w) ≤ 1) :
    ∃ φ : ℕ → (MvPowerSeries (Fin e) W →+* K),
      (∀ j w, φ j (MvPowerSeries.C w) = algebraMap W K w) ∧
      (∀ j i, IsOfFinOrder (1 + φ j (X i))) ∧
      (∀ j i, v (φ j (X i)) < 1) ∧
      (∀ j a, v (φ j a) ≤ 1) ∧
      ∀ a : MvPowerSeries (Fin e) W, (∃ β, IsUnit (coeff β a)) →
        Tendsto (fun j => ((v (φ j a) : NNReal) : ℝ)) atTop (𝓝 1) := by
  choose ζ hζ using fun j => exists_prim p v hvp (NN e j)
  have hy : ∀ j, (1 + (ζ j - 1)) ^ (p ^ NN e j) = 1 := fun j => by
    rw [add_sub_cancel]; exact (hζ j).pow_eq_one
  let k : ℕ → Fin e → ℕ := fun j i => p ^ (NN e j - (nn i j + 1))
  let φ : ℕ → (MvPowerSeries (Fin e) W →+* K) := fun j =>
    ((evT p hpW (NN e j) (ζ j - 1) (hy j)).comp (substAlgHom (aS_hasSubst (k j)))).toRingHom
  have hφX : ∀ j i, φ j (X i) = ζ j ^ k j i - 1 := fun j i => by
    change evT p hpW (NN e j) (ζ j - 1) (hy j) (substAlgHom (aS_hasSubst (k j)) (X i)) = _
    rw [substAlgHom_X]
    change evT p hpW (NN e j) (ζ j - 1) (hy j) ((1 + PowerSeries.X) ^ k j i - 1) = _
    rw [map_sub, map_pow, map_add, map_one, evalPowerSeries_X, add_sub_cancel]
  have hprim : ∀ j (i : Fin e), IsPrimitiveRoot (ζ j ^ k j i) (p ^ (nn i j + 1)) := fun j i => by
    have h := (hζ j).pow_of_dvd (p := p ^ (NN e j - (nn i j + 1))) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (pow_dvd_pow _ (Nat.sub_le _ _))
    rwa [Nat.pow_div (Nat.sub_le _ _) (Fact.out : p.Prime).pos, Nat.sub_sub_self (nn_le i j)] at h
  have hvX : ∀ j i, ((v (φ j (X i)) : NNReal) : ℝ) = tt p (nn i j) := fun j i => by
    rw [hφX]; exact v_prim_eq_tt v p hvp _ (hprim j i)
  have hC : ∀ j w, φ j (MvPowerSeries.C w) = algebraMap W K w := fun j w => by
    have : (MvPowerSeries.C w : MvPowerSeries (Fin e) W) = algebraMap W (MvPowerSeries (Fin e) W) w := by
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [this]
    exact AlgHom.commutes _ w
  have hle : ∀ j a, v (φ j a) ≤ 1 := fun j a => by
    refine valuation_evalPowerSeries_le_one p hpW (NN e j) (ζ j - 1) (hy j) v ?_ hvW _
    refine le_trans (Valuation.map_sub v _ _) (max_le ?_ (by rw [map_one]))
    exact (v_eq_one_of_pow v (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (hζ j).pow_eq_one).le
  obtain ⟨ϖ, -, hϖ, hϖv, -⟩ := exists_unif p v hpW hvp hvW
  refine ⟨φ, hC, fun j i => ?_, fun j i => ?_, hle, fun a ⟨β, hβ⟩ =>
    gauss_tendsto p v φ hle hC hvX (v_unit v hvW) ϖ hϖ hϖv a β hβ⟩
  · rw [hφX, add_sub_cancel]
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos (Fact.out : p.Prime).pos _, (hprim j i).pow_eq_one⟩
  · rw [← NNReal.coe_lt_coe, hvX, NNReal.coe_one]; exact tt_lt_one p _

end points2

end ArtinGaloisProofs.F8A_gauss
