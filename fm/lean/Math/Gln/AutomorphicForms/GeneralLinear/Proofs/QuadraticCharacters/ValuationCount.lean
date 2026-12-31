import Gln.AutomorphicForms.GeneralLinear.Proofs.QuadraticCharacters.CongruentDenominator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DirichletNormCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Rq

lemma unit_norm {k : Type} [Field k] [NumberField k] (m : ℕ) (v : Pl k) (hv : (m : 𝓞 k) ∉ v.asIdeal) :
    IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod m) := by
  rw [ZMod.isUnit_iff_coprime]
  refine Nat.coprime_of_dvd fun l hl hlN hlm => hv ?_
  have hne : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hcard : Nat.card (𝓞 k ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI : Finite (𝓞 k ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hne)
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 k ⧸ v.asIdeal) l (by rw [hcard]; exact hlN)
  have hl0 : ((l : 𝓞 k) : 𝓞 k ⧸ v.asIdeal) = 0 := by
    by_contra h0
    have h1 : (l : 𝓞 k ⧸ v.asIdeal) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
    have hx0 : x = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd (by simpa using h) h0
      · exact h
    rw [hx0, addOrderOf_zero] at hx
    exact hl.one_lt.ne' hx.symm
  have hlv : (l : 𝓞 k) ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hl0
  obtain ⟨t, rfl⟩ := hlm
  push_cast
  exact v.asIdeal.mul_mem_right _ hlv

variable {k : Type} [Field k] [NumberField k] (m : ℕ) (χ : DirichletCharacter ℂ m)

def F : Ideal (𝓞 k) →* ℂ where
  toFun I := χ ((Ideal.absNorm I : ℕ) : ZMod m)
  map_one' := by simp
  map_mul' I J := by simp [map_mul]

def cnt (v : Pl k) (x : 𝓞 k) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x} : Ideal (𝓞 k))).factors

theorem prod_int (x : 𝓞 k) (hx : x ≠ 0) :
    (Function.mulSupport fun v : Pl k => F m χ v.asIdeal ^ cnt v x).Finite ∧
      ∏ᶠ v : Pl k, F m χ v.asIdeal ^ cnt v x = χ (((Algebra.norm ℤ x).natAbs : ℕ) : ZMod m) := by
  have hI : Ideal.span {x} ≠ (0 : Ideal (𝓞 k)) := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hx
  have hfin := Ideal.finite_mulSupport hI
  have e : (fun v : Pl k => F m χ v.asIdeal ^ cnt v x) = fun v => F m χ (v.maxPowDividing (Ideal.span {x})) := by
    funext v; rw [HeightOneSpectrum.maxPowDividing, map_pow]; rfl
  constructor
  · rw [e]; exact hfin.subset (Function.mulSupport_comp_subset (map_one _) _)
  · rw [e, ← MonoidHom.map_finprod _ hfin, Ideal.finprod_heightOneSpectrum_factorization hI]
    show χ _ = _
    rw [Ideal.absNorm_span_singleton]

theorem val_int (v : Pl k) (x : 𝓞 k) (hx : x ≠ 0) :
    v.valuation k (algebraMap (𝓞 k) k x) = WithZero.exp (-(cnt v x : ℤ)) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg hx]; rfl

theorem cnt_zero (v : Pl k) (x : 𝓞 k) (hx : x ≠ 0) (h : x ∉ v.asIdeal) : cnt v x = 0 := by
  have h1 : v.valuation k (algebraMap (𝓞 k) k x) = 1 :=
    le_antisymm (v.valuation_le_one x) (not_lt.mp fun hh => h ((v.valuation_lt_one_iff_mem x).mp hh))
  rw [val_int v x hx, WithZero.exp_eq_one] at h1
  omega

theorem ord_div (v : Pl k) (ξ : k) (x y : 𝓞 k) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : algebraMap (𝓞 k) k x = algebraMap (𝓞 k) k y * ξ) :
    -WithZero.log (v.valuation k ξ) = (cnt v x : ℤ) - cnt v y := by
  have hyk : algebraMap (𝓞 k) k y ≠ 0 := by simpa using hy
  have : ξ = algebraMap (𝓞 k) k x / algebraMap (𝓞 k) k y := by rw [h]; field_simp
  rw [this, map_div₀, val_int v x hx, val_int v y hy, ← WithZero.exp_sub, WithZero.log_exp]
  ring

end GeneralLinearForms.Proofs₂.DirichletNormCharacter
