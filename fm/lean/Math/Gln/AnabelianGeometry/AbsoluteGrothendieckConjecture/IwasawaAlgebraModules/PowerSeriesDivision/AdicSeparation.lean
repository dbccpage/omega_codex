import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs
import Mathlib.RingTheory.AdicCompletion.Functoriality

namespace AbsoluteGrothendieck.IwasawaAlgebraModules.PowerSeriesDivision₂
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt IsLocalRing
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def divMk {h : ℕ} (y : (Fin h →₀ ℕ) → ℤ_[p]) : padicIntMvPowerSeries p h := y

theorem div_coeff_mk {h : ℕ} (y : (Fin h →₀ ℕ) → ℤ_[p]) (K : Fin h →₀ ℕ) :
    coeff K (divMk p y) = y K :=
  rfl

theorem div_mem_self (n : ℕ) (a : ℤ_[p]) :
    a ∈ (maximalIdeal ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] ℤ_[p]) ↔ (p : ℤ_[p]) ^ n ∣ a := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, Submodule.mem_top, rfl⟩

theorem div_mem_pi {ι : Type} (n : ℕ) (x : ι → ℤ_[p]) :
    x ∈ (maximalIdeal ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] (ι → ℤ_[p])) ↔
      ∀ i, (p : ℤ_[p]) ^ n ∣ x i := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩ i
    exact ⟨y i, rfl⟩
  · intro hx
    choose y hy using hx
    exact ⟨y, Submodule.mem_top, funext fun i => (hy i).symm⟩

theorem div_mem_ps {h : ℕ} (n : ℕ) (x : padicIntMvPowerSeries p h) :
    x ∈ (maximalIdeal ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] (padicIntMvPowerSeries p h)) ↔
      ∀ K, (p : ℤ_[p]) ^ n ∣ coeff K x := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩ K
    rw [coeff_smul]
    exact ⟨_, rfl⟩
  · intro hx
    choose y hy using hx
    refine ⟨divMk p y, Submodule.mem_top, ?_⟩
    ext K
    rw [coeff_smul, div_coeff_mk]
    exact (hy K).symm

instance div_prec {ι : Type} : IsPrecomplete (maximalIdeal ℤ_[p]) (ι → ℤ_[p]) where
  prec' f hf := by
    have h1 : ∀ i, ∃ L : ℤ_[p], ∀ n,
        f n i ≡ L [SMOD ((maximalIdeal ℤ_[p]) ^ n • ⊤ : Submodule ℤ_[p] ℤ_[p])] := by
      intro i
      refine IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal ℤ_[p]) ℤ_[p]) (f := fun n => f n i) fun {m n} hmn => ?_
      have := hf hmn
      rw [SModEq.sub_mem, div_mem_pi] at this
      rw [SModEq.sub_mem, div_mem_self]
      exact this i
    choose L hL using h1
    refine ⟨L, fun n => ?_⟩
    rw [SModEq.sub_mem, div_mem_pi]
    intro i
    have := hL i n
    rw [SModEq.sub_mem, div_mem_self] at this
    exact this

theorem div_haus (h : ℕ) : IsHausdorff (maximalIdeal ℤ_[p]) (padicIntMvPowerSeries p h) where
  haus' x hx := by
    ext K
    rw [map_zero]
    refine IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal ℤ_[p]) ℤ_[p]) (coeff K x) fun n => ?_
    have := hx n
    rw [SModEq.sub_mem, sub_zero, div_mem_ps] at this
    rw [SModEq.sub_mem, sub_zero, div_mem_self]
    exact this K

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.PowerSeriesDivision₂
