import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Defs
import Gln.AbelianVarieties.ThetaFunctions.Galois.TorsionDefs
import Gln.AbelianVarieties.ThetaFunctions.Ramification.Part01

namespace ThetaAlgebraization.WAll

open Complex AnalyticThetaSeries AnalyticThetaSeries.K Five Polynomial Matrix

theorem disc {q : ℕ} [Fact q.Prime] (ε : Qb →+* PadicAlgCl q) (K : Fld) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K Qb)
  obtain ⟨π, hπ⟩ := (ArithmeticLemmas.prime j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((ArithmeticLemmas.prime j).valuation K w), ?_⟩⟩
  · rw [← ArithmeticLemmas.val_le_one_iff, map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact ArithmeticLemmas.norm_eq_zpow j hπ hw

section
variable {n : Type}

theorem mem_integralVectors2_iff_exists_intCast {a : RationalVectorPair n} : a ∈ IntegralVectors₂ n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem re_inj : Function.Injective (ThetaAlgebraization.re : RationalVectorPair n → V n) := fun a b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem re_lat {a : RationalVectorPair n} : a ∈ IntegralVectors₂ n ↔ ∃ l, ThetaAlgebraization.re a = lat l :=
  mem_integralVectors2_iff_exists_intCast.trans (exists_congr fun l => by
    rw [← re_inj.eq_iff]
    exact Eq.congr_right (by ext <;> simp [ThetaAlgebraization.re, lat]))

theorem re_rat {x : V n} (h : IsRat x) : ∃ a, ThetaAlgebraization.re a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [ThetaAlgebraization.re, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [ThetaAlgebraization.re, ← this, m0]

variable [Fintype n]

theorem exists_den (a : RationalVectorPair n) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ IntegralVectors₂ n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem exists_int_sy_and_dotProduct {a b : RationalVectorPair n} (ha : a ∈ IntegralVectors₂ n) (hb : b ∈ IntegralVectors₂ n) :
    ∃ s t : ℤ, sy a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := mem_integralVectors2_iff_exists_intCast.1 ha
  obtain ⟨y, rfl⟩ := mem_integralVectors2_iff_exists_intCast.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by simp [sy, dotProduct], by simp [dotProduct]⟩

end

variable {σ : RingAut ℂ} {M : ℕ}
end ThetaAlgebraization.WAll
