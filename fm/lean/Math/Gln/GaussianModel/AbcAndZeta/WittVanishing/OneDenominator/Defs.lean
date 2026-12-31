import Gln.GaussianModel.AbcAndZeta.WittVanishing.Atlas.Basic
import Gln.ForMathlib.NumberField.House.BallSize
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet NumberField Size

noncomputable section

namespace WittVanishing

variable {F ι : Type} [Field F] [NumberField F]

variable (F ι) in
structure PolynomialSystem where
  (n s k : ℕ)
  denomExponent : ι → ℕ
  u : ι
  relation : ι → MvPolynomial ι (𝓞 F)
  g : ℕ
  denomExponent_mem : ∀ l, denomExponent l ∈ Set.Icc 1 k
  g_pos : 0 < g
  mul_lt : g * denomExponent u < k

namespace PolynomialSystem

variable (D : PolynomialSystem F ι)

abbrev c : ℕ := D.denomExponent D.u

section Exponents

omit [NumberField F]

theorem k_pos : 0 < D.k := D.mul_lt.pos

theorem one_le_k : (1 : ℝ) ≤ D.k := mod_cast D.k_pos

theorem c_pos : 0 < D.c := (D.denomExponent_mem _).1

theorem c_lt : D.c < D.k := (Nat.le_mul_of_pos_left _ D.g_pos).trans_lt D.mul_lt

theorem g_le : D.g ≤ D.k := (Nat.le_mul_of_pos_right _ D.c_pos).trans D.mul_lt.le

end Exponents

abbrev den : MvPolynomial ι (𝓞 F) := X D.u - 1 - D.relation D.u

variable [Fintype ι]

abbrev atlas : Atlas (𝓞 F) ι Unit where
  J := Unit
  den _ := D.den
  chartFamily _ :=
    { ChartIndex := Unit
      CoordIndex := ι
      coord _ l := X (.inl l)
      coordWeight l := D.denomExponent l
      multiplier _ := X (.inl D.u) ^ D.g
      γ := D.g * D.c - 1 }

def HasVanishingChain (N : ℕ) : Prop :=
  ∃ 𝒯 : D.atlas.VanishingChain D.n D.s D.k, N < 𝒯.p ∧ ∀ c a, ∀ g ∈ 𝒯.T a,
    g.v.WittSizeLE 𝒯.K D.n (-(D.k * g.h))
      (eval₂ (baseChange 𝒯.S 𝒯.σ) 𝒯.x (rename .inl (D.relation c)))

structure IsSolution (R : Subring (𝓞 F)) (t : ℕ) (Λ : ℝ) (M : 𝓞 F) (x : ι → F) : Prop where
  relation_mem : ∀ l, D.relation l ∈ smallPolysOver D.k (R.logHouseBall Λ) ι
  numerator : ∀ l, ∃ y ∈ R.logHouseBall (D.denomExponent l * Real.log t + 1),
    t ^ D.denomExponent l * x l = y
  aeval_relation : ∀ c, aeval x (D.relation c) = 0
  mem_ball : M ∈ R.logHouseBall (D.c * Real.log t - 1)
  mul_u : t ^ D.c * x D.u = t ^ D.c + M

end PolynomialSystem

variable (R : Subring (𝓞 F)) (a s n k : ℕ) (Λ : ℝ)

def SystemsHaveVanishingChains (M : 𝓞 F) (t : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (D : PolynomialSystem F ι), Fintype.card ι ≤ a + 1 →
    D.s = s → D.n = n → D.k = k → ∀ x, D.IsSolution R t Λ M x → ∀ N, D.HasVanishingChain N

def HasVanishing (H : ℝ) : Prop :=
  ∀ θ, H ≤ k * θ → ∀ M ∈ R.logHouseBall (k * θ), M ≠ 0 →
    ∃ t : ℕ, Real.log t ∈ Set.Icc θ (2 * θ) ∧ SystemsHaveVanishingChains R a s n k Λ M t

variable {R} in
open Real in
theorem pow_add_mem_logHouseBall {q m : ℕ} {G : 𝓞 F} (hG : G ∈ R.logHouseBall (m * log q - 1)) :
    q ^ m + G ∈ R.logHouseBall (m * log q + 1) := by
  refine ⟨add_mem (pow_mem (natCast_mem R q) m) hG.1, ?_⟩
  grw [logHouse_add_le, hG.2, ← Nat.cast_pow, logHouse_natCast, exp_one_gt_two]
  simp

end WittVanishing
