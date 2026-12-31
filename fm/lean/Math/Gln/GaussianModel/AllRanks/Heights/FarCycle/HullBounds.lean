import Gln.GaussianModel.AllRanks.ShtukaLowerBound.SubmodularExcess
import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions

namespace Grand.FarCycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Lower Finset

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {X Y Z M X' Y' : Sys Ω} {ε η c Λ : ℝ}

variable [Complete Ω] (r : k.Rich)
include r

theorem covers_factor (x : X.Over k ⊤) (y : Y.Over k ⊤) : Sys.Covers k 0 (X * Y) X := fun M m Λ p => by
  simpa [mul_right_comm] using Sys.hull_le_mul r (x.mul m).source y p

theorem cost_covers_of_lipschitz_bound (x : X.Over k ⊤) (y : Y.Over k ⊤)
    (h : ∀ (h : Cost k), ∀ Λ ≥ 0, (∀ A B : Ω.Sub Unit, h A ≤ h B + Λ * dist A B) → h.sys Y ≤ h.sys X + ε * Λ) : Sys.Covers k ε X Y := fun M m Λ p => by
  rw [hull_mul_eq r p x m, hull_mul_eq r p y m]; linarith [h (excess M r p) Λ p (excess_le_add r p)]

theorem covers_pow (x : X.Over k ⊤) (y : Y.Over k ⊤) (z : Z.Over k ⊤) (c0 : 0 ≤ c) {J : ℕ} (j : 0 < J)
    (h : ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ (p : 0 ≤ Λ), (excess M r p).sys Y ≤ (excess M r p).sys X + c * (excess M r p).sys Z + ε * Λ) :
    Sys.Covers k (c / J + ε) (X * Z ^ J) Y := fun M m Λ p => by
  have o i := (z.pow i).mul m
  obtain ⟨i, lt, le⟩ : ∃ i ∈ range J, (Z ^ (i + 1) * M).hull k Λ - (Z ^ i * M).hull k Λ ≤ Λ / J := exists_le_of_sum_le (by simp; lia) <| by
    rw [sum_range_sub fun i => (Z ^ i * M).hull k Λ, sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    exact (sub_le_self _ (Sys.hull_nonneg p)).trans (Sys.hull_le (o J).source p)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_le lt)
  have a := covers_factor r y (z.pow i) M m Λ p
  have b := covers_factor r (x.mul (z.pow i)) (z.pow d) M m Λ p
  rw [pow_succ', mul_assoc, hull_mul_eq r p z (o i), add_sub_cancel_left] at le
  rw [mul_assoc, hull_mul_eq r p y (o i)] at a
  rw [mul_assoc, hull_mul_eq r p x (o i), mul_assoc X, ← pow_add] at b
  linear_combination a + b + c * le + h _ (o i) Λ p

theorem excess_le_mul (x : X.Over k ⊤) (y : Y.Over k ⊤) (m : M.Over k ⊤) (p : 0 ≤ Λ) : (excess M r p).sys X ≤ (excess M r p).sys (X * Y) := by
  have := covers_factor r x y M m Λ p
  rw [hull_mul_eq r p x m, hull_mul_eq r p (x.mul y) m] at this; linarith

end Grand.FarCycle
