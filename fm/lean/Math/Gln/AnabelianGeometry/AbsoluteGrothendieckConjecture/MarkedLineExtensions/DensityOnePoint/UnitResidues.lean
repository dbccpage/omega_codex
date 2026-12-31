import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.CoordinatesUnits

namespace AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity WithZero
noncomputable section

variable {k : Type} [Field k] [NumberField k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {ε : ℕ+ → Kb k} {m : ℕ}
  {x : Fin (m + 3) → E} {K : Type} [Field K] [Algebra k K] {y : Fin (m + 2) → K}
  {d : Fin (m + 2) → Fin (m + 2) → Hat k} {v : HeightOneSpectrum (𝓞 k)}
  {w : Valuation K (WithZero (Multiplicative ℤ))}

theorem uu_eq_sub (y : Fin (m + 2) → K) (i j : Fin (m + 2)) : uu y i j = uu y 0 j - uu y 0 i := by
  simp only [uu]; rw [← sub_div]; ring_nf

theorem exists_integer_residue_coordinate (hI : Imm v K w) (hy : Function.Injective y) (hW : ∀ j : Fin (m + 2), 0 < j → w (uu y 0 j) = 1)
    (j : Fin (m + 2)) : ∃ a : 𝓞 k, (j = 0 → a = 0) ∧ (j = 1 → a = 1) ∧
      w (uu y 0 j - algebraMap k K (a : k)) < 1 := by
  by_cases h0 : j = 0
  · subst h0; exact ⟨0, fun _ => rfl, fun h => absurd h.symm (by simp), by simp [uu]⟩
  by_cases h1 : j = 1
  · subst h1
    have : uu y 0 1 = 1 := div_self (sub_ne_zero.2 (hy.ne (by simp)))
    exact ⟨1, fun h => absurd h h0, fun _ => rfl, by simp [this]⟩
  obtain ⟨a, ha⟩ := hI.2 _ (hW j (Fin.pos_iff_ne_zero.2 h0)).le
  exact ⟨a, fun h => absurd h h0, fun h => absurd h h1, ha⟩

theorem exists_valuation_mul_pow_sub_lt_one (hL : EigenbasisWeightCount) (he : Eps ε) (hM : Mark pr x) (hy : Function.Injective y) (hd : Dcl pr ε x d)
    (hI : Imm v K w) (i j : Fin (m + 2)) (hij : i < j) (hW : w (uu y i j) = 1) (T : k)
    (hT : w (uu y i j - algebraMap k K T) < 1) (M : ℕ+) (hN : (M : ℕ) + 1 = Ideal.absNorm v.asIdeal)
    (hl : Line pr ε x K y M 1) :
    ∃ z : kˣ, v.valuation k (((d i j).1 M * z ^ (M : ℕ) : kˣ) - T) < 1 := by
  rw [← Nat.cast_one] at hl
  obtain ⟨Z, hZ, s, -, hs1, -, e⟩ := re_all hL he hM hy hd M 1 hl i j hij
  rw [hs1 rfl, one_mul, pow_one] at e
  obtain ⟨c, hc⟩ := HeightOneSpectrum.valuation_surjective (K := k) v (w Z)
  have hZ0 : w Z ≠ 0 := (Valuation.ne_zero_iff w).2 hZ
  have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact hZ0 hc.symm
  have hC0 : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc0
  set U := Z * (algebraMap k K c)⁻¹ with hU
  have hwU : w U = 1 := by
    rw [hU, Valuation.map_mul, map_inv₀, hI.1, hc, mul_inv_cancel₀ hZ0]
  have hf := fermat_valuation_pow_sub_one_lt_one hI hwU hN
  refine ⟨(Units.mk0 c hc0)⁻¹, ?_⟩
  rw [← hI.1]
  have e2 : algebraMap k K ((((d i j).1 M * (Units.mk0 c hc0)⁻¹ ^ (M : ℕ) : kˣ) : k) - T) =
      uu y i j * (U ^ (M : ℕ) - 1) + (uu y i j - algebraMap k K T) := by
    rw [map_sub, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul,
      map_pow, map_inv₀, e, hU, mul_pow]
    ring
  rw [e2]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hT)
  rwa [Valuation.map_mul, hW, one_mul]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
