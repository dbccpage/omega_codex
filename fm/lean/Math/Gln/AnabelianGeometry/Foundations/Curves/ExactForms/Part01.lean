import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Primitive
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem valuation_const_eq_one₄ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (V : C.CurvePlace₂)
    (c : Ω) (hc : c ≠ 0) : V.1.valuation (algebraMap Ω C.F c) = 1 := by
  have h1 : V.1.valuation (algebraMap Ω C.F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap Ω C.F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h3 : V.1.valuation (algebraMap Ω C.F c) * V.1.valuation (algebraMap Ω C.F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  by_contra hlt
  rw [not_le] at hlt
  have : V.1.valuation (algebraMap Ω C.F c) * V.1.valuation (algebraMap Ω C.F c⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le hlt h2
  rw [h3] at this
  exact lt_irrefl _ this

theorem uniformizer_valuation_zpow_injective {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {V : C.CurvePlace₂}
    {τ : C.F} (hτ : B.IsUnif V τ) {m n : ℤ}
    (h : V.1.valuation τ ^ m = V.1.valuation τ ^ n) : m = n := by
  have h0 : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
  have hlt := hτ.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := zpow_lt_zpow_right_of_lt_one₀ (zero_lt_iff.2 h0) hlt hl
    rw [h] at this; exact lt_irrefl _ this
  · have := zpow_lt_zpow_right_of_lt_one₀ (zero_lt_iff.2 h0) hlt hl
    rw [h] at this; exact lt_irrefl _ this

theorem exists_valuation_sub_pow_le_of_deriv {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) (τ : C.F) (hτ : B.IsUnif V τ) (m : ℤ) (f : C.F)
    (hf : V.1.valuation (Δ.dr f) ≤ V.1.valuation τ ^ (-(Δ.K₀ V) - p * m)) :
    ∃ e : C.F, V.1.valuation (f - e ^ p) ≤ V.1.valuation τ ^ (-(p * m)) := by
  have hDe2 := PadicSections.G.Mv.derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hτ0 : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
  have hτpos : 0 < V.1.valuation τ := zero_lt_iff.2 hτ0
  have hτne : τ ≠ 0 := fun h => hτ0 (by rw [h, map_zero])
  have hdτv : V.1.valuation (Δ.dr τ) = V.1.valuation τ ^ (-(Δ.K₀ V)) := Δ.hK V τ hτ
  have hdτ0 : Δ.dr τ ≠ 0 := fun h => by
    rw [h, map_zero] at hdτv; exact zpow_ne_zero _ hτ0 hdτv.symm
  obtain ⟨a, ha, -⟩ := hDe2.2.1 τ hdτ0 f
  have hp0 : 0 < p := hp.pos
  let i0 : Fin p := ⟨0, hp0⟩
  refine ⟨a i0, ?_⟩
  have hsplit : f - a i0 ^ p = ∑ i ∈ Finset.univ.erase i0, a i ^ p * τ ^ (i : ℕ) := by
    rw [ha, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    simp [i0]
  set T : Fin p → C.F := fun i => a i ^ p * (((i : ℕ) : C.F) * τ ^ ((i : ℕ) - 1) * Δ.dr τ) with hT
  have hdap : ∀ x : C.F, Δ.dr (x ^ p) = 0 := fun x => by
    rw [Derivation.leibniz_pow]; simp [CharP.cast_eq_zero]
  have hdf : Δ.dr f = ∑ i, T i := by
    conv_lhs => rw [ha]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, hdap, smul_zero, add_zero, Derivation.leibniz_pow, smul_eq_mul]
    simp only [T, nsmul_eq_mul, smul_eq_mul]
    ring
  have hcast : ∀ i : Fin p, ((i : ℕ) : C.F) = algebraMap Ω C.F ((i : ℕ) : Ω) := fun i => by simp
  have hvT : ∀ i : Fin p, T i ≠ 0 → ∃ n : ℤ,
      V.1.valuation (T i) = V.1.valuation τ ^ ((p : ℤ) * n + ((i : ℕ) : ℤ) - 1 - Δ.K₀ V) ∧
      1 ≤ (i : ℕ) := by
    intro i hi
    have hai : a i ≠ 0 := fun h => hi (by simp [T, h, zero_pow hp.ne_zero])
    have hi0 : ((i : ℕ) : C.F) ≠ 0 := fun h => hi (by simp [T, h])
    have hi1 : 1 ≤ (i : ℕ) := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · exact absurd (by rw [h, Nat.cast_zero]) hi0
      · exact h
    obtain ⟨D, hD⟩ := CapCntZ.div_exists hC.1 hai
    refine ⟨D V, ?_, hi1⟩
    have hiΩ : ((i : ℕ) : Ω) ≠ 0 := fun h => hi0 (by rw [hcast, h, map_zero])
    have hv1 := valuation_const_eq_one₄ V _ hiΩ
    rw [← hcast] at hv1
    simp only [T, map_mul, map_pow, hD V τ hτ, hv1, hdτv, one_mul]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hτ0, ← zpow_add₀ hτ0]
    congr 1
    push_cast [hi1]
    ring
  have key : ∀ i, V.1.valuation (T i) ≤ V.1.valuation (Δ.dr f) := by
    intro i
    by_cases hi : T i = 0
    · rw [hi, map_zero]; exact zero_le
    set S := Finset.univ.filter fun j => T j ≠ 0 with hS
    have hiS : i ∈ S := by simp [hS, hi]
    obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S (fun j => V.1.valuation (T j)) ⟨i, hiS⟩
    have hj0 : T j ≠ 0 := by simpa [hS] using hjS
    have hvj : V.1.valuation (T j) ≠ 0 := by simpa using hj0
    have hsum : V.1.valuation (∑ l, T l) = V.1.valuation (T j) := by
      refine Valuation.map_sum_eq_of_lt _ (Finset.mem_univ j) fun l hl => ?_
      have hlj : l ≠ j := by simpa using hl
      by_cases hl0 : T l = 0
      · rw [hl0, map_zero]; exact zero_lt_iff.2 hvj
      have hlS : l ∈ S := by simp [hS, hl0]
      refine lt_of_le_of_ne (hjmax l hlS) fun heq => hlj ?_
      obtain ⟨n, hn, hl1⟩ := hvT l hl0
      obtain ⟨n', hn', hj1⟩ := hvT j hj0
      rw [hn, hn'] at heq
      have he := uniformizer_valuation_zpow_injective hτ heq
      have hdvd : (p : ℤ) ∣ ((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) := ⟨n - n', by linarith⟩
      have hab : |((j : ℕ) : ℤ) - ((l : ℕ) : ℤ)| < p := by
        rw [abs_lt]; constructor <;> omega
      have h0 := Int.eq_zero_of_abs_lt_dvd hdvd hab
      exact Fin.ext (by omega)
    rw [hdf, hsum]
    exact hjmax i hiS
  have hb : ∀ i ∈ Finset.univ.erase i0, V.1.valuation (a i ^ p * τ ^ (i : ℕ)) ≤
      V.1.valuation τ ^ (-(p * m)) := by
    intro i hi
    have hii : i ≠ i0 := Finset.ne_of_mem_erase hi
    have hi1 : 1 ≤ (i : ℕ) := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · exact absurd (Fin.ext h) hii
      · exact h
    have hiΩ : ((i : ℕ) : Ω) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff Ω p]
      exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by have := i.2; omega)
    have hv1 := valuation_const_eq_one₄ V _ hiΩ
    rw [← hcast] at hv1
    have hTi := (key i).trans hf
    have hTeq : V.1.valuation (T i) =
        V.1.valuation (a i ^ p * τ ^ ((i : ℕ) - 1)) * V.1.valuation τ ^ (-(Δ.K₀ V)) := by
      simp only [T, map_mul, hv1, hdτv, one_mul, mul_assoc]
    have hpow : τ ^ (i : ℕ) = τ ^ ((i : ℕ) - 1) * τ := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow, ← mul_assoc, map_mul]
    have hA : V.1.valuation (a i ^ p * τ ^ ((i : ℕ) - 1)) ≤ V.1.valuation τ ^ (-(p * m)) := by
      rw [hTeq] at hTi
      have hq : V.1.valuation τ ^ (-(Δ.K₀ V) - p * m) =
          V.1.valuation τ ^ (-(p * m)) * V.1.valuation τ ^ (-(Δ.K₀ V)) := by
        rw [← zpow_add₀ hτ0]; congr 1; ring
      rw [hq] at hTi
      exact le_of_mul_le_mul_right hTi (zpow_pos hτpos _)
    calc V.1.valuation (a i ^ p * τ ^ ((i : ℕ) - 1)) * V.1.valuation τ
        ≤ V.1.valuation (a i ^ p * τ ^ ((i : ℕ) - 1)) * 1 := by
          gcongr; exact hτ.1.le
      _ ≤ V.1.valuation τ ^ (-(p * m)) := by rw [mul_one]; exact hA
  rw [hsplit]
  exact Valuation.map_sum_le _ hb

end PadicSections.G
