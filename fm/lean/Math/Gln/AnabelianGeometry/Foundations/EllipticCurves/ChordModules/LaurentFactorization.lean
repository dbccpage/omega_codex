import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LaurentUnitCriterion
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section D
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

def HasNoNegativeCoeffs (x : K) : Prop := ∀ j i, i < 0 → L.co x j i = 0

theorem hasNoNegativeCoeffs_mul {x y : K} (hx : HasNoNegativeCoeffs L x) (hy : HasNoNegativeCoeffs L y) : HasNoNegativeCoeffs L (x * y) := by
  intro j n hn
  refine (L.mu x y j n).unique ?_
  convert hasSum_zero with i
  by_cases hi : i < 0
  · rw [hx j i hi, zero_mul]
  · rw [hy j (n - i) (by omega), mul_zero]

theorem discMonomial_mul_discMonomial (a b : Fin (r + 1) → ℤ) :
    DiscMonomial₃ L a * DiscMonomial₃ L b = DiscMonomial₃ L (a + b) := by
  apply laurent_eq_of_coeff_eq L
  funext j n
  rw [coeff_mul_discMonomial, coeff_discMonomial₄, coeff_discMonomial₄]
  dsimp only
  rw [Pi.single_apply, Pi.single_apply, Pi.add_apply]
  by_cases h : n = a j + b j
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

theorem exists_inverse_Ps_norm_le_one (w : K) (hw : HasNoNegativeCoeffs L w) (h0 : ∀ j, ∃ v, L.co w j 0 * v = 1 ∧ ‖v‖ ≤ 1)
    (h1 : ∀ j i, ‖L.co w j i‖ ≤ 1) : ∃ y, HasNoNegativeCoeffs L y ∧ w * y = 1 ∧ ‖y‖ ≤ 1 := by
  choose v hv hvn using h0
  let u : ∀ j, Sˣ := fun j => ⟨L.co w j 0, v j, hv j, by rw [mul_comm]; exact hv j⟩
  let φ : Fin (r + 1) → PowerSeries S := fun j => PowerSeries.mk fun n => L.co w j n
  let ψ : Fin (r + 1) → PowerSeries S := fun j => PowerSeries.invOfUnit (φ j) (u j)
  have hψ : ∀ j n, ‖PowerSeries.coeff n (ψ j)‖ ≤ 1 := by
    intro j n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [PowerSeries.coeff_invOfUnit]
      split_ifs with hn
      · exact hvn j
      · refine (norm_mul_le _ _).trans (mul_le_one₀ (by rw [norm_neg]; exact hvn j) (norm_nonneg _) ?_)
        refine ultrametric_norm_finset_sum_le₂ L.ul.1 _ _ 1 zero_le_one fun x _ => ?_
        split_ifs with hx
        · refine (norm_mul_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) (ih x.2 hx))
          simp only [φ, PowerSeries.coeff_mk]
          exact h1 j _
        · simp
  let fv : LaurentCoefficientFamily r S := fun j i => if 0 ≤ i then PowerSeries.coeff i.toNat (ψ j) else 0
  have hcv : L.co (L.of fv) = fv := by
    refine laurent_coeff_of_eq L fv ⟨1, fun j i => ?_⟩ fun j => tendsto_atBot_zero_of_eq_zero_below _ 0 fun i hi => ?_
    · simp only [fv]; split_ifs
      · exact hψ j _
      · simp
    · simp only [fv]; rw [if_neg (by omega)]
  refine ⟨L.of fv, fun j i hi => by rw [hcv]; simp only [fv]; rw [if_neg (by omega)], ?_, ?_⟩
  · apply laurent_eq_of_coeff_eq L
    funext j n
    rw [laurent_coeff_one]
    have h := L.mu w (L.of fv) j n
    rw [hcv] at h
    refine h.unique ?_
    by_cases hn : n < 0
    · rw [if_neg (by omega)]
      convert hasSum_zero with i
      simp only [fv]
      by_cases hi : i < 0
      · rw [hw j i hi, zero_mul]
      · rw [if_neg (by omega), mul_zero]
    · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by omega⟩
      have hs : HasSum (fun i : ℤ => L.co w j i * fv j (N - i))
          (∑ b ∈ (Finset.range (N + 1)).map Nat.castEmbedding, L.co w j b * fv j (N - b)) :=
        hasSum_sum_of_ne_finset_zero (fun i hi => by
          simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, not_exists, not_and] at hi
          simp only [fv]
          by_cases ha : i < 0
          · rw [hw j i ha, zero_mul]
          · rw [if_neg, mul_zero]
            intro hb
            obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k := ⟨i.toNat, by omega⟩
            exact hi k (by omega) rfl)
      convert hs using 1
      rw [Finset.sum_map]
      have hsum : ∑ x ∈ Finset.range (N + 1), L.co w j (Nat.castEmbedding x) * fv j (N - Nat.castEmbedding x) =
          PowerSeries.coeff N (φ j * ψ j) := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        simp only [Nat.castEmbedding_apply, fv, φ, PowerSeries.coeff_mk]
        rw [if_pos (by omega)]
        have : ((N : ℤ) - k).toNat = N - k := by omega
        rw [this]
      rw [hsum, PowerSeries.mul_invOfUnit (φ j) (u j) (by simp [φ, u]), PowerSeries.coeff_one]
      by_cases hN : N = 0
      · simp [hN]
      · rw [if_neg hN, if_neg (by omega)]
  · exact (L.nr _ 1 zero_le_one).2 fun j i => by
      rw [hcv]; simp only [fv]; split_ifs
      · exact hψ j _
      · simp

theorem exists_monomial_unit_factorization (hK : IsCompleteUltrametricRing K) (z : K) (N : Fin (r + 1) → ℤ) (ρ' : ℝ) (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1)
    (h0 : ∀ j, ∃ v, L.co z j (N j) * v = 1 ∧ ‖v‖ ≤ 1) (h1 : ∀ j i, ‖L.co z j i‖ ≤ 1)
    (h2 : ∀ j i, i < N j → ‖L.co z j i‖ ≤ ρ') :
    ∃ β βi w : K, z = DiscMonomial₃ L N * β * w ∧ HasNoNegativeCoeffs L β ∧ HasNoNegativeCoeffs L βi ∧ β * βi = 1 ∧
      ‖β‖ ≤ 1 ∧ ‖βi‖ ≤ 1 ∧ ‖w - 1‖ ≤ ρ' := by
  set w0 := z * DiscMonomial₃ L (-N)
  have hc : ∀ j i, L.co w0 j i = L.co z j (i + N j) := by
    intro j i
    rw [coeff_mul_discMonomial, Pi.neg_apply, sub_neg_eq_add]
  have hrg := fun j => ((L.rg (L.co w0)).1 ⟨w0, rfl⟩).2 j
  let fp : LaurentCoefficientFamily r S := fun j i => if 0 ≤ i then L.co w0 j i else 0
  let fm : LaurentCoefficientFamily r S := fun j i => if i < 0 then L.co w0 j i else 0
  have hcp : L.co (L.of fp) = fp := by
    refine laurent_coeff_of_eq L fp ⟨1, fun j i => ?_⟩ fun j => tendsto_atBot_zero_of_eq_zero_below _ 0 fun i hi => ?_
    · simp only [fp]; split_ifs
      · rw [hc]; exact h1 j _
      · simp
    · simp only [fp]; rw [if_neg (by omega)]
  have hcm : L.co (L.of fm) = fm := by
    refine laurent_coeff_of_eq L fm ⟨1, fun j i => ?_⟩ fun j => ?_
    · simp only [fm]; split_ifs
      · rw [hc]; exact h1 j _
      · simp
    · refine (hrg j).congr' (Filter.eventually_atBot.2 ⟨-1, fun i hi => ?_⟩)
      simp only [fm]; rw [if_pos (by omega)]
  have hw : w0 = L.of fp + L.of fm := by
    apply laurent_eq_of_coeff_eq L
    funext j i
    rw [map_add, Pi.add_apply, Pi.add_apply, hcp, hcm]
    simp only [fp, fm]
    split_ifs <;> first | omega | simp
  obtain ⟨y, hyp, hy, hyn⟩ := exists_inverse_Ps_norm_le_one L (L.of fp)
    (fun j i hi => by rw [hcp]; simp only [fp]; rw [if_neg (by omega)])
    (fun j => by rw [hcp]; simp only [fp]; rw [if_pos le_rfl, hc, zero_add]; exact h0 j)
    (fun j i => by rw [hcp]; simp only [fp]; split_ifs
                   · rw [hc]; exact h1 j _
                   · simp)
  have hmn : ‖L.of fm‖ ≤ ρ' := (L.nr _ ρ' hρ0).2 fun j i => by
    rw [hcm]; simp only [fm]; split_ifs with hi
    · rw [hc]; exact h2 j _ (by omega)
    · simpa using hρ0
  refine ⟨L.of fp, y, 1 + y * L.of fm, ?_, fun j i hi => by rw [hcp]; simp only [fp]; rw [if_neg (by omega)],
    hyp, hy, (L.nr _ 1 zero_le_one).2 fun j i => by
      rw [hcp]; simp only [fp]; split_ifs
      · rw [hc]; exact h1 j _
      · simp, hyn, ?_⟩
  · have hz : z = w0 * DiscMonomial₃ L N := by
      rw [mul_assoc, mul_comm (DiscMonomial₃ L (-N)), discMonomial_mul_neg, mul_one]
    rw [hz, hw]
    linear_combination -(DiscMonomial₃ L N * L.of fm) * hy
  · rw [add_sub_cancel_left]
    exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg y, norm_nonneg (L.of fm)])
end D

end PadicSections.G.LocalCurveModels
