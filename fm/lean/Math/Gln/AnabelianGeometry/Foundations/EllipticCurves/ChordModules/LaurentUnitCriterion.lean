import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section D
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

theorem ultrametric_norm_finset_sum_le₂ (hS : IsUltrametricDist S) {ι : Type} (s : Finset ι) (g : ι → S) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i ∈ s, ‖g i‖ ≤ c) : ‖∑ i ∈ s, g i‖ ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem laurent_coeff_of_eq (f : LaurentCoefficientFamily r S) (hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M)
    (ht : ∀ j, Tendsto (f j) atBot (nhds 0)) : L.co (L.of f) = f :=
  epsilon_spec ((L.rg f).2 ⟨hb, ht⟩)

theorem laurent_eq_of_coeff_eq {x y : K} (h : L.co x = L.co y) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 (fun j i => by rw [map_sub, h, sub_self]; simp)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

theorem laurent_coeff_one (j : Fin (r + 1)) (i : ℤ) : L.co 1 j i = if i = 0 then 1 else 0 := by
  have := L.cs 1 j i
  rwa [map_one] at this

theorem tendsto_atBot_zero_of_eq_zero_below (f : ℤ → S) (m : ℤ) (h : ∀ i < m, f i = 0) : Tendsto f atBot (nhds 0) :=
  tendsto_const_nhds.congr' (Filter.eventually_atBot.2 ⟨m - 1, fun i hi => (h i (by omega)).symm⟩)

def DiscMonomial₃ (m : Fin (r + 1) → ℤ) : K := L.of fun j => Pi.single (m j) 1

theorem coeff_discMonomial₄ (m : Fin (r + 1) → ℤ) : L.co (DiscMonomial₃ L m) = fun j => Pi.single (m j) 1 := by
  apply laurent_coeff_of_eq
  · refine ⟨1, fun j i => ?_⟩
    rw [Pi.single_apply]
    split_ifs
    · exact L.ul.2.2
    · simp
  · intro j
    exact tendsto_atBot_zero_of_eq_zero_below _ (m j) (fun i hi => Pi.single_eq_of_ne (by omega) _)

theorem coeff_mul_discMonomial (x : K) (m : Fin (r + 1) → ℤ) (j : Fin (r + 1)) (n : ℤ) :
    L.co (x * DiscMonomial₃ L m) j n = L.co x j (n - m j) := by
  have h := L.mu x (DiscMonomial₃ L m) j n
  have h2 : HasSum (fun i => L.co x j i * L.co (DiscMonomial₃ L m) j (n - i)) (L.co x j (n - m j)) := by
    convert hasSum_single (n - m j) (fun i hi => ?_) using 1
    · simp [coeff_discMonomial₄]
    · simp only [coeff_discMonomial₄]
      rw [Pi.single_eq_of_ne (by omega), mul_zero]
  exact h.unique h2

theorem discMonomial_mul_neg (m : Fin (r + 1) → ℤ) : DiscMonomial₃ L m * DiscMonomial₃ L (-m) = 1 := by
  apply laurent_eq_of_coeff_eq L
  funext j n
  rw [coeff_mul_discMonomial, coeff_discMonomial₄]
  dsimp only
  rw [laurent_coeff_one, Pi.single_apply, Pi.neg_apply]
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn, if_neg (by omega)]

theorem norm_discMonomial_le_one₂ (m : Fin (r + 1) → ℤ) : ‖DiscMonomial₃ L m‖ ≤ 1 := by
  refine (L.nr _ 1 zero_le_one).2 fun j i => ?_
  rw [coeff_discMonomial₄]
  dsimp only
  rw [Pi.single_apply]
  split_ifs
  · exact L.ul.2.2
  · simp

theorem exists_inv_one_add_norm_le_one (hK : IsCompleteUltrametricRing K) (t : K) (ht : ‖t‖ < 1) : ∃ y, (1 + t) * y = 1 ∧ ‖y‖ ≤ 1 := by
  haveI := hK.1
  haveI := hK.2.1
  let U := Units.oneSub (-t) (by rw [norm_neg]; exact ht)
  have hU : (U : K) = 1 + t := by simp [U, Units.val_oneSub]
  refine ⟨((U⁻¹ : Kˣ) : K), by rw [← hU, Units.mul_inv], ?_⟩
  set y : K := ((U⁻¹ : Kˣ) : K)
  have hy : (1 + t) * y = 1 := by rw [← hU, Units.mul_inv]
  have hy2 : y = 1 - t * y := by linear_combination hy
  by_contra hc
  push_neg at hc
  have h1 : ‖y‖ ≤ max ‖(1 : K)‖ ‖t * y‖ := by
    have e : y = 1 + -(t * y) := by rw [← sub_eq_add_neg]; exact hy2
    calc ‖y‖ = ‖1 + -(t * y)‖ := congrArg norm e
      _ ≤ max ‖(1 : K)‖ ‖-(t * y)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max ‖(1 : K)‖ ‖t * y‖ := by rw [norm_neg]
  have h2 : ‖t * y‖ < ‖y‖ := lt_of_le_of_lt (norm_mul_le _ _)
    (by nlinarith [norm_nonneg t, norm_nonneg y])
  rcases le_max_iff.mp h1 with h | h
  · linarith [hK.2.2]
  · linarith

theorem exists_inv_of_unit_constant_coeff (hK : IsCompleteUltrametricRing K) (w : K) (ρ' : ℝ) (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1)
    (h0 : ∀ j, ∃ v, L.co w j 0 * v = 1 ∧ ‖v‖ ≤ 1) (h1 : ∀ j i, ‖L.co w j i‖ ≤ 1)
    (h2 : ∀ j i, i < 0 → ‖L.co w j i‖ ≤ ρ') : ∃ y, w * y = 1 ∧ ‖y‖ ≤ 1 := by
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
  have hrg := fun j => ((L.rg (L.co w)).1 ⟨w, rfl⟩).2 j
  let fv : LaurentCoefficientFamily r S := fun j i => if 0 ≤ i then PowerSeries.coeff i.toNat (ψ j) else 0
  let fp : LaurentCoefficientFamily r S := fun j i => if 0 ≤ i then L.co w j i else 0
  let fm : LaurentCoefficientFamily r S := fun j i => if i < 0 then L.co w j i else 0
  have hcv : L.co (L.of fv) = fv := by
    refine laurent_coeff_of_eq L fv ⟨1, fun j i => ?_⟩ fun j => tendsto_atBot_zero_of_eq_zero_below _ 0 fun i hi => ?_
    · simp only [fv]; split_ifs
      · exact hψ j _
      · simp
    · simp only [fv]; rw [if_neg (by omega)]
  have hcp : L.co (L.of fp) = fp := by
    refine laurent_coeff_of_eq L fp ⟨1, fun j i => ?_⟩ fun j => tendsto_atBot_zero_of_eq_zero_below _ 0 fun i hi => ?_
    · simp only [fp]; split_ifs
      · exact h1 j i
      · simp
    · simp only [fp]; rw [if_neg (by omega)]
  have hcm : L.co (L.of fm) = fm := by
    refine laurent_coeff_of_eq L fm ⟨1, fun j i => ?_⟩ fun j => ?_
    · simp only [fm]; split_ifs
      · exact h1 j i
      · simp
    · refine (hrg j).congr' (Filter.eventually_atBot.2 ⟨-1, fun i hi => ?_⟩)
      simp only [fm]; rw [if_pos (by omega)]
  have hw : w = L.of fp + L.of fm := by
    apply laurent_eq_of_coeff_eq L
    funext j i
    rw [map_add, Pi.add_apply, Pi.add_apply, hcp, hcm]
    simp only [fp, fm]
    split_ifs <;> first | omega | simp
  have hpv : L.of fp * L.of fv = 1 := by
    apply laurent_eq_of_coeff_eq L
    funext j n
    rw [laurent_coeff_one]
    have h := L.mu (L.of fp) (L.of fv) j n
    rw [hcp, hcv] at h
    refine h.unique ?_
    by_cases hn : n < 0
    · rw [if_neg (by omega)]
      convert hasSum_zero with i
      simp only [fp, fv]
      split_ifs <;> first | omega | simp
    · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by omega⟩
      have hs : HasSum (fun i : ℤ => fp j i * fv j (N - i))
          (∑ b ∈ (Finset.range (N + 1)).map Nat.castEmbedding, fp j b * fv j (N - b)) :=
        hasSum_sum_of_ne_finset_zero (fun i hi => by
          simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, not_exists, not_and] at hi
          simp only [fp, fv]
          split_ifs with ha hb
          · exfalso
            obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k := ⟨i.toNat, by omega⟩
            exact hi k (by omega) rfl
          · simp
          · simp
          · simp)
      convert hs using 1
      rw [Finset.sum_map]
      have hsum : ∑ x ∈ Finset.range (N + 1), fp j (Nat.castEmbedding x) * fv j (N - Nat.castEmbedding x) =
          PowerSeries.coeff N (φ j * ψ j) := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        simp only [Nat.castEmbedding_apply, fp, fv, φ, PowerSeries.coeff_mk]
        rw [if_pos (by omega), if_pos (by omega)]
        have : ((N : ℤ) - k).toNat = N - k := by omega
        rw [this]
      rw [hsum, PowerSeries.mul_invOfUnit (φ j) (u j) (by simp [φ, u]), PowerSeries.coeff_one]
      by_cases hN : N = 0
      · simp [hN]
      · rw [if_neg hN, if_neg (by omega)]
  have hvn1 : ‖L.of fv‖ ≤ 1 := (L.nr _ 1 zero_le_one).2 fun j i => by
    rw [hcv]; simp only [fv]; split_ifs
    · exact hψ j _
    · simp
  have hmn : ‖L.of fm‖ ≤ ρ' := (L.nr _ ρ' hρ0).2 fun j i => by
    rw [hcm]; simp only [fm]; split_ifs with hi
    · exact h2 j i hi
    · simpa using hρ0
  have ht : ‖L.of fv * L.of fm‖ < 1 := lt_of_le_of_lt (norm_mul_le _ _)
    (by nlinarith [norm_nonneg (L.of fv), norm_nonneg (L.of fm)])
  obtain ⟨y, hy, hyn⟩ := exists_inv_one_add_norm_le_one hK _ ht
  refine ⟨y * L.of fv, ?_, ?_⟩
  · rw [hw]
    linear_combination y * hpv + hy
  · refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg y, norm_nonneg (L.of fv)]

theorem exists_inv_of_unit_leading_coeff (hK : IsCompleteUltrametricRing K) (z : K) (N : Fin (r + 1) → ℤ) (ρ' : ℝ) (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1)
    (h0 : ∀ j, ∃ v, L.co z j (N j) * v = 1 ∧ ‖v‖ ≤ 1) (h1 : ∀ j i, ‖L.co z j i‖ ≤ 1)
    (h2 : ∀ j i, i < N j → ‖L.co z j i‖ ≤ ρ') : ∃ y, z * y = 1 ∧ ‖y‖ ≤ 1 := by
  have hc : ∀ j i, L.co (z * DiscMonomial₃ L (-N)) j i = L.co z j (i + N j) := by
    intro j i
    rw [coeff_mul_discMonomial, Pi.neg_apply, sub_neg_eq_add]
  obtain ⟨y, hy, hyn⟩ := exists_inv_of_unit_constant_coeff L hK (z * DiscMonomial₃ L (-N)) ρ' hρ0 hρ1
    (fun j => by rw [hc, zero_add]; exact h0 j) (fun j i => by rw [hc]; exact h1 j _)
    (fun j i hi => by rw [hc]; exact h2 j _ (by omega))
  refine ⟨DiscMonomial₃ L (-N) * y, by rw [← mul_assoc]; exact hy, ?_⟩
  refine (norm_mul_le _ _).trans ?_
  nlinarith [norm_nonneg y, norm_nonneg (DiscMonomial₃ L (-N)), norm_discMonomial_le_one₂ L (-N)]
end D

end PadicSections.G.LocalCurveModels
