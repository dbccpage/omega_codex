import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.ColumnIntegrality
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k]

def cv (Sd : Finset (RamanujanSelberg.Pl k)) (v : (places k).V) : ℕ := ((above v).filter (· ∈ Sd)).card

def yv' (Sd : Finset (RamanujanSelberg.Pl k)) (e n r : ℕ) (t : ValuationSlice k) (v : (places k).V) : ℤ :=
  t v - (e : ℤ) * r * ((2 * n + 1 - r : ℕ) : ℤ) * cv Sd v

theorem cv_eq_of_conjOf_ne (Sd : Finset (RamanujanSelberg.Pl k)) (v : (places k).V) (hs : conjOf v.1 ≠ v.1) :
    (cv Sd v : ℤ) = (if v.1 ∈ Sd then 1 else 0) + (if conjOf v.1 ∈ Sd then 1 else 0) := by
  unfold cv above
  rw [Finset.filter_insert, Finset.filter_singleton]
  by_cases h1 : v.1 ∈ Sd <;> by_cases h2 : conjOf v.1 ∈ Sd
  · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2, Finset.card_insert_of_notMem (by simp [Ne.symm hs])]; simp
  · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]; simp
  · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; simp
  · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; simp

theorem cv_eq_of_conjOf_eq (Sd : Finset (RamanujanSelberg.Pl k)) (v : (places k).V) (hs : conjOf v.1 = v.1) :
    (cv Sd v : ℤ) = if v.1 ∈ Sd then 1 else 0 := by
  unfold cv above
  rw [hs, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.filter_singleton]
  by_cases h1 : v.1 ∈ Sd
  · rw [if_pos h1, if_pos h1]; simp
  · rw [if_neg h1, if_neg h1]; simp

theorem sliceDeterminantExponent_eq (Sd : Finset (RamanujanSelberg.Pl k)) (e n r : ℕ) (t : ValuationSlice k) (v : (places k).V) :
    SliceDeterminantExponent Sd e n r t v = kap v * (yv' Sd e n r t v + (e : ℤ) * r ^ 2 * cv Sd v) := by
  have hsub : ((2 * n + 1 - r : ℕ) : ℤ) = ((2 * n + 1 - r : ℕ) : ℤ) := rfl
  unfold SliceDeterminantExponent yv' kap dd
  by_cases hs : conjOf v.1 ≠ v.1
  · rw [if_pos hs, cv_eq_of_conjOf_ne Sd v hs]
    split_ifs <;> ring
  · have hs' : conjOf v.1 = v.1 := not_not.1 hs
    rw [if_neg hs, cv_eq_of_conjOf_eq Sd v hs', hs']
    split_ifs <;> ring

theorem kap_cases (v : (places k).V) : kap v = 1 ∨ kap v = 2 := by
  unfold kap; split_ifs <;> simp

theorem fac_bound (Sd : Finset (RamanujanSelberg.Pl k)) (e n r L₀ : ℕ) (t : ValuationSlice k) (v : (places k).V)
    (hF2 : ‖(L₀ : v.1.adicCompletion k)‖ ^ (2 * r) ≤ RamanujanSelberg.q v.1 ^ SliceDeterminantExponent Sd e n r t v) (hl : 0 < ‖(L₀ : v.1.adicCompletion k)‖)
    (hl1 : ‖(L₀ : v.1.adicCompletion k)‖ ≤ 1) :
    RamanujanSelberg.q v.1 ^ ((SliceDeterminantExponent Sd e n r t v).toNat : ℤ) ≤
      RamanujanSelberg.q v.1 ^ (2 * (yv' Sd e n r t v + (e : ℤ) * r ^ 2 * cv Sd v)) / ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * r) ∧
    1 ≤ RamanujanSelberg.q v.1 ^ (2 * (yv' Sd e n r t v + (e : ℤ) * r ^ 2 * cv Sd v)) / ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * r) := by
  set ℓ := ‖(L₀ : v.1.adicCompletion k)‖ with hℓ
  set Y := yv' Sd e n r t v + (e : ℤ) * r ^ 2 * cv Sd v with hY
  have hq := q_pos' v.1
  have hq1 := q_one' v.1
  rw [sliceDeterminantExponent_eq] at hF2 ⊢
  rw [← hY] at hF2 ⊢
  have hl2 : ℓ ^ (4 * r) ≤ ℓ ^ (2 * r) := pow_le_pow_of_le_one hl.le hl1 (by omega)
  have hl4 : 0 < ℓ ^ (4 * r) := pow_pos hl _
  have h4 : ℓ ^ (4 * r) = ℓ ^ (2 * r) * ℓ ^ (2 * r) := by rw [← pow_add]; ring_nf
  have hQ : RamanujanSelberg.q v.1 ^ (2 * Y) = RamanujanSelberg.q v.1 ^ Y * RamanujanSelberg.q v.1 ^ Y := by rw [two_mul, zpow_add₀ hq.ne']
  have hYpos : ℓ ^ (2 * r) ≤ RamanujanSelberg.q v.1 ^ Y := by
    rcases kap_cases v with h | h
    · rw [h, one_mul] at hF2; exact hF2
    · rw [h] at hF2
      by_contra hc
      push Not at hc
      have : RamanujanSelberg.q v.1 ^ (2 * Y) < ℓ ^ (2 * r) * ℓ ^ (2 * r) := by
        rw [hQ]; exact mul_lt_mul'' hc hc (zpow_nonneg hq.le _) (zpow_nonneg hq.le _)
      have hl22 : ℓ ^ (2 * r) * ℓ ^ (2 * r) ≤ ℓ ^ (2 * r) := by
        have := pow_le_one₀ hl.le hl1 (n := 2 * r); nlinarith [pow_pos hl (2 * r)]
      linarith
  have hge : 1 ≤ RamanujanSelberg.q v.1 ^ (2 * Y) / ℓ ^ (4 * r) := by
    rw [le_div_iff₀ hl4, one_mul, hQ, h4]
    exact mul_le_mul hYpos hYpos (pow_nonneg hl.le _) (zpow_nonneg hq.le _)
  refine ⟨?_, hge⟩
  rcases le_or_gt 0 (kap v * Y) with hX | hX
  · rw [Int.toNat_of_nonneg hX]
    rw [le_div_iff₀ hl4]
    rcases kap_cases v with h | h
    · rw [h, one_mul]
      rw [h, one_mul] at hX
      calc RamanujanSelberg.q v.1 ^ Y * ℓ ^ (4 * r) ≤ RamanujanSelberg.q v.1 ^ Y * ℓ ^ (2 * r) :=
            mul_le_mul_of_nonneg_left hl2 (zpow_nonneg hq.le _)
        _ ≤ RamanujanSelberg.q v.1 ^ Y * RamanujanSelberg.q v.1 ^ Y := mul_le_mul_of_nonneg_left hYpos (zpow_nonneg hq.le _)
        _ = _ := hQ.symm
    · rw [h]
      have : ℓ ^ (4 * r) ≤ 1 := pow_le_one₀ hl.le hl1
      nlinarith [zpow_pos hq (2 * Y)]
  · rw [Int.toNat_of_nonpos hX.le]
    simpa using hge

end ArtinGaloisProofs.SliceLevelBound
