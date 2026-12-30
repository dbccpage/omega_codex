import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesFactorization.DiscCoefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem chordClassEqSumOfZeros_of_seriesRoot (hWr : SeriesHasRootInOpenDisc) : ChordClassEqSumOfZeros := by
  intro r O S K _ _ _ D C la x y e H x₀ y₀ x₁ y₁ hbp hxs hys _
  have hum : IsUltrametricDist S := C.toLr.ul.1
  have hcs : CompleteSpace S := C.toLr.ul.2.1
  have hAlg : IsAlgClosed S := H.1
  have hKu : IsUltrametricDist K := C.toCe.um.1
  have hK1 : ‖(1 : K)‖ ≤ 1 := C.toCe.um.2.2.1
  obtain ⟨hc, hu1⟩ := norm_chordUnit_sub_one_le C H hbp hxs hys
  obtain ⟨v, hDv, hvn⟩ := exists_inv_sub_const_of_isChordBasePoint C H hbp
  have hd := fun j => chord_disc_coeff_bounds C H hbp hc j
  have hfac := fun j => exists_linear_factors_of_bounded_series hWr (e j)
    (fun n : ℕ => C.co (ChordNumerator C x y x₀ y₀ x₁ y₁) j ((n : ℤ) - ((3 * e j : ℕ) : ℤ))) (hd j).1 (hd j).2.1 (hd j).2.2.1
  choose m hmc hmz g hg hfg using hfac
  set N := ChordNumerator C x y x₀ y₀ x₁ y₁ with hN
  set Den := x - C.c x₀ with hDen
  set U : Fin (r + 1) → PowerSeries S := fun j => ShiftedDiscSeries C.toLr Den j (2 * e j) with hU
  have hU0 : ∀ j, ‖PowerSeries.constantCoeff (U j)‖ = 1 := fun j => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [hU, ShiftedDiscSeries, PowerSeries.coeff_mk, Nat.cast_zero, zero_sub]
    exact (hd j).2.2.2.2.2.1
  have hU0' : ∀ j, PowerSeries.constantCoeff (U j) ≠ 0 := fun j h => by
    have := hU0 j; rw [h, norm_zero] at this; exact zero_ne_one this
  have hUb : ∀ j n, ‖PowerSeries.coeff n (U j)‖ ≤ 1 := fun j n => by
    simp only [hU, ShiftedDiscSeries, PowerSeries.coeff_mk]; exact (hd j).2.2.2.2.2.2 _
  set G : Fin (r + 1) → PowerSeries S := fun j => PowerSeries.mk (g j) * (U j)⁻¹ with hGd
  have hGb : ∀ j n, ‖PowerSeries.coeff n (G j)‖ ≤ 1 := fun j =>
    norm_coeff_mul_le_one _ _ (fun n => by rw [PowerSeries.coeff_mk]; exact hg j n) (norm_powerSeries_coeff_inv_le_one _ (hU0 j) (hUb j))
  set bf : LaurentCoefficientFamily r S := fun j i => if 0 ≤ i then PowerSeries.coeff i.toNat (G j) else 0 with hbfd
  have hbf : ∃ w, C.co w = bf := (C.rg bf).2 ⟨⟨1, fun j i => by
      simp only [hbfd]; split_ifs
      · exact hGb j _
      · simp⟩, fun j => (tendsto_const_nhds (x := (0 : S))).congr'
        (Filter.eventually_atBot.2 ⟨-1, fun i hi => by simp only [hbfd]; rw [if_neg (by omega)]⟩)⟩
  set β := C.of bf with hβd
  have hβ : C.co β = bf := laurent_coeff_of C.toLr bf hbf
  have hβz : ∀ j, ∀ i < -((0 : ℕ) : ℤ), C.co β j i = 0 := fun j i hi => by
    rw [hβ]; simp only [hbfd]; rw [if_neg (by omega)]
  have hβps : ∀ j, ShiftedDiscSeries C.toLr β j 0 = G j := fun j => by
    ext n; simp [ShiftedDiscSeries, hβ, hbfd]
  set T : Multiset (Fin (r + 1) × S) := ∑ j, (m j).map (Prod.mk j) with hTd
  have hTf : ∀ j₀, T.filter (fun q => q.1 = j₀) = (m j₀).map (Prod.mk j₀) := by
    intro j₀
    have h0 : ∀ s : Finset (Fin (r + 1)), (∑ j ∈ s, (m j).map (Prod.mk j)).filter (fun q => q.1 = j₀) =
        ∑ j ∈ s, ((m j).map (Prod.mk j)).filter (fun q => q.1 = j₀) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]
    have h1 : T.filter (fun q => q.1 = j₀) = ∑ j, ((m j).map (Prod.mk j)).filter (fun q => q.1 = j₀) := h0 _
    rw [h1, Finset.sum_eq_single j₀]
    · rw [Multiset.filter_map]; congr 1; exact Multiset.filter_eq_self.2 (fun z _ => rfl)
    · intro j _ hj; rw [Multiset.filter_map, (Multiset.filter_eq_nil (p := (fun q : Fin (r + 1) × S => q.1 = j₀) ∘ Prod.mk j)).2 (fun z _ => hj),
        Multiset.map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hTm : ∀ q ∈ T, ‖q.2‖ < 1 ∧ 0 < e q.1 := by
    intro q hq
    obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hq
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hj
    refine ⟨hmz j z hz, ?_⟩
    rw [← hmc j]; exact Multiset.card_pos_iff_exists_mem.2 ⟨z, hz⟩
  set Pp := (T.map fun q => C.pt q.1 q.2).prod with hPd
  have hcard : ∀ j, Multiset.card (T.filter fun q => q.1 = j) = e j := by intro j; rw [hTf, Multiset.card_map, hmc]
  have hPmap : ∀ j, ((T.filter fun q => q.1 = j).map fun q => PowerSeries.X - PowerSeries.C q.2) =
      (m j).map (fun z => PowerSeries.X - PowerSeries.C z) := by
    intro j; rw [hTf, Multiset.map_map]; rfl
  have hkey : β * Pp * Den = N := by
    apply laurentRing_ext_coeff C.toLr
    intro j
    have hPz' : ∀ i < -((e j : ℕ) : ℤ), C.co Pp j i = 0 := by
      have := (shiftedDiscSeries_prod_pt C.toLr j T).1; rwa [hcard] at this
    have hPps' : ShiftedDiscSeries C.toLr Pp j (e j) = ((m j).map fun z => PowerSeries.X - PowerSeries.C z).prod := by
      have := (shiftedDiscSeries_prod_pt C.toLr j T).2; rwa [hcard, hPmap] at this
    have hbPz := coeff_mul_eq_zero_of_lt C.toLr β Pp j 0 (e j) (hβz j) hPz'
    have hall := coeff_mul_eq_zero_of_lt C.toLr (β * Pp) Den j (0 + e j) (2 * e j) hbPz (hd j).2.2.2.2.1
    refine coeff_eq_of_shiftedDiscSeries_eq C _ _ j (3 * e j) (fun i hi => hall i (by push_cast at hi ⊢; omega)) (hd j).2.2.2.1 ?_
    have e3 : 3 * e j = (0 + e j) + 2 * e j := by ring
    have hN3 : ShiftedDiscSeries C.toLr N j (3 * e j) =
        PowerSeries.mk (fun n : ℕ => C.co N j ((n : ℤ) - ((3 * e j : ℕ) : ℤ))) := rfl
    rw [hN3, hfg j]
    rw [e3, shiftedDiscSeries_mul C.toLr _ _ j _ _ hbPz (hd j).2.2.2.2.1, shiftedDiscSeries_mul C.toLr _ _ j _ _ (hβz j) hPz', hβps, hPps']
    show PowerSeries.mk (g j) * (U j)⁻¹ * _ * U j = _
    calc PowerSeries.mk (g j) * (U j)⁻¹ * ((m j).map fun z => PowerSeries.X - PowerSeries.C z).prod * U j
        = ((m j).map fun z => PowerSeries.X - PowerSeries.C z).prod * PowerSeries.mk (g j) * ((U j)⁻¹ * U j) := by ring
      _ = _ := by rw [PowerSeries.inv_mul_cancel _ (hU0' j), mul_one]
  have hunit : IsUnit Den := IsUnit.of_mul_eq_one _ hDv
  have hinv : Ring.inverse Den = v := by
    calc Ring.inverse Den = Ring.inverse Den * (Den * v) := by rw [hDv, mul_one]
      _ = (Ring.inverse Den * Den) * v := by ring
      _ = v := by rw [Ring.inverse_mul_cancel _ hunit, one_mul]
  have hu : ChordUnit C x y x₀ y₀ x₁ y₁ = N * v := by
    unfold ChordUnit; rw [hinv, hN]; unfold ChordNumerator; rw [← hDen]; linear_combination -hDv
  have huβ : ChordUnit C x y x₀ y₀ x₁ y₁ = β * Pp := by
    rw [hu, ← hkey]
    calc β * Pp * Den * v = β * Pp * (Den * v) := by ring
      _ = β * Pp := by rw [hDv, mul_one]
  have hpt1 : ∀ q ∈ T, ‖C.pt q.1 q.2 - 1‖ < 1 := fun q hq => lt_of_le_of_lt (norm_pt_sub_one_le C.toLr q.1 q.2) (hTm q hq).1
  have hP1 : ‖Pp - 1‖ < 1 := norm_multiset_prod_sub_one_lt_one hK1 _ (fun w hw => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hw; exact hpt1 q hq)
  obtain ⟨w, hPw, hwn⟩ := exists_inv_norm_le_one_of_near_one C.toCe hP1
  have hβw : β = ChordUnit C x y x₀ y₀ x₁ y₁ * w := by rw [huβ, mul_assoc, hPw, mul_one]
  have hw1 : ‖w - 1‖ < 1 := by
    have e1 : w - 1 = -((Pp - 1) * w) := by linear_combination hPw
    rw [e1, norm_neg]
    exact lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hwn)) hP1
  have hβ1 : ‖β - 1‖ < 1 := by rw [hβw]; exact norm_mul_sub_one_lt_one₅ hK1 (lt_of_le_of_lt hu1 hc) hw1
  have hβB : β ∈ C.B := (C.ft β).2.1.mpr (funext fun p => by
    show C.co β p.1 (-((p.2 : ℤ) + 1)) = 0
    rw [hβ]; simp only [hbfd]; rw [if_neg (by omega)])
  have hβunit : IsUnit β := by obtain ⟨b', hb', -⟩ := exists_inv_norm_le_one_of_near_one C.toCe hβ1; exact IsUnit.of_mul_eq_one _ hb'
  have hPunit : IsUnit Pp := IsUnit.of_mul_eq_one _ hPw
  have hcl : C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁) = (T.map fun q => C.toCe.cl (C.pt q.1 q.2)).sum := by
    rw [huβ, mul_comm, coverClass_mul C hPunit hβunit, class_eq_zero_of_mem_disc_subring C hβB hβ1, add_zero,
      class_multiset_prod_eq_sum C _ (fun w hw => by obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hw; exact hpt1 q hq), Multiset.map_map]
    rfl
  refine ⟨Multiset.toFinsupp T, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq; rw [Multiset.toFinsupp_support, Multiset.mem_toFinset] at hq; exact hTm q hq
  · intro j
    rw [Multiset.toFinsupp_support, ← Multiset.toFinset_filter]
    have : ∀ q ∈ (T.filter fun q => q.1 = j).toFinset, Multiset.toFinsupp T q = (T.filter fun q => q.1 = j).count q :=
      fun q hq => by
        have hq' : q.1 = j := Multiset.of_mem_filter (p := fun q : Fin (r + 1) × S => q.1 = j) (Multiset.mem_toFinset.1 hq)
        rw [Multiset.toFinsupp_apply, Multiset.count_filter_of_pos (p := fun q : Fin (r + 1) × S => q.1 = j) hq']
    rw [Finset.sum_congr rfl this, Multiset.toFinset_sum_count_eq, hcard]
  · intro j _
    refine ⟨g j, hg j, ?_⟩
    rw [Multiset.toFinsupp_support, ← Multiset.toFinset_filter]
    have : ∀ q ∈ (T.filter fun q => q.1 = j).toFinset,
        (PowerSeries.X - algebraMap S (PowerSeries S) q.2) ^ Multiset.toFinsupp T q =
          (fun q : Fin (r + 1) × S => PowerSeries.X - PowerSeries.C q.2) q ^ (T.filter fun q => q.1 = j).count q :=
      fun q hq => by
        have hq' : q.1 = j := Multiset.of_mem_filter (p := fun q : Fin (r + 1) × S => q.1 = j) (Multiset.mem_toFinset.1 hq)
        rw [Multiset.toFinsupp_apply, Multiset.count_filter_of_pos (p := fun q : Fin (r + 1) × S => q.1 = j) hq']
        first | rfl | simp [PowerSeries.C_eq_algebraMap] | exact congrArg (fun t => (PowerSeries.X - t) ^ _) (PowerSeries.algebraMap_apply' _)
    rw [Finset.prod_congr rfl this, ← Finset.prod_multiset_map_count, hPmap, ← hfg j]
    exact congrArg PowerSeries.mk (funext fun n => by congr 1)
  · rw [hcl, Finsupp.sum, Multiset.toFinsupp_support, Finset.sum_multiset_map_count]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Multiset.toFinsupp_apply, natCast_zsmul]
end PadicSections.G.LocalCurveModels
