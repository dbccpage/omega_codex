import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Spherical.BiinvariantFunctions
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

private theorem cond (F : Fr O π ψ) {a : Fin k → ℤ} (ha : 0 ≤ a) (I : Finset (Fin k)) (f : pieriInversionPairs I → κ O) :
    Int O ((pieriA_n f * pw π (pieriA_i I))⁻¹ * pw π a) ↔ (∀ i ∈ I, 0 < a i) ∧ ∀ x : pieriInversionPairs I, 0 < a x.1.2 ∨ f x = 0 := by
  rw [_root_.mul_inv_rev, integral_uniformizerDiagonal_inv_mul_mul_iff]
  have u := upperTriangular_inv₄ (pieriUnipotent_upperUnitriangular f)
  have e : ∀ i j (q : (i, j) ∈ pieriInversionPairs I), IsDivisibleByUniformizerPow O π ((pieriA_n f)⁻¹.val i j) 1 ↔ f ⟨_, q⟩ = 0 := fun i j q => by
    rw [pieriA_n, oneAddSqZeroUnit_inv_val, Matrix.sub_apply, one_apply_ne (pieriA_mem.1 q).1.ne, pieriA_X1 f q]
    have := pieriA_res F 0 (pieriA_l (f ⟨_, q⟩))
    rw [pieriA_lr, map_zero, eq_comm] at this
    exact this.symm
  refine ⟨fun h => ⟨fun i hi => ?_, fun ⟨⟨i, j⟩, q⟩ => or_iff_not_imp_left.2 fun t => (e i j q).1 (isDivisibleByUniformizerPow_mono F (h i j) ?_)⟩,
    fun h i j => ?_⟩
  · have := h i i
    rw [(upperUnitriangular_iff_blockTriangular.1 u).2, pieriA_one F, pieriA_i, if_pos hi] at this
    omega
  · rw [pieriA_i, if_pos (pieriA_mem.1 q).2.1]
    simp only at t; omega
  · have aj : 0 ≤ a j := ha j
    by_cases t : i ∈ I ∧ a j = 0
    · have jn : j ∉ I := fun q => by have := h.1 j q; omega
      rcases lt_or_ge i j with l | l
      · have q := pieriA_mem.2 ⟨l, t.1, jn⟩
        rw [pieriA_i, if_pos t.1, t.2, sub_zero, e i j q]
        exact (h.2 ⟨_, q⟩).resolve_left (by simp [t.2])
      · rw [u i j l, if_neg (by rintro rfl; tauto)]; exact isDivisibleByUniformizerPow_zero_left _
    · refine isDivisibleByUniformizerPow_mono F (isDivisibleByUniformizerPow_zero_iff_mem.2 (int_of_mem_Kg (inv_mem (pieriUnipotent_mem_integralGeneralLinearSubgroup f)) i j)) ?_
      rw [pieriA_i]
      split_ifs with q
      · simp only [q, true_and] at t; omega
      · omega
private theorem cnt (I S : Finset (Fin k)) (h : I ⊆ S) : I.card.choose 2 + ((pieriInversionPairs I).filter (·.2 ∈ S)).card =
    (Finset.univ.filter fun x : Fin k × Fin k => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∈ S).card := by
  rw [← Finset.card_product_filter_lt, ← Finset.card_filter_add_card_filter_not (fun x : Fin k × Fin k => x.2 ∈ I)
    (s := Finset.univ.filter _)]
  congr 2 <;> ext x <;> have := @h x.2 <;> simp [pieriInversionPairs] <;> tauto
private theorem alt (q : Om) (S : Finset (Fin k)) (h : S.Nonempty) : ∑ I ∈ S.powerset, (-1) ^ I.card *
    q ^ (Finset.univ.filter fun x : Fin k × Fin k => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∈ S).card = 0 := by
  obtain ⟨m, hm, mx⟩ := Finset.exists_max_image S id h
  rw [show S.powerset = (insert m (S.erase m)).powerset by rw [Finset.insert_erase hm],
    Finset.sum_powerset_insert (Finset.notMem_erase _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun I hI => ?_
  rw [Finset.card_insert_of_notMem fun t => Finset.notMem_erase _ _ (Finset.mem_powerset.1 hI t), pow_succ,
    Finset.filter_congr (p := fun x : Fin k × Fin k => x.1 < x.2 ∧ x.1 ∈ insert m I ∧ x.2 ∈ S)
      (q := fun x => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∈ S) fun x _ => ?_]
  · ring
  · refine ⟨fun ⟨a, b, c⟩ => ⟨a, (Finset.mem_insert.1 b).resolve_left fun t => ?_, c⟩,
      fun ⟨a, b, c⟩ => ⟨a, Finset.mem_insert_of_mem b, c⟩⟩
    exact a.not_ge (t ▸ mx _ c)
private theorem van (F : Fr O π ψ) {n : ℕ} (hn : n ≠ 0) (e : GL (Fin k) K) (he : Len O π e n) :
    ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (Nat.card (κ O) : Om) ^ j.choose 2 *
      heckeStructureConstant O Om (fun c => Len O π c j ∧ Int O (pw π 1 * c⁻¹)) (fun c => Len O π c (n - j)) e = 0 := by
  have := F.1
  have := Fintype.ofFinite (κ O)
  obtain ⟨a, h, p, h', p', -, rfl⟩ := (iwasawa_holds K O π Om ψ k F e).2
  simp only [heckeStructureConstant_mul_mul (isIntegralBiinvariant_length_and_integral _) (isIntegralBiinvariant_length _) _ p p']
  rw [isIntegralBiinvariant_mul_mul_iff (isIntegralBiinvariant_length _) _ p p'] at he
  obtain ⟨ha, hs⟩ := (length_uniformizerDiagonal_iff F).1 he
  let S := Finset.univ.filter fun i => 0 < a i
  have Sn : S.card ≤ n := by
    zify
    rw [← hs, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    have : 0 ≤ a i := ha i
    split_ifs <;> omega
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := a) (by rw [hs]; omega)
  rw [← alt (Nat.card (κ O) : Om) S ⟨i, Finset.mem_filter.2 ⟨by simp, lt_of_le_of_ne (ha i) hi.symm⟩⟩,
    ← Finset.sum_fiberwise_of_maps_to (s := S.powerset) (t := Finset.range (n + 1)) (g := Finset.card) fun I hI => by
      have := Finset.card_le_card (Finset.mem_powerset.1 hI)
      simp; omega]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show S.powerset.filter (·.card = j) = (Finset.powersetCard j Finset.univ).filter (· ⊆ S) by ext; simp [and_comm],
    Finset.sum_filter]
  refine (congrArg (_ * ·) (pieri_sum F j _ (rightInvariant_indicator_inv_mul (isIntegralBiinvariant_length (π := π) (n - j)) (pw π a)) 1)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  obtain rfl := (Finset.mem_powersetCard.1 hI).2
  have e : ∀ f : pieriInversionPairs I → κ O, Len O π ((1 * (pieriA_n f * pw π (pieriA_i I)))⁻¹ * pw π a) (n - I.card) ↔
      I ⊆ S ∧ ∀ x : pieriInversionPairs I, x.1.2 ∈ S ∨ f x = 0 := fun f => by
    rw [one_mul, Len, cond F ha, and_iff_left]
    · simp [S, Finset.subset_iff]
    · have := (isIntegralBiinvariant_mul_left_iff (isIntegralBiinvariant_length _) _ (pieriUnipotent_mem_integralGeneralLinearSubgroup f)).2 (pieri_length_uniformizerDiagonal_indicator_card F I).1
      apply mul_left_cancel₀ (pow_ne_zero I.card (valuation_uniformizer_ne_zero₃ (O := O) (π := π)))
      rw [← pow_add, ← this.2, ← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel_left, he.2]
      congr 1
      have := Finset.mem_range.1 hj
      omega
  simp only [e]
  split_ifs with q
  · rw [← cnt I S q, pow_add, ← mul_assoc]
    congr 1
    have : ∀ f : pieriInversionPairs I → κ O, (if I ⊆ S ∧ ∀ x : pieriInversionPairs I, x.1.2 ∈ S ∨ f x = 0 then (1 : Om) else 0) =
        ∏ x : pieriInversionPairs I, if x.1.2 ∈ S ∨ f x = 0 then 1 else 0 := fun f => by
      simp [Finset.prod_boole, q]
    rw [Finset.sum_congr rfl fun f _ => this f, ← Fintype.piFinset_univ,
      ← Finset.prod_univ_sum (fun _ => Finset.univ) fun (x : pieriInversionPairs I) (y : κ O) => if x.1.2 ∈ S ∨ y = 0 then (1 : Om) else 0,
      Finset.prod_coe_sort (pieriInversionPairs I) fun x => ∑ y : κ O, if x.2 ∈ S ∨ y = 0 then (1 : Om) else 0,
      ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun x _ => ?_
    split_ifs with t <;> simp [t]
  · simp [q]
theorem zMu_holds : ZMu := by
  intro K _ O π Om _ ψ k F W n g R
  refine ⟨finite_cosets_length F n, ?_, fun i j => ?_⟩
  · split_ifs with hn
    · subst hn
      simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.choose_zero_succ, one_mul]
      exact (doubleCosetOperator_eq_self (A := fun c => Len O π c 0 ∧ Int O (pw π 1 * c⁻¹)) (fun c => ⟨fun h => length_zero_iff_mem_integralGeneralLinearSubgroup.1 h.1, fun h => ⟨length_zero_iff_mem_integralGeneralLinearSubgroup.2 h,
        integral_matrix_mul ((integral_uniformizerDiagonal_iff_nonneg F).2 zero_le_one) (int_of_mem_Kg (inv_mem h))⟩⟩) (doubleCosetOperator_rightInvariant (isIntegralBiinvariant_length 0) R) g).trans
        (doubleCosetOperator_eq_self (fun c => length_zero_iff_mem_integralGeneralLinearSubgroup) R g)
    · refine (Finset.sum_congr rfl fun j hj => congrArg (_ * ·) (doubleCosetOperator_comp_eq_sum (pieri_fin F j) (isIntegralBiinvariant_length (π := π) (n - j)) (finite_cosets_length F n)
        (A := fun c => Len O π c j ∧ Int O (pw π 1 * c⁻¹)) (C := fun c => Len O π c n) (fun x y a b => by
          have := Finset.mem_range.1 hj
          convert length_mul_add a.1 b; omega) R g)).trans ?_
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e he => ?_
      rw [← Finset.sum_mul, van F hn _ ((finite_cosets_length F n).mem_toFinset.1 he), zero_mul]
  · refine (doubleCosetOperator_comp_eq_sum (pieri_fin F i) (isIntegralBiinvariant_length_and_integral j) (finite_cosets_length F (i + j)) (A := fun c => Len O π c i ∧ Int O (pw π 1 * c⁻¹))
      (C := fun c => Len O π c (i + j)) (fun x y a b => length_mul_add a.1 b.1) R g).trans (Eq.trans ?_
      (doubleCosetOperator_comp_eq_sum (pieri_fin F j) (isIntegralBiinvariant_length_and_integral i) (finite_cosets_length F (i + j)) (A := fun c => Len O π c j ∧ Int O (pw π 1 * c⁻¹))
      (C := fun c => Len O π c (i + j)) (fun x y a b => add_comm j i ▸ length_mul_add a.1 b.1) R g).symm)
    simp only [heckeStructureConstant_comm F (isIntegralBiinvariant_length_and_integral i) (isIntegralBiinvariant_length_and_integral j)]
end PadicSections.G.FunctionFieldLanglands.Lo
