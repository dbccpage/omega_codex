import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.BlockTriangular
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv Cv.WhittakerUnfolding
variable {K : Type} [Field K] {k : ℕ} {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om]

theorem exists_mem_maximalCompact_eq_updateCol (ξ : Fin k → K) (i : Fin k) (h : ∀ l, ξ l ∈ O) (hi : O.valuation (ξ i) = 1) :
    ∃ u ∈ Lo.IntegralGeneralLinearSubgroup O k, u.val = updateCol 1 i ξ := by
  have hd : (updateCol (1 : Matrix (Fin k) (Fin k) K) i ξ).det = ξ i := by rw [← cramer_apply, cramer_one]; rfl
  refine ⟨GeneralLinearGroup.mkOfDetNeZero (updateCol 1 i ξ) (by rw [hd]; intro e; simp [e] at hi), mem_maximalCompact_of_integral_of_valuation_det (fun a b => ?_) (hd ▸ hi), rfl⟩
  change updateCol 1 i ξ a b ∈ O
  rw [updateCol_apply, one_apply]
  split_ifs
  exacts [h a, O.one_mem, O.zero_mem]

theorem diagonalPow_one_comm (h : GL (Fin k) K) : Lo.pw π 1 * h = h * Lo.pw π 1 := pw_const_mul_eq_mul_pw_const 1 h

theorem loc_step (hu : WhittakerUnfolding.IsUniformizerOfValuationSubring O π) (iw : ∀ g : GL (Fin k) K, ∃ a, ∃ h ∈ Lo.IntegralGeneralLinearSubgroup O k, ∃ h' ∈ Lo.IntegralGeneralLinearSubgroup O k, Antitone a ∧ g = h * Lo.pw π a * h')
    (Θ : GL (Fin (k + 1)) K → Om) (rk : Lo.IsRightIntegralInvariant₄ O Θ) (lk : ∀ u ∈ Lo.IntegralGeneralLinearSubgroup O k, ∀ c, Θ (bG u 0 1 * c) = Θ c) (z0 : ∀ m, Θ (bG m 0 1) = 0)
    (m : GL (Fin k) K) (ξ : Fin k → K) (j : ℕ) (h1 : Lo.Len O π m j) (h2 : Lo.Int O (Lo.pw π 1 * m⁻¹)) (h3 : ∀ i, ξ i ∈ O) (h0 : Θ (bG m ξ 1) ≠ 0) :
    ∃ a : Fin k → ℤ, Antitone a ∧ (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ ∑ i, a i = j ∧ Θ (bG m ξ 1) = Θ (bG (Lo.pw π a) 1 1) := by
  have F1 : ∀ u ∈ Lo.IntegralGeneralLinearSubgroup O k, ∀ u' ∈ Lo.IntegralGeneralLinearSubgroup O k, ∀ m ξ, Θ (bG (u * m * u') (u.val *ᵥ ξ) 1) = Θ (bG m ξ 1) := fun u hu u' hu' m ξ => by
    rw [← lk u hu (bG m ξ 1), ← rk (bG u 0 1 * bG m ξ 1) _ (bG_one_mem_Kg hu' (u := 0) fun _ => O.zero_mem)]; simp [bG_mul_bG]
  obtain ⟨a, u, hK, u', hK', ha, rfl⟩ := iw m
  rw [len_K hK hK'] at h1
  have hv1 : O.valuation π < 1 := (hu π).1 (by simp [O.one_mem])
  have hv0 : 0 < O.valuation π := by simp [zero_lt_iff]
  have h4 : Lo.Int O (Lo.pw π (1 - a)) := by
    have := int_mul (int_mul (mem_Kg_iff_integral_and_inv_integral.1 hK').1 h2) (mem_Kg_iff_integral_and_inv_integral.1 hK).1
    rwa [← mul_assoc, ← diagonalPow_one_comm, show Lo.pw π 1 * u' * (u * Lo.pw π a * u')⁻¹ * u = Lo.pw π 1 * (Lo.pw π a)⁻¹ by group,
      pw_inv_eq_pw_neg, ← uniformizerDiagonal_add, ← sub_eq_add_neg] at this
  have hb : ∀ i, 0 ≤ a i ∧ a i ≤ 1 := fun i => by
    have e1 := h1.1 i i
    have e2 := h4 i i
    rw [uniformizerDiagonal_val₃, diagonal_apply_eq, hu.zpow] at e1 e2
    simp only [Pi.sub_apply, Pi.one_apply] at e2; omega
  have hs : ∑ i, a i = j := by
    have := h1.2
    rw [det_pw_eq_zpow_sum, map_zpow₀, ← zpow_natCast] at this
    exact zpow_right_injective₀ hv0 hv1.ne this
  refine ⟨a, ha, hb, hs, ?_⟩
  have h5 := int_mulVec (mem_Kg_iff_integral_and_inv_integral.1 hK).2 h3
  have h6 := F1 u hK u' hK' (Lo.pw π a) (u⁻¹.val *ᵥ ξ)
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at h6
  rw [h6] at h0 ⊢
  generalize u⁻¹.val *ᵥ ξ = ζ at *
  have S : ∀ (ζ : Fin k → K) (i : Fin k), (∀ l, ζ l ∈ O) → O.valuation (ζ i) = 1 → a i = 1 →
      Θ (bG (Lo.pw π a) ζ 1) = Θ (bG (Lo.pw π a) (Pi.single i 1) 1) := fun ζ i hζ hi hai => by
    obtain ⟨v, hv, e⟩ := exists_mem_maximalCompact_eq_updateCol ζ i hζ hi
    have hv' : Lo.pw π (-a) * v * Lo.pw π a ∈ Lo.IntegralGeneralLinearSubgroup O k := by
      refine mem_maximalCompact_of_integral_of_valuation_det (fun x y => ?_) ?_
      · rw [pw_mul_mul_pw_apply, e, updateCol_apply, one_apply]
        split_ifs with e1 e2
        · refine mul_mem ((hu.zpow _).2 ?_) (hζ x)
          have := hb x; simp only [Pi.neg_apply, e1]; omega
        · simp [e2, O.one_mem]
        · simp [O.zero_mem]
      · rw [← pw_inv_eq_pw_neg, Units.val_mul, Units.val_mul, det_units_conj']; exact valuation_det_eq_one_of_mem_Kg hv
    rw [← F1 v hv _ (inv_mem hv') (Lo.pw π a) (Pi.single i 1), ← pw_inv_eq_pw_neg]
    congr 2
    · group
    · ext l; simp [e]
  by_cases hz : ∀ i, ((Lo.pw π a)⁻¹.val *ᵥ ζ) i ∈ O
  · exfalso; apply h0
    rw [← z0 (Lo.pw π a), ← rk (bG _ 0 1) _ (bG_one_mem_Kg (one_mem _) hz), bG_mul_bG, mulVec_mulVec, Units.mul_inv]; simp
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    rw [pw_inv_eq_pw_neg, uniformizerDiagonal_val₃, mulVec_diagonal, Pi.neg_apply] at hi
    have hai : a i = 1 := by
      by_contra e
      have : a i = 0 := by have := hb i; omega
      exact hi (by simpa [this] using h5 i)
    have hv : O.valuation (ζ i) = 1 := by
      refine le_antisymm ((O.valuation_le_one_iff _).2 (h5 i)) (not_lt.mp fun e => hi ?_)
      rw [hai, _root_.zpow_neg_one, ← div_eq_inv_mul]; exact (hu _).2 e
    rw [S ζ i h5 hv hai, S 1 i (fun _ => O.one_mem) (by simp) hai]

theorem loc_zero [CharZero Om] (hu : WhittakerUnfolding.IsUniformizerOfValuationSubring O π) (iw : ∀ g : GL (Fin k) K, ∃ a, ∃ h ∈ Lo.IntegralGeneralLinearSubgroup O k, ∃ h' ∈ Lo.IntegralGeneralLinearSubgroup O k, Antitone a ∧ g = h * Lo.pw π a * h')
    (iw' : ∀ g : GL (Fin (k + 1)) K, ∃ n a, ∃ h ∈ Lo.IntegralGeneralLinearSubgroup O (k + 1), Lo.Up n ∧ g = n * Lo.pw π a * h)
    (Θ : GL (Fin (k + 1)) K → Om) (rk : Lo.IsRightIntegralInvariant₄ O Θ) (lk : ∀ u ∈ Lo.IntegralGeneralLinearSubgroup O k, ∀ c, Θ (bG u 0 1 * c) = Θ c) (z0 : ∀ m, Θ (bG m 0 1) = 0)
    (zc : ∀ c, Θ c = 0 → Θ (c * Lo.pw π 1) = 0) (j : ℕ) (hf : {c : GL (Fin (k + 1)) K ⧸ Lo.IntegralGeneralLinearSubgroup O (k + 1) | Lo.Len O π c.out j}.Finite)
    (hT : Lo.LocalHeckeOperator₄ O π j Θ 1 = 0) (c : GL (Fin (k + 1)) K) (h1 : Lo.Len O π c j) (h2 : Lo.Int O (Lo.pw π 1 * c⁻¹)) : Θ c = 0 := by
  have inv : ∀ c, ∀ h ∈ Lo.IntegralGeneralLinearSubgroup O (k + 1), Lo.Len O π c j ∧ Lo.Int O (Lo.pw π 1 * c⁻¹) → Lo.Len O π (c * h) j ∧ Lo.Int O (Lo.pw π 1 * (c * h)⁻¹) :=
    fun c h hh e => ⟨by have := (len_K (one_mem _) hh).2 e.1; rwa [one_mul] at this, by
      rw [_root_.mul_inv_rev, ← mul_assoc, diagonalPow_one_comm, mul_assoc]; exact int_mul (mem_Kg_iff_integral_and_inv_integral.1 hh).2 e.2⟩
  have R : ∀ c, Lo.Len O π c j ∧ Lo.Int O (Lo.pw π 1 * c⁻¹) → Θ c ≠ 0 →
      ∃ a : Fin k → ℤ, Antitone a ∧ (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ ∑ i, a i = j ∧ Θ c = Θ (bG (Lo.pw π a) 1 1) := fun c hc h0 => by
    obtain ⟨n, a, h, hh, hn, rfl⟩ := iw' c
    have hc' := inv _ _ (inv_mem hh) hc
    rw [mul_inv_cancel_right] at hc'
    rw [rk _ _ hh] at h0 ⊢
    obtain ⟨m, ξ, e⟩ := exists_eq_bG_of_last_row (n * Lo.pw π a) (π ^ a (Fin.last k))
      (fun b => by rw [Units.val_mul, uniformizerDiagonal_val₃, mul_diagonal, hn _ _ (Fin.le_last _)]; simp [(Fin.castSucc_ne_last _).symm])
      (by rw [Units.val_mul, uniformizerDiagonal_val₃, mul_diagonal, hn _ _ le_rfl]; simp)
    rw [e] at hc' h0 ⊢
    obtain ⟨⟨i1, i2⟩, i3⟩ := hc'
    have p1 : Lo.pw π (1 : Fin (k + 1) → ℤ) = bG (Lo.pw π 1) 0 π := by rw [pw_eq_bG]; simp only [Pi.one_apply, zpow_one]; rfl
    rw [bG_inv_eq, p1, bG_mul_bG, int_bG_iff] at i3
    rw [int_bG_iff] at i1
    have e1 := i1.2.2
    have e2 := i3.2.2
    rw [← _root_.zpow_neg, ← _root_.zpow_one_add] at e2
    rw [Units.val_zpow_eq_zpow_val, hu.zpow] at e1 e2
    by_cases e0 : a (Fin.last k) = 0
    · rw [e0, zpow_zero] at h0 i2 ⊢
      exact loc_step hu iw Θ rk lk z0 m ξ j ⟨i1.1, by simpa [bG, det_blockTriangular] using i2⟩ i3.1 i1.2.1 h0
    · exfalso
      have e0 : a (Fin.last k) = 1 := by omega
      rw [e0, zpow_one] at h0 i3
      have pv : ∀ (e : ℤ) (y : Fin k → K), (Lo.pw π fun _ => e).val *ᵥ y = (π : K) ^ e • y := fun e y => by
        ext i; rw [uniformizerDiagonal_val₃, mulVec_diagonal]; rfl
      have i4 : ∀ i, (m⁻¹.val *ᵥ ξ) i ∈ O := fun i => by
        have := neg_mem (i3.2.1 i)
        rw [show (1 : Fin k → ℤ) = fun _ => 1 from rfl, pv, smul_smul] at this
        simpa using this
      apply h0
      have := zc _ ((rk _ _ (bG_one_mem_Kg (one_mem _) i4)).trans (z0 (m * (Lo.pw π 1)⁻¹)))
      rw [p1, bG_mul_bG, bG_mul_bG, mul_one, inv_mul_cancel_right, pw_inv_eq_pw_neg, show (-1 : Fin k → ℤ) = fun _ => -1 from rfl, ← pw_const_mul_eq_mul_pw_const, Units.val_mul,
        ← mulVec_mulVec, ← mulVec_mulVec, pv, pv, mulVec_mulVec, Units.mul_inv] at this
      simpa [smul_smul] using this
  by_contra h0
  obtain ⟨a, a1, a2, a3, a4⟩ := R c ⟨h1, h2⟩ h0
  have hf' : {c : GL (Fin (k + 1)) K ⧸ Lo.IntegralGeneralLinearSubgroup O (k + 1) | Lo.Len O π c.out j ∧ Lo.Int O (Lo.pw π 1 * c.out⁻¹)}.Finite := hf.subset fun _ h => h.1
  have e := finsum_mem_eq_finite_toFinset_sum (fun c : GL (Fin (k + 1)) K ⧸ Lo.IntegralGeneralLinearSubgroup O (k + 1) => Θ (1 * c.out)) hf'
  have e' := e.symm.trans hT
  rw [← Finset.sum_filter_ne_zero, Finset.sum_congr rfl (g := fun _ => Θ c), Finset.sum_const, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero,
    Finset.card_eq_zero] at e'
  · refine Finset.ne_empty_of_mem (a := (c : _ ⧸ Lo.IntegralGeneralLinearSubgroup O (k + 1))) ?_ (e'.resolve_right h0)
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul (Lo.IntegralGeneralLinearSubgroup O (k + 1)) c
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, eh, one_mul, rk _ _ h.2]
    exact ⟨inv _ _ h.2 ⟨h1, h2⟩, h0⟩
  · intro c' hc'
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, one_mul] at hc' ⊢
    obtain ⟨b, b1, b2, b3, b4⟩ := R _ hc'.1 hc'.2
    rw [a4, b4, anti_eq a1 b1 a2 b2 (a3.trans b3.symm)]
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
