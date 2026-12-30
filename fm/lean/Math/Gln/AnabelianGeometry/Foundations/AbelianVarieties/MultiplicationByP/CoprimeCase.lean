import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.SpecializationLemmas
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.BasePointRegularity

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem multiplicationClause_of_pos (hNt : ThetaQuotientsWithBasePoint) (hS0a : S0a) (hC0 : C0) : MultiplicationClauseForFactor fun _ m => 1 ≤ m := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT L n A f m hL hn hA hf hm1
  obtain ⟨_, hCL, _, _⟩ := hC0 p K k Ω hp hU
  obtain ⟨hk0L, _⟩ := hCL L hL
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm
  · simpa using hf
  have hev : 2 ∣ m * n * (m - 1) := by
    have := (Nat.even_mul_pred_self m).two_dvd
    rw [show m * n * (m - 1) = n * (m * (m - 1)) by ring]
    exact Dvd.dvd.mul_left this n
  set P := m * n * (m - 1) / 2 with hPdef
  have hP : 2 * P = m * n * (m - 1) := Nat.mul_div_cancel' hev
  have hP2 : 2 ≤ P := by
    have h1 : 1 ≤ m - 1 := by omega
    have : 4 ≤ m * n * (m - 1) := by
      calc 4 = 2 * 2 * 1 := by norm_num
        _ ≤ m * n * (m - 1) := Nat.mul_le_mul (Nat.mul_le_mul hm hn) h1
    omega
  have hS := (hS0a p K k Ω hp hU h T hT L hL).2.2.2
  intro B hB hsum
  have pkg : ∀ F : Finset T.M, ∃ (B' : Fin n → T.M) (Z : T.M) (κ : ℤˣ) (W : T.M → Ω),
      (∀ X ∈ F, T.ThetaTranslateProduct B' (m • X) ≠ 0 ∧ T.ϑ (X + Z) ≠ 0) ∧
      (∀ i, T.IsFixedOverSubfield L (B' i)) ∧ T.IsFixedOverSubfield L Z ∧
      T.IsRationalPeriodicFunction L (T.ThetaTranslateProduct B') (fun Y => f Y / T.ThetaTranslateProduct B' Y) ∧
      T.IsRationalPeriodicFunction L (fun X => T.ThetaTranslateProduct B X * T.ϑ (X + Z)) W ∧
      ∀ Y, T.ThetaTranslateProduct B' (m • Y) ≠ 0 → T.ϑ (Y + Z) ≠ 0 →
        f (m • Y) / T.ThetaTranslateProduct B Y = ((κ : ℤ) : Ω) * (f (m • Y) / T.ThetaTranslateProduct B' (m • Y) * W Y) := by
    intro F
    have h0 : T.IsFixedOverSubfield L (0 : T.M) := fun σ _ => smul_zero σ
    obtain ⟨B2, hB2f, -, hB2n⟩ := hS 2 0 F le_rfl h0
    obtain ⟨X₀, hX₀k, hX₀⟩ := hT.o11 (insert (B2 0) (Finset.univ.image B)) {1} (by
      intro z hz; rw [Finset.mem_singleton] at hz; subst hz
      intro hd; have := Int.eq_one_of_dvd_one (by positivity) hd
      have : p = 1 := by exact_mod_cast this
      exact hp.one_lt.ne' this)
    have hX₀L : T.IsFixedOverSubfield L X₀ := PadicSections.G.FixedIntegerCombinations.isRationalPoint_mono_field T hk0L hX₀k
    obtain ⟨B', hB'f, hB's, hB'n⟩ := hS n A (insert (m • X₀) (F.image (fun X => m • X))) hn hA
    have hs : m • ∑ i, B' i = ∑ j, B j := by rw [hB's, hsum]
    have hX₀a : ∀ i, T.ϑ (m • X₀ + B' i) ≠ 0 :=
      (thetaDenominator_ne_zero_iff T B' _).1 (hB'n _ (Finset.mem_insert_self _ _))
    have hX₀b : ∀ j, T.ϑ (X₀ + B j) ≠ 0 := by
      intro j
      have := hX₀ (B j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))) 1
        (Finset.mem_singleton_self _)
      rwa [one_smul, add_comm] at this
    have hX₀z : T.ϑ (X₀ + B2 0) ≠ 0 := by
      have := hX₀ (B2 0) (Finset.mem_insert_self _ _) 1 (Finset.mem_singleton_self _)
      rwa [one_smul, add_comm] at this
    obtain ⟨κ, W, hW, hRW⟩ := exists_thetaQuotient_at_basePoint hNt hp hU T hT L hL n (m ^ 2 * n) m P hm
      (by omega) rfl hP hP2 B' B (B2 0) hB'f hB (hB2f 0) hs X₀ hX₀L hX₀a hX₀b hX₀z
    refine ⟨B', B2 0, κ, W, ?_, hB'f, hB2f 0, hf B' hB'f hB's, hRW, ?_⟩
    · intro X hX
      refine ⟨hB'n _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hX)), ?_⟩
      have := hB2n X hX
      rw [thetaDenominator_ne_zero_iff] at this
      exact this 0
    · intro Y hY hZ
      rw [hW Y hZ]
      have hk : ((κ : ℤ) : Ω) * ((κ : ℤ) : Ω) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
      field_simp
      rw [show ((κ : ℤ) : Ω) ^ 2 = 1 by rw [sq, hk], mul_one]
  refine ⟨fun X hX => ?_, fun s X hs hX => ?_⟩
  · obtain ⟨B', Z, κ, W, hpt, hB'f, hZf, hRu, hRW, hid⟩ := pkg {X}
    obtain ⟨hn1, hn2⟩ := hpt X (Finset.mem_singleton_self X)
    have hd' : T.ThetaTranslateProduct B X * T.ϑ (X + Z) ≠ 0 := mul_ne_zero hX hn2
    obtain ⟨uL, uΛ, uσ⟩ := hRu.1 (m • X) hn1
    obtain ⟨wL, wΛ, wσ⟩ := hRW.1 X hd'
    simp only
    refine ⟨?_, fun y hy => ?_, fun σ hσ => ?_⟩
    · rw [hid X hn1 hn2]
      refine mul_mem (intCast_mem _ _) (mul_mem ?_ wL)
      exact (sup_le_sup_left (fieldOfPoint_nsmul_le T hT X m) L) uL
    · have e1 : T.ThetaTranslateProduct B' (m • (X + y)) ≠ 0 := by
        rw [thetaDenominator_ne_zero_iff] at hn1 ⊢
        intro i
        rw [smul_add, add_right_comm]
        exact theta_add_lattice_ne_zero T hT _ _ (AddSubgroup.nsmul_mem _ hy m) (hn1 i)
      have e2 : T.ϑ (X + y + Z) ≠ 0 := by
        rw [add_right_comm]; exact theta_add_lattice_ne_zero T hT _ _ hy hn2
      have u2 := uΛ (m • y) (AddSubgroup.nsmul_mem _ hy m)
      simp only at u2
      rw [hid (X + y) e1 e2, hid X hn1 hn2, wΛ y hy, smul_add, u2]
    · have hσm : m • (σ • X) = σ • (m • X) := (smul_comm σ m X).symm
      have e1 : T.ThetaTranslateProduct B' (m • (σ • X)) ≠ 0 := by
        rw [thetaDenominator_ne_zero_iff] at hn1 ⊢
        intro i
        have e3 : σ • (m • X) + B' i = σ • (m • X + B' i) := by rw [smul_add, hB'f i σ hσ]
        rw [hσm, e3]
        exact theta_galois_smul_ne_zero T hT σ _ (hn1 i)
      have e2 : T.ϑ (σ • X + Z) ≠ 0 := by
        have e3 : σ • X + Z = σ • (X + Z) := by rw [smul_add, hZf σ hσ]
        rw [e3]
        exact theta_galois_smul_ne_zero T hT σ _ hn2
      have u3 := uσ σ hσ
      simp only at u3
      rw [hid (σ • X) e1 e2, hid X hn1 hn2, wσ σ hσ, hσm, u3, map_mul, map_mul, map_intCast]
  · obtain ⟨B', Z, κ, W, hpt, hB'f, hZf, hRu, hRW, hid⟩ := pkg {X, T.red s X}
    obtain ⟨hn1, hn2⟩ := hpt X (by simp)
    obtain ⟨hn1', hn2'⟩ := hpt (T.red s X) (by simp)
    simp only
    rw [hid X hn1 hn2, hid (T.red s X) hn1' hn2']
    refine specializesTo_mul s (specializesTo_intCast s _) (specializesTo_mul s ?_ ?_)
    · have := hRu.2 s (m • X) hs (by rw [map_nsmul]; exact hn1')
      rw [map_nsmul] at this
      exact this
    · exact hRW.2 s X hs (mul_ne_zero hX hn2')

theorem multiplicationClause_prime (hNt : ThetaQuotientsWithBasePoint) (hS0a : S0a) (hC0 : C0) : MultiplicationClausePrime := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT L n A f m hL hn hA hf hm
  exact multiplicationClause_of_pos hNt hS0a hC0 p K k Ω hp hU h T hT L n A f m hL hn hA hf
    (by subst hm; exact hp.one_lt.le)

theorem multiplicationClauseCoprime_of_thetaQuotients (hNt : ThetaQuotientsWithBasePoint) (hS0a : S0a) (hC0 : C0) : MultiplicationClauseCoprime := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT L n A f m hL hn hA hf hm
  exact multiplicationClause_of_pos hNt hS0a hC0 p K k Ω hp hU h T hT L n A f m hL hn hA hf hm.1

end PadicSections.G.Mv
