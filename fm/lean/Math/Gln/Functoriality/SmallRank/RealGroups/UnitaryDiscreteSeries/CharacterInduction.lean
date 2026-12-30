import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.QuasiSplitCoordinates
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.BruhatFunctions
section
open Matrix MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.DualPairNonvanishing
open SymplecticTransfer LocalHarmonicAnalysis
section
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {m : ℕ} (π : ι ≃ Fin m)
  (π' : ι' ≃ Fin (m + 1))
structure Rel (m : ℕ) (t t' : ℂ) (c c' : ℕ → ℂ) : Prop where
  r1 : ∀ a, 2 * a + 2 < m → c a = -star (c' a)
  r2 : ∀ a, 2 * a + 2 = m → c' a = -Complex.I * t * star t' ∧ (c a).im = -(t'.re ^ 2 + t'.im ^ 2) / 2
  r3 : ∀ a, 2 * a + 1 = m → (c' a).im = -(t.re ^ 2 + t.im ^ 2) / 2
theorem sd_one (a) : sd π 1 a = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
  split_ifs with h; exacts [one_apply_ne fun e => by rw [e] at h; omega, rfl]
theorem char_fix {t t' c c'} (R : Rel m t t' c c') {n h} (hn : n ∈ QuasiSplitUnipotent π _) (hh : h ∈ QuasiSplitUnipotent π' _)
    (hM : ∀ i j, m < 2 * ps π i + 2 → mat n i j = mat h⁻¹ (pi' π π' j) (pi' π π' i)) :
    Fix (vv π π' t t') (emb π π' (n, h)) ((chi π' c' h)⁻¹ * (chi π c n)⁻¹) := by
  convert emb_fix π π' t' hn hh hM using 1
  rw [chi, chi, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  have k1 : ∀ a, 2 * a + 2 < m → sd π (mat n) a = star (sd π' (mat h) a) := fun a l => by
    obtain ⟨i, hi⟩ := ps_ex π (a := m - 2 - a) (by omega)
    obtain ⟨j, hj⟩ := ps_ex π (a := m - 2 - a + 1) (by omega)
    have := ps_pi π π' i
    have := ps_pi π π' j
    have e := sd_mul π' ((mem_quasiSplitUnipotent π').1 (inv_mem hh)) ((mem_quasiSplitUnipotent π').1 hh) a
    rw [mat_inv_mul, sd_one, eq_comm, add_eq_zero_iff_eq_neg] at e
    rw [sd_rel π hn (b := m - 2 - a) (by omega), sd_eq π _ hi hj, hM i j (by omega),
      ← sd_eq π' (mat h⁻¹) (a := a) (by omega) (by omega), e, star_neg, neg_neg]
  have k2 : (lin π' c' (mat h)).re + (lin π c (mat n)).re = ∑ a ∈ Finset.range (m + 1),
      if 2 * a + 2 = m then (c' a * sd π' (mat h) a).re + (c a * sd π (mat n) a).re
      else if 2 * a + 1 = m then (c' a * sd π' (mat h) a).re else 0 := by
    have : lin π c (mat n) = ∑ a ∈ Finset.range (m + 1), if 2 * a + 2 ≤ m then c a * sd π (mat n) a else 0 := by
      rw [Finset.sum_range_succ, if_neg (by omega), add_zero, lin]
    rw [this, lin, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> try first | omega | simp; done
    rw [R.r1 a (by omega), k1 a (by omega)]; simp
  have tz : ∀ i l, ¬(m ≤ 2 * ps π i + 2 ∧ m ≤ 2 * ps π l + 2 ∧ ps π i + ps π l < m) → ww π t t' i * star (ww π t t' l) *
      (mat n i (sg π l) * mat h (pi' π π' i) (sg π' (pi' π π' l))) = 0 := fun i l q => by
    have := position_opposite_add_position π l
    by_cases a : m ≤ 2 * ps π i + 2
    · by_cases b : m ≤ 2 * ps π l + 2
      · simp [quasiSplitUnipotent_apply_of_lt π hn (show ps π (sg π l) < ps π i by omega)]
      · rw [ww, ww, if_neg (show ¬m < 2 * ps π l + 2 by omega), if_neg (show ¬m = 2 * ps π l + 2 by omega)]; simp
    · rw [ww, if_neg (by omega), if_neg (by omega)]; simp
  rw [← neg_add, ← mul_add, ← Complex.ofReal_add, k2]
  obtain rfl | ⟨k, hk⟩ | ⟨k, hk⟩ : m = 0 ∨ (∃ k, m = 2 * k + 1) ∨ ∃ k, m = 2 * k + 2 := by
    rcases Nat.even_or_odd' m with ⟨_ | k, h | h⟩
    exacts [.inl h, .inr (.inl ⟨_, h⟩), .inr (.inr ⟨k, h⟩), .inr (.inl ⟨_, h⟩)]
  · haveI : IsEmpty ι := π.isEmpty
    simp
  · obtain ⟨i, hi⟩ := ps_ex π (a := k) (by omega)
    have u : ∀ l, l ≠ i → ps π l ≠ k := fun l a b => a ((ps_inj π).1 (by omega))
    have := position_opposite_add_position π i
    have := ps_pi π π' i
    have := position_opposite_add_position π' (pi' π π' i)
    rw [Finset.sum_eq_single k (fun a _ _ => by rw [if_neg (by omega), if_neg (by omega)]) (by simp; omega),
      if_neg (by omega), if_pos hk.symm,
      Fintype.sum_eq_single i (fun l a => Finset.sum_eq_zero fun j _ => tz _ _ (by have := u l a; omega)),
      Fintype.sum_eq_single i (fun l a => tz _ _ (by have := u l a; omega)), quasiSplitUnipotent_apply_of_eq π hn (by omega),
      ← sd_eq π' (mat h) (a := k) (by omega) (by omega), ww, if_pos (by omega)]
    have y := congrArg Complex.re (sd_rel π' hh (a := k) (b := k) (by omega))
    have := R.r3 k hk.symm
    generalize sd π' (mat h) k = Y at y
    have y0 : Y.re = 0 := by simp at y; linarith
    apply Complex.ext <;> simp [y0, this, sq] <;> first | ring1 | (left; ring1)
  · obtain ⟨i, hi⟩ := ps_ex π (a := k) (by omega)
    obtain ⟨j, hj⟩ := ps_ex π (a := k + 1) (by omega)
    have ij : i ≠ j := fun e => by rw [e] at hi; omega
    have u : ∀ l, l ≠ i ∧ l ≠ j → ps π l ≠ k ∧ ps π l ≠ k + 1 := fun l a =>
      ⟨fun b => a.1 ((ps_inj π).1 (by omega)), fun b => a.2 ((ps_inj π).1 (by omega))⟩
    have := position_opposite_add_position π i
    have := ps_pi π π' i
    have := position_opposite_add_position π' (pi' π π' i)
    have := position_opposite_add_position π j
    have := ps_pi π π' j
    have := position_opposite_add_position π' (pi' π π' j)
    have wi : ww π t t' i = t' := by rw [ww, if_neg (by omega), if_pos (by omega)]
    have wj : ww π t t' j = t := by rw [ww, if_pos (by omega)]
    rw [Finset.sum_eq_single k (fun a _ _ => by rw [if_neg (by omega), if_neg (by omega)]) (by simp; omega),
      if_pos hk.symm,
      Fintype.sum_eq_add i j ij (fun l a => Finset.sum_eq_zero fun j _ => tz _ _ (by have := u l a; omega)),
      Fintype.sum_eq_add i j ij (fun l a => tz _ _ (by have := u l a; omega)),
      Fintype.sum_eq_add i j ij (fun l a => tz _ _ (by have := u l a; omega)), tz j j (by omega), wi, wj,
      quasiSplitUnipotent_apply_of_eq π' hh (i := pi' π π' i) (j := sg π' (pi' π π' i)) (by omega), quasiSplitUnipotent_apply_of_eq π hn (i := j) (j := sg π i) (by omega),
      quasiSplitUnipotent_apply_of_eq π hn (i := i) (j := sg π j) (by omega), ← sd_eq π (mat n) (a := k) (i := i) (by omega) (by omega),
      ← sd_eq π' (mat h) (a := k) (i := pi' π π' j) (by omega) (by omega),
      ← sd_eq π' (mat h) (a := k + 1) (i := pi' π π' i) (by omega) (by omega),
      sd_rel π' hh (a := k + 1) (b := k) (by omega)]
    have y := congrArg Complex.re (sd_rel π hn (a := k) (b := k) (by omega))
    obtain ⟨a, b⟩ := R.r2 k hk.symm
    generalize sd π (mat n) k = Y at y
    generalize sd π' (mat h) k = Z
    have y0 : Y.re = 0 := by simp at y; linarith
    apply Complex.ext <;> simp [y0, a, b, sq] <;> ring
def IsNondegenerateCoefficientSeq (m : ℕ) (c : ℕ → ℂ) : Prop := (∀ a, 2 * a + 2 < m → c a ≠ 0) ∧ ∀ a, 2 * a + 2 = m → (c a).im < 0
theorem rel_ex {c'} (h : IsNondegenerateCoefficientSeq (m + 1) c') : ∃ t t' c, t ≠ 0 ∧ IsNondegenerateCoefficientSeq m c ∧ Rel m t t' c c' := by
  rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
  · let t' := star (Complex.I * c' (k - 1))
    refine ⟨1, t', fun a => if 2 * a + 2 < m then -star (c' a) else (-(t'.re ^ 2 + t'.im ^ 2) / 2 : ℝ) * Complex.I,
      one_ne_zero, ⟨fun a l => by simpa [l] using h.1 a (by omega), fun a l => ?_⟩, fun a l => if_pos l, fun a l => ?_,
      fun a l => by omega⟩
    · have : t' ≠ 0 := star_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (h.1 _ (by omega)))
      have := Complex.normSq_pos.2 this
      rw [Complex.normSq_apply] at this
      simp only [if_neg (show ¬2 * a + 2 < m by omega), Complex.mul_I_im, Complex.ofReal_re]; nlinarith
    · simp only [if_neg (show ¬2 * a + 2 < m by omega), Complex.mul_I_im, Complex.ofReal_re, and_true, t', star_star]
      rw [show k - 1 = a by omega, mul_one, ← mul_assoc]; simp
  · have := h.2 k (by omega)
    refine ⟨(Real.sqrt (-2 * (c' k).im) : ℝ), 0, fun a => -star (c' a), by
      exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith)).ne', ⟨fun a l => by simpa using h.1 a (by omega), fun a l => by omega⟩,
      fun a l => rfl, fun a l => by omega, fun a l => ?_⟩
    rw [show a = k by omega, Complex.ofReal_re, Complex.ofReal_im, Real.sq_sqrt (by linarith)]; ring
theorem pair_ex (hA : ExistsPairIntegralFunctional) (hM : DeterminacyOfMoments) (hO : OscillatorRepresentationExists) : ∃ r r1 : ℝ, 0 ≤ r ∧ ∀ c', IsNondegenerateCoefficientSeq (m + 1) c' → ∃ c, IsNondegenerateCoefficientSeq m c ∧
    ∃ P : Pair (QuasiSplitFormMatrix π) (QuasiSplitFormMatrix π') (QuasiSplitUnipotent π' _) (chi π' c') r,
      ∀ (σ : URep (UC (QuasiSplitFormMatrix π))) (k : ℝ), Decay σ k → r1 ≤ k → Gen σ (QuasiSplitUnipotent π _) (chi π c) → ∃ u u' φ, IsKFiniteVector₃ (ur σ) u ∧
        IsKFiniteVector₃ (ur σ) u' ∧ ∀ μ : Measure (UC (QuasiSplitFormMatrix π)), μ.IsHaarMeasure →
          ∫ g, starRingEnd ℂ (σ.co u u' g) * P.lam (P.F φ (g, 1)) ∂μ ≠ 0 := by
  obtain ⟨O⟩ := hO (LowerHalfPairs π π')
  obtain ⟨d, hd⟩ := emb_grow π π'
  obtain ⟨r, r1, r0, h⟩ := core hA hM (hJS π) (hJS π') O _ (emb π π') (q1 π π') (q2 π π') (emb_mat π π') (emb_cont π π')
    (emb_nrm π π') (isStrictlyLowerPair π π') (emb_z π π') (isClosed_US π) (rowFixingSubgroup_le_quasiSplitUnipotent π) (mem_US_iff_conj_mem π) (exists_normalizer_conj_mem_nhds_one π)
    (fun n hn => emb_N π π' hn (one_mem _)) d
  refine ⟨r, r1, r0, fun c' hc => ?_⟩
  obtain ⟨t, t', c, ht, gc, R⟩ := rel_ex hc
  refine ⟨c, gc, h _ _ _ (vv π π' t t') (isUnitaryCharacter_chi π c) (emb_fib π π' t' ht) (fun u hu => ?_) (hd t t' ht) fun h hh => ?_⟩
  · have := char_fix π π' R (rowFixingSubgroup_le_quasiSplitUnipotent π hu) (one_mem _) fun i j l => by
      rw [(rowProjection_mul_eq_iff π).1 hu i j l]; simp [one_apply, pi_inj, eq_comm]
    simpa [chi, lin, sd_one] using this
  · obtain ⟨C, d, -, s⟩ := sec π
    obtain ⟨n, hn, e, -⟩ := s (of fun i j => mat h⁻¹ (pi' π π' j) (pi' π π' i)) ((rad_iff π).2 fun i j l => by
      have := ps_pi π π' i
      have := ps_pi π π' j
      rw [of_apply, (rad_iff π').1 ((mem_quasiSplitUnipotent π').1 (inv_mem hh)) _ _ (by omega)]; simp [one_apply, pi_inj, eq_comm])
    exact ⟨n, hn, char_fix π π' R hn hh ((rowProjection_mul_eq_iff π).1 e)⟩
end
def NonvanishingInRank (m : ℕ) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (π : ι ≃ Fin m) (κ : ℝ), ∃ k0 : ℕ, ∀ k ≥ k0,
  ∀ (z : ℤ) (ρ : ι ≃ Fin m) (c : ℕ → ℂ), IsNondegenerateCoefficientSeq m c → ∃ σ : URep (UC (QuasiSplitFormMatrix π)),
    InfChar σ (fun i => (z : ℂ) + ((m : ℂ) - 1) / 2 + (k : ℂ) * (ρ i : ℕ)) ∧ Decay σ κ ∧ Gen σ (QuasiSplitUnipotent π _) (chi π c)
theorem nonvanishingInRank_zero : NonvanishingInRank 0 := fun ι _ _ π κ => ⟨0, fun k _ z ρ c _ => by
  haveI : IsEmpty ι := π.isEmpty
  let σ : URep (UC (QuasiSplitFormMatrix π)) := { E := ℂ, ρ := 1, cont := fun x => continuous_const, nontriv := inferInstance
                                                  irr := fun W _ _ => eq_bot_or_eq_top W }
  have kf : ∀ u, IsKFiniteVector₃ (ur σ) u := fun u => by unfold IsKFiniteVector₃; infer_instance
  refine ⟨σ, ⟨⟨⊤, 0, by simp, fun X γ _ u => hasDerivAt_const _ _, fun _ _ _ _ => trivial, fun u _ => kf u⟩,
    fun _ _ => trivial, fun k => by simp [pp, trace, PowerSeries.coeff_one]⟩,
    fun u u' _ _ => ⟨‖σ.co u u' 1‖, fun g => by simp [nrm, URep.co, σ]⟩, (1 : ℂ), (1 : ℂ), kf _, kf _, 1, fun ν _ => ?_⟩
  haveI : Subsingleton (UC (QuasiSplitFormMatrix π)) := mat_inj.subsingleton
  have := (isCompact_univ (X := QuasiSplitUnipotent π (QuasiSplitFormMatrix π))).measure_lt_top (μ := ν)
  have := isOpen_univ.measure_pos ν Set.univ_nonempty
  simp [URep.co, σ, chi, lin, Measure.real, ENNReal.toReal_eq_zero_iff, *, ne_of_gt, ne_of_lt]⟩
theorem QMs (hA : ExistsPairIntegralFunctional) (hM : DeterminacyOfMoments) (hO : OscillatorRepresentationExists) (hS : StStep) (hT : StTwist) {m} (ih : NonvanishingInRank m) : NonvanishingInRank (m + 1) := by
  intro ι' _ _ π' κ'
  obtain ⟨r, r1, r0, h⟩ := pair_ex (Equiv.refl (Fin m)) π' hA hM hO
  obtain ⟨k0, ih⟩ := ih _ (Equiv.refl _) (max (r + 4 * (Fintype.card (Fin m) : ℝ) ^ 2 + 1) r1)
  obtain ⟨k1, h1⟩ := exists_nat_gt (max (max κ' 0) (r + 4 * (Fintype.card ι' : ℝ) ^ 2 + 1))
  refine ⟨max k0 k1, fun k hk z ρ c' gc => ?_⟩
  have l1 : (k1 : ℝ) ≤ k := by exact_mod_cast le_of_max_le_right hk
  simp only [max_lt_iff] at h1
  have kp : (0 : ℝ) < k := by linarith [h1.1.2]
  obtain ⟨c, gc', P, hP⟩ := h c' gc
  obtain ⟨σ, s1, s2, s3⟩ := ih k (le_of_max_le_left hk) (k - m) (Equiv.refl _) c gc'
  obtain ⟨σ', a1, a2, a3⟩ := hS _ _ _ _ (hJS _) (hJS π') ((finSuccEquiv m).symm.trans ρ.symm) _ _ r P (isUnitaryCharacter_chi π' c') r0 σ
    (fun i => k - m + ((m : ℝ) - 1) / 2 + k * (i : ℕ)) (fun α => -(m : ℝ) / 2 + k * (ρ α : ℕ)) _ κ' k
    (by convert s1 using 2; simp) s2 (fun i => by simp; ring) (by simp)
    (fun a b e => ρ.injective (Fin.ext (by exact_mod_cast mul_left_cancel₀ kp.ne' (add_left_cancel e))))
    (fun A B _ e l => by
      have : ∑ a ∈ A, (-(m : ℝ) / 2 + k * (ρ a : ℕ)) - ∑ a ∈ B, (-(m : ℝ) / 2 + k * (ρ a : ℕ)) =
          k * ((∑ a ∈ A, (ρ a : ℕ) : ℤ) - (∑ a ∈ B, (ρ a : ℕ) : ℤ) : ℤ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, e, ← Finset.mul_sum]; push_cast; ring
      rw [this] at l ⊢
      generalize (∑ a ∈ A, ((ρ a : ℕ) : ℤ)) - (∑ a ∈ B, ((ρ a : ℕ) : ℤ)) = w at l ⊢
      have : w < 0 := by exact_mod_cast neg_of_mul_neg_right l kp.le
      have : (w : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt this
      nlinarith) (by linarith [h1.1.1]) (le_max_left _ _) (by linarith [h1.2]) (hP σ _ s2 (le_max_right _ _) s3)
  obtain ⟨τ, b1, b2, b3⟩ := hT _ _ (hJS π') σ' (z + m)
  refine ⟨τ, ?_, b2 _ a2, b3 _ _ (fun u hu => ((mem_quasiSplitUnipotent π').1 hu).det) a3⟩
  convert b1 _ a1 using 2
  push_cast; ring
end UnitaryWhittaker.DualPairNonvanishing
end
end
section
open Matrix MeasureTheory
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.DualPairNonvanishing
open SymplecticTransfer LocalHarmonicAnalysis
def pos (n : ℕ) : (Fin n ⊕ Fin n) ⊕ Unit → Fin (2 * n + 1) :=
  Sum.elim (Sum.elim (fun i => ⟨i, by omega⟩) fun i => ⟨2 * n - i, by omega⟩) fun _ => ⟨n, by omega⟩
theorem pos_bij (n) : Function.Bijective (pos n) := (Fintype.bijective_iff_injective_and_card _).2
  ⟨by rintro ((i | i) | i) ((j | j) | j) h <;> simp [pos, Fin.ext_iff] at h ⊢ <;> omega, by simp; ring⟩
def pE (n : ℕ) := Equiv.ofBijective _ (pos_bij n)
theorem p1 {n} (i : Fin n) : ps (pE n) (.inl (.inl i)) = i := rfl
theorem p2 {n} (i : Fin n) : ps (pE n) (.inl (.inr i)) = 2 * n - i := rfl
theorem p3 {n} (i) : ps (pE n) (.inr i) = n := rfl
theorem formMatrix_eq_quasiSplitFormMatrix (n) : SGc n = QuasiSplitFormMatrix (pE n) := Matrix.ext fun i j => by
  have : j = sg (pE n) i ↔ ps (pE n) j + ps (pE n) i = 2 * n := by
    have := position_opposite_add_position (pE n) i
    rw [← ps_inj (pE n)]; omega
  by_cases h : ps (pE n) j + ps (pE n) i = 2 * n
  · rw [QuasiSplitFormMatrix, of_apply, if_pos (this.2 h)]
    clear this
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> (try have := i.2) <;> (try have := j.2) <;>
      simp only [p1, p2, p3] at h <;> simp [SGc, SHc, one_apply, Fin.ext_iff] <;> omega
  · rw [QuasiSplitFormMatrix, of_apply, if_neg (mt this.1 h)]
    clear this
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> (try have := i.2) <;> (try have := j.2) <;>
      simp only [p1, p2, p3] at h <;> simp [SGc, SHc, one_apply, Fin.ext_iff] <;> omega
theorem unipotent_eq_quasiSplitUnipotent (n) : NGc n = QuasiSplitUnipotent (pE n) _ := by
  have : ∀ i, Sum.elim (wtB n) 0 i = n + wt (pE n) i := by
    rintro ((i | i) | i) <;> simp [wtB, wt, p1, p2, p3] <;> omega
  ext g
  simp only [NGc, QuasiSplitUnipotent, Subgroup.mem_subgroupOf, mem_unipotentRadicalGL, Rad, this, add_le_add_iff_left]
theorem chi_eq (n) (c c' : ℂ) : unitaryGenericCharacter n c c' = chi (pE n) fun a => if a + 1 < n then c else c' := funext fun g => by
  rw [unitaryGenericCharacter, chi, lin, ← Finset.sum_subset (Finset.range_subset_range.2 (show n ≤ 2 * n + 1 by omega))
    (fun a _ h => if_neg (by simp at h; omega)), ← Fin.sum_univ_eq_sum_range
    (fun a => if 2 * a + 2 ≤ 2 * n + 1 then (if a + 1 < n then c else c') * sd (pE n) (mat g) a else 0), supA,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 5; funext i
  have cv : ∀ j : Fin n, i ⋖ j ↔ (i : ℕ) + 1 = j := fun j => Fin.covBy_iff.trans Order.covBy_iff_add_one_eq
  rw [if_pos (by omega), eA]
  by_cases h : (i : ℕ) + 1 < n
  · rw [if_pos h, if_neg h.ne, sd_eq (pE n) _ (p1 i) (p1 ⟨_, h⟩), Finset.sum_eq_single ⟨_, h⟩ (fun j _ e =>
      if_neg fun q => e (Fin.ext ((cv j).1 q).symm)) (by simp), if_pos ((cv _).2 rfl)]
    simp [toBlocks₁₁]
  · rw [if_neg h, if_pos (by omega), sd_eq (pE n) _ (p1 i) (j := .inr ()) (by rw [p3]; omega),
      Finset.sum_eq_zero fun j _ => if_neg fun q => by have := (cv j).1 q; omega]
    simp
theorem tr_S {ι : Type} [Fintype ι] [DecidableEq ι] {m} (π : ι ≃ Fin m) {S : Matrix ι ι ℂ} (h : S = QuasiSplitFormMatrix π) {lam κ c}
    (e : ∃ σ : URep (UC (QuasiSplitFormMatrix π)), InfChar σ lam ∧ Decay σ κ ∧ Gen σ (QuasiSplitUnipotent π _) (chi π c)) :
    ∃ σ : URep (UC S), InfChar σ lam ∧ Decay σ κ ∧ Gen σ (QuasiSplitUnipotent π _) (chi π c) := by subst h; exact e
theorem existsGenericUnitaryRep_of_oscillatorRepresentation (hA : ExistsPairIntegralFunctional) (hO : OscillatorRepresentationExists) (hS : StStep) (hT : StTwist) (hM : DeterminacyOfMoments) : ExistsGenericUnitaryRepLargeStepTwoConst := fun n κ => by
  have q : ∀ m, NonvanishingInRank m := fun m => by
    induction m with
    | zero => exact nonvanishingInRank_zero
    | succ m ih => exact QMs hA hM hO hS hT ih
  obtain ⟨k0, h⟩ := q _ _ (pE n) κ
  refine ⟨k0, fun k hk a c c' hc hc' e => ?_⟩
  rw [unipotent_eq_quasiSplitUnipotent, chi_eq]
  refine tr_S _ (formMatrix_eq_quasiSplitFormMatrix n) ?_
  convert h k hk (a - n) e (fun a => if a + 1 < n then c else c') ⟨fun a _ => by dsimp only; split_ifs <;> assumption, fun a l => by omega⟩ using 4
  push_cast; ring
end UnitaryWhittaker.DualPairNonvanishing
end
end
