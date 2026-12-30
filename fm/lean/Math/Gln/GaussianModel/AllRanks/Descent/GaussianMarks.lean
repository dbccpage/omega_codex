import Gln.GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Existence

noncomputable section
namespace Grand.Descent
open GaussianFoundations GaussianFoundations.Galois Filter Topology MeasureTheory Finset

variable {L : Lin} [World L] {H H' : Type} [AddCommGroup H] [AddCommGroup H'] {r R : ℕ} {c δ : ℝ}

def Tilts (X : H → L.Sub Unit) (r R : ℕ) (c : ℝ) : Prop := ∀ u₀ (u : Fin r → H), ∃ Z,
  ∀ a : Fin r → ℤ, (∀ i, |a i| ≤ R) → rk Z / 2 + c ≤ rk (Z ⊓ X (u₀ + ∑ i, a i • u i))

theorem Tilts.comp {X : H → L.Sub Unit} (h : Tilts X r R c) (f : H' →+ H) : Tilts (fun u => X (f u)) r R c := fun u₀ u => by
  simpa using h (f u₀) (f <| u ·)

def arc (m k : ℕ) : Set UnitAddCircle := (↑) '' Set.Ioo (k / m : ℝ) ((k + 1) / m)

variable (L) in
structure Marks (δ : ℝ) where
  toFun : UnitAddCircle → L.Sub Unit
  finite : (Set.range toFun).Finite
  neutral (t) : Neutral (toFun t)
  arcs : ℕ
  pos : 0 < arcs
  good : Finset ℕ
  subset : good ⊆ range arcs
  card : 7 / 8 * arcs ≤ (#good : ℝ)
  mark : ℕ → L.Sub Unit
  neutral_mark (k) : Neutral (mark k)
  eq_mark : ∀ k ∈ good, ∀ t ∈ arc arcs k, toFun t = mark k
  balanced {Ω : Lin} [Ranked Ω] (j : PartialRankEmbedding (Neutral : Class L) Ω) (Y) : ∑ k ∈ good, rk (Y ⊓ j (mark k)) ≤ arcs * (rk Y / 8 + δ)

theorem exists_good {α : Type*} {f : ℝ → α} (h : ∀ᵐ t, ∀ᶠ t' in 𝓝 t, f t' = f t) : ∃ m > 0, ∃ s ⊆ range m, 7 / 8 * m ≤ (#s : ℝ) ∧
    ∀ k ∈ s, ∀ t ∈ Set.Ico (k / m : ℝ) ((k + 1) / m), f t = f (k / m) := by
  classical
  let S (m : ℕ) := {t ∈ Set.Ico (0 : ℝ) 1 | ∀ t', |t' - t| ≤ 1 / (m + 1) → f t' = f t}
  have mono : Monotone S := fun a b l t m => ⟨m.1, fun t' d => m.2 t' (d.trans (by gcongr))⟩
  have full : volume (Set.Ico (0 : ℝ) 1) ≤ volume (⋃ m, S m) := measure_mono_ae (h.mono fun t h i => by
    obtain ⟨m, -, h⟩ := Metric.nhds_basis_closedBall_inv_nat_succ.eventually_iff.1 h
    exact Set.mem_iUnion.2 ⟨m, i, fun t' d => h d⟩)
  rw [mono.measure_iUnion] at full
  obtain ⟨m, big⟩ := lt_iSup_iff.1 (lt_of_lt_of_le (a := ENNReal.ofReal (7 / 8)) (by simp; norm_num) full)
  have p : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  let I (k : ℕ) := Set.Ico (k / (m + 1 : ℕ) : ℝ) ((k + 1) / (m + 1 : ℕ))
  refine ⟨m + 1, by simp, {k ∈ range (m + 1) | (S m ∩ I k).Nonempty}, filter_subset .., ?_, fun k i t j => ?_⟩
  · have := big.le.trans ((measure_mono (t := ⋃ k ∈ {k ∈ range (m + 1) | (S m ∩ I k).Nonempty}, I k) fun t i => by
      have n : 0 ≤ t * (m + 1 : ℕ) := mul_nonneg i.1.1 p.le
      have j : t ∈ I ⌊t * (m + 1 : ℕ)⌋₊ := ⟨(div_le_iff₀ p).2 (Nat.floor_le n), (lt_div_iff₀ p).2 (Nat.lt_floor_add_one _)⟩
      exact Set.mem_iUnion₂.2 ⟨_, mem_filter.2 ⟨mem_range.2 ((Nat.floor_lt n).2 (mul_lt_of_lt_one_left p i.1.2)), t, i, j⟩, j⟩).trans
        (measure_biUnion_finset_le ..))
    simp only [I, Real.volume_Ico, ← sub_div, add_sub_cancel_left, sum_const, ← ENNReal.ofReal_nsmul] at this
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), nsmul_eq_mul, mul_one_div, le_div_iff₀ p] at this
    convert this
  obtain ⟨x, s, a, b⟩ := (mem_filter.1 i).2
  have key t (j : t ∈ I k) : f t = f x := s.2 t (by
    obtain ⟨c, d⟩ := j
    rw [add_div] at b d
    push_cast at a b c d
    exact abs_le.2 ⟨by linarith, by linarith⟩)
  rw [key t j, key _ ⟨le_rfl, by gcongr; simp⟩]

variable (L) in
theorem exists_marks [Motives.HasReadings L] (r : ℕ) : ∃ c > 0, ∀ δ > 0, ∀ R, ∃ X : Marks L δ, Tilts X.toFun r R c := by
  obtain ⟨c, p, h⟩ := SteinbergRankThree.Line.hasPatterns (L := L) 1 one_pos (r + 1) (1 / 8) (by norm_num) (1 / 4) (by norm_num)
  refine ⟨c / 4, by positivity, fun δ q R => ?_⟩
  obtain ⟨P, bal, tilt⟩ := h δ q (r * R + R + 1)
  have mp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by convert (volume_preserving_funUnique (Fin 1) ℝ).symm
  obtain ⟨m, pm, s, sub, card, const⟩ := exists_good (f := fun t => P fun _ => t) ((mp.quasiMeasurePreserving.ae P.steady).mono fun t h =>
    (continuous_pi fun _ => continuous_id : Continuous fun (t : ℝ) (_ : Fin 1) => t).continuousAt.eventually h)
  have pm' : (0 : ℝ) < m := by simpa
  have inside {k} (i : k ∈ s) : Set.Ico (k / m : ℝ) ((k + 1) / m) ⊆ .Ico 0 1 :=
    Set.Ico_subset_Ico (by positivity) ((div_le_one pm').2 (by exact_mod_cast mem_range.1 (sub i)))
  let lift (t : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 t
  have mem t : lift t ∈ Set.Ico 0 1 := by simpa using (AddCircle.equivIco 1 0 t).2
  have coe t : (lift t : UnitAddCircle) = t := AddCircle.coe_equivIco
  refine ⟨⟨fun t => P fun _ => lift t, P.finite.subset (Set.range_comp_subset_range _ P.toFun), fun _ => P.neutral _, m, pm, s, sub, card,
    fun k => P fun _ => k / m, fun _ => P.neutral _, ?_, fun j Y => ?_⟩, fun u₀ u => ?_⟩
  · rintro k i _ ⟨t, j, rfl⟩
    have j := Set.Ioo_subset_Ico_self j
    rw [← const k i t j, show lift t = t from congrArg Subtype.val (AddCircle.equivIco_coe_eq (by simpa using inside i j))]
  · have b := bal.le_of_mem j Y P.neutral
    rw [← mp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _),
      show (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' SteinbergRankThree.Line.unitCube 1 = Set.Ico 0 1 by ext; simp [SteinbergRankThree.Line.unitCube]] at b
    let f (t : ℝ) := rk (Y ⊓ j (P fun _ => t))
    have int : IntegrableOn f (.Ico 0 1) := by
      refine .of_bound (by simp) (.restrict ?_) 1 (.of_forall fun t => by simpa [f, abs_of_nonneg] using rk_le_one _)
      have ae : ∀ᵐ t, ContinuousAt f t := (mp.quasiMeasurePreserving.ae P.steady).mono fun t h => EventuallyEq.continuousAt (y := f t)
        (((continuous_pi fun _ => continuous_id : Continuous fun (t : ℝ) (_ : Fin 1) => t).continuousAt.eventually h).mono fun _ e =>
          congrArg (fun X => rk (Y ⊓ j X)) e)
      rw [← Measure.restrict_eq_self_of_ae_mem (s := {t | ContinuousAt f t}) ae]
      exact ContinuousOn.aestronglyMeasurable (fun _ h => ContinuousAt.continuousWithinAt h) (measurableSet_of_continuousAt f)
    have le := setIntegral_mono_set (s := ⋃ k ∈ s, Set.Ico (k / m : ℝ) ((k + 1) / m)) int (.of_forall fun _ => rk_nonneg _) (Set.iUnion₂_subset fun k (i : k ∈ s) => inside i).eventuallyLE
    rw [integral_biUnion_finset _ (fun _ _ => measurableSet_Ico) (fun a _ b _ n => Set.disjoint_left.2 fun t x y => by
        have h₁ := (div_lt_div_iff_of_pos_right pm').1 (x.1.trans_lt y.2)
        have h₂ := (div_lt_div_iff_of_pos_right pm').1 (y.1.trans_lt x.2)
        norm_cast at h₁ h₂; omega) fun k i => int.mono_set (inside i),
      sum_congr rfl (g := fun k : ℕ => f (k / m) / m) fun k i => by
        rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => f (k / m)) fun t l => congrArg (fun X => rk (Y ⊓ j X)) (const k i t l)]
        simp [← sub_div, inv_mul_eq_div], ← sum_div] at le
    exact (div_le_iff₀' pm').1 (le.trans (b.trans_eq (by ring)))
  obtain ⟨Z, -, z, h⟩ := tilt (fun _ => lift u₀) (Fin.cons (fun _ => -1) fun i _ => lift (u i))
  refine ⟨Z, fun a l => ?_⟩
  let x := lift u₀ + ∑ i, a i * lift (u i)
  have e : lift (u₀ + ∑ i, a i • u i) = Int.fract x := by
    rw [show u₀ + ∑ i, a i • u i = (x : ℝ) by simp [x, ← zsmul_eq_mul, -zsmul_eq_mul, coe, QuotientAddGroup.mk_sum]]
    simp [lift]
  have b : |∑ i, a i * lift (u i)| ≤ r * R := (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (R : ℝ) fun i _ => by
    rw [abs_mul, abs_of_nonneg (mem _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mem _).2.le).trans (by exact_mod_cast l i)).trans (by simp))
  have := h (Fin.cons ⌊x⌋ a) (Fin.cases (by
    rw [Fin.cons_zero, ← Int.cast_le (R := ℝ)]; push_cast
    have := abs_le.1 b
    exact abs_le.2 ⟨by linarith [Int.lt_floor_add_one x, (mem u₀).1, R.cast_nonneg (α := ℝ)],
      by linarith [Int.floor_le x, (mem u₀).2, R.cast_nonneg (α := ℝ)]⟩) fun i => (l i).trans (by norm_cast; omega))
  rw [show (fun _ => lift u₀) + _ = fun _ : Fin 1 => Int.fract x by ext; simp [Fin.sum_univ_succ, Int.fract, -Int.self_sub_floor, x]; ring, excess_eq_rank_sub_rank_inf₂] at this
  simp only [e]; linarith

end Grand.Descent
