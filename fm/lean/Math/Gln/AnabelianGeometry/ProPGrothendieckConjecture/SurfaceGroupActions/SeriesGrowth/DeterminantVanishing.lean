import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.ParallelRows

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Matrix Filter

section
variable {p h : ℕ} {C : Type} [NormedField C] [CharZero C] [Algebra Ab C]

theorem det_gr_nonneg {α : Ix h → C} {n : ℕ} {M : ℝ} {F : (Ix h → Ab) → C⟦X⟧} (H : GermsBoundedOnDisc p α 1 n M F) : 0 ≤ M := by
  have := H 0 1 0
  simp only [pow_zero, pow_one, mul_one, one_mul] at this
  exact (norm_nonneg _).trans this

theorem coeff_zero_dd (α : Ix h → C) (ζ : Ix h → Ab) (i : Ix h) : coeff 0 (dd α ζ i) = algebraMap Ab C (ζ i) - 1 := by
  simp [dd, ex, -coeff_zero_eq_constantCoeff, coeff_rescale, coeff_exp, Algebra.algebraMap_eq_smul_one]

theorem dd_one_ne_zero {α : Ix h → C} {i : Ix h} (hi : α i ≠ 0) : dd α 1 i ≠ 0 := by
  intro h0
  have := congrArg (coeff 1) h0
  simp [dd, ex, coeff_rescale, coeff_one, hi] at this

theorem det_vanish [IsUltrametricDist C] (hG : GrowthClosure) (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) {α : Ix h → C} (hα : ‖α‖ ≤ 1)
    {Φ : (Ix h → Ab) → Submodule C (Ix h → C)} (hD : Dim p Φ) (A : Matrix (Ix h) (Ix h) ((Ix h → Ab) → C⟦X⟧)) (a₀ : Ix h)
    (M : ℕ → Ix h → ℝ) (hM : ∀ n a, 0 ≤ M n a) (hA : ∀ n a j, ∃ L, GermsBoundedOnDisc p α L n (M n a) (A a j))
    (h1 : ∀ a j, coeff 0 (A a j 1) = 0)
    (ht : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ζ ≠ 1 → ∀ v ∈ Φ ζ, ∀ a, a ≠ a₀ → sy (fun j => coeff 0 (A a j ζ)) v = 0)
    (hl : Tendsto (fun n => (∏ a, M n a) * (∏ a, M n a) / (p : ℝ) ^ (n * (2 * h - 2))) atTop (nhds 0)) :
    (Matrix.of fun a j => A a j 1).det = 0 := by
  have hG := hG p h C hp hn α
  have : Nonempty (Ix h) := ⟨a₀⟩
  have hev : ∀ ζ, A.det ζ = (Matrix.of fun a j => A a j ζ).det := fun ζ =>
    RingHom.map_det (Pi.evalRingHom (fun _ : Ix h → Ab => C⟦X⟧) ζ) A
  have hdv : ∀ ζ : Ix h → Ab, ∃ g : C⟦X⟧, ∀ m, ζ ∈ PrimePowerTorsionTuples p m → A.det ζ * rescale (-1) (A.det ζ⁻¹) = X ^ (2 * h - 2) * g := by
    intro ζ
    by_cases hm : ∃ m, ζ ∈ PrimePowerTorsionTuples p m
    swap
    · exact ⟨0, fun m h' => (hm ⟨m, h'⟩).elim⟩
    obtain ⟨m, hm⟩ := hm
    suffices H : X ^ (2 * h - 2) ∣ A.det ζ * rescale (-1) (A.det ζ⁻¹) from H.imp fun g hg _ _ => hg
    by_cases hζ : ζ = 1
    · subst hζ
      refine Dvd.dvd.mul_right ?_ _
      rw [hev]
      refine (pow_dvd_pow _ ?_).trans (det_X_pow_dvd _ ⊤ fun v _ a => ?_)
      · simp; omega
      · simp only [Matrix.of_apply, h1, zero_mul, Finset.sum_const_zero]
    · have hm' : ζ⁻¹ ∈ PrimePowerTorsionTuples p m := fun i => by
        have := hm i
        simp [this]
      have hζ' : ζ⁻¹ ≠ 1 := by simpa using hζ
      have d1 := X_pow_dvd_det_of_rows_orthogonal (Matrix.of fun a j => A a j ζ) a₀ (Φ ζ) (ht m ζ hm hζ)
      have d2 := X_pow_dvd_det_of_rows_orthogonal (Matrix.of fun a j => A a j ζ⁻¹) a₀ (Φ ζ⁻¹) (ht m ζ⁻¹ hm' hζ')
      rw [← hev] at d1 d2
      have d3 := map_dvd (rescale (-1 : C)) d2
      rw [map_pow, rescale_neg_one_X, neg_pow] at d3
      have d4 := mul_dvd_mul d1 (Dvd.dvd.trans (Dvd.intro_left _ rfl) d3)
      rw [← pow_add] at d4
      have := (hD m ζ hm hζ).2
      exact (pow_dvd_pow _ (by omega)).trans d4
  choose G hGe using hdv
  have h1T : ∀ m, (1 : Ix h → Ab) ∈ PrimePowerTorsionTuples p m := fun m i => by simp
  have hB : ∀ n, Bd (p ^ 2 : ℝ)⁻¹ ((∏ a, M n a) * (∏ a, M n a) / (p : ℝ) ^ (n * (2 * h - 2))) (G 1) := by
    intro n
    have hG := (hG n hα).2
    have h0 : 0 ≤ ∏ a, M n a := Finset.prod_nonneg fun b _ => hM n b
    obtain ⟨L, hL⟩ := det_size (fun m F => ∃ L, GermsBoundedOnDisc p α L n m F) (by
      rintro m F m' F' a b ⟨L, hL⟩ ⟨L', hL'⟩
      obtain ⟨L₀, x, y⟩ := (hG L m F a hL).2.2.2 L' m' F' b hL'
      exact ⟨⟨_, x⟩, _, y⟩) (M n) (hM n) A (hA n)
    obtain ⟨L₀, x, -⟩ := (hG _ _ _ h0 hL).2.2.2 _ _ _ h0 (hG _ _ _ h0 hL).2.1
    have y := (hG _ _ _ (mul_nonneg h0 h0) x).2.2.1 (2 * h - 2) G fun ζ hζ => hGe ζ _ hζ
    exact (hG _ _ _ (by positivity) y).1 1 (h1T _)
  have hG0 : G 1 = 0 := by
    ext k
    have := ge_of_tendsto' hl fun n => hB n k
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have h2 : (0 : ℝ) < ((p ^ 2 : ℝ)⁻¹) ^ k := by positivity
    have := nonpos_of_mul_nonpos_left this h2
    simpa using this
  have := hGe 1 0 (h1T 0)
  rw [hG0, mul_zero, inv_one, hev] at this
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact rescale_injective (a := (-1 : C)) (by simp) (by rw [h, map_zero])
end

theorem det_lim {p : ℕ} (hp : 1 < p) (b c : ℝ) (r : ℕ) :
    Tendsto (fun n : ℕ => (b * (p : ℝ) ^ (n * (1 / 3 : ℝ)) * (c * (p : ℝ) ^ (n * (1 / 2 : ℝ))) ^ r) *
      (b * (p : ℝ) ^ (n * (1 / 3 : ℝ)) * (c * (p : ℝ) ^ (n * (1 / 2 : ℝ))) ^ r) / (p : ℝ) ^ (n * (r + 1))) atTop (nhds 0) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨t, ht, h6⟩ : ∃ t : ℝ, 1 < t ∧ (p : ℝ) = t ^ 6 :=
    ⟨(p : ℝ) ^ ((6 : ℕ) : ℝ)⁻¹, Real.one_lt_rpow hp1 (by norm_num), (Real.rpow_inv_natCast_pow hp0.le (by norm_num)).symm⟩
  have ht0 : 0 < t := by linarith
  have e3 : ∀ n : ℕ, (p : ℝ) ^ (n * (1 / 3 : ℝ)) = (t ^ n) ^ 2 := fun n => by
    rw [h6, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    congr 1; push_cast; ring
  have e2 : ∀ n : ℕ, (p : ℝ) ^ (n * (1 / 2 : ℝ)) = (t ^ n) ^ 3 := fun n => by
    rw [h6, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    congr 1; push_cast; ring
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (t ^ 2)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht two_ne_zero))).const_mul ((b * c ^ r) ^ 2)
  rw [mul_zero] at hl
  refine hl.congr fun n => ?_
  rw [e3, e2, h6, inv_pow]
  field_simp
  ring

theorem det_holds : GrowthClosure → RowsFullRank → DoubleZeroExcludesGoodForm := by
  intro hG hR p h C _ _ _ _ hp hn α y Φ b n c B hα hα0 hD ⟨F0, h0⟩ ⟨y', F, hF, _, hB⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hα0
  replace hi : α i ≠ 0 := hi
  obtain ⟨s, hs⟩ := hR p h C hp hn α Φ _ c B n y' F i hi hF hB
  have hh : 1 ≤ h := by rcases i with i | i <;> exact i.pos
  let σ : Ix h ≃ Fin (2 * h - 2 + 1 + 1) := Fintype.equivFinOfCardEq (by simp; omega)
  have h1T : (1 : Ix h → Ab) ∈ PrimePowerTorsionTuples p 0 := fun i => by simp
  have hdi := dd_one_ne_zero hi
  have hd1 : ∀ j, coeff 0 (dd α 1 j) = 0 := fun j => by simp [coeff_zero_dd, -coeff_zero_eq_constantCoeff]
  obtain ⟨x, z, hx, hxz⟩ := det_par σ _ hs (symplecticPairingDual _ h (dd α 1)) (Pi.single i.swap (dd α 1 i)) (F0 i · 1)
    (fun a => by
      rw [← symplectic_eq_dotProduct_pairingDual]
      induction a using Fin.cases with
      | zero => exact symplectic_self_eq_zero _
      | succ l => exact (hF (s l)).ker 0 1 h1T i)
    (by rw [← symplectic_eq_dotProduct_pairingDual]; exact h0.ker 0 1 h1T i)
    (by rw [single_dotProduct]; rcases i with i | i <;> simpa [symplecticPairingDual] using hdi)
    (fun l => by
      let u : Fin (2 * h - 2 + 1 + 1) → Ix h → (Ix h → Ab) → C⟦X⟧ :=
        Fin.cons (Pi.single i.swap (dd α · i)) (Fin.cons (fun j ζ => dd α ζ j) (Function.update (fun l => F (s l) i) l (F0 i)))
      let m : ℕ → Fin (2 * h - 2 + 1 + 1) → ℝ := fun k =>
        Fin.cons 1 (Fin.cons 1 (Function.update (fun _ => c * (p : ℝ) ^ (k * (1 / 2 : ℝ))) l (b * (p : ℝ) ^ (k * (1 / 3 : ℝ)))))
      have hc : ∀ T : Fin (2 * h - 2 + 1 + 1) → Prop, T 0 → T (Fin.succ 0) → T l.succ.succ →
          (∀ l' : Fin (2 * h - 2), l' ≠ l → T l'.succ.succ) → ∀ a, T a := by
        intro T t0 t1 t2 t3 a
        induction a using Fin.cases with
        | zero => exact t0
        | succ a =>
          induction a using Fin.cases with
          | zero => exact t1
          | succ a =>
            by_cases ha : a = l
            · exact ha ▸ t2
            · exact t3 a ha
      have H := det_vanish hG hp hn hα hD (Matrix.of fun a => u (σ a)) (σ.symm 0) (fun k a => m k (σ a))
        (fun k a => by
          refine hc (fun a => 0 ≤ m k a) zero_le_one zero_le_one ?_ ?_ (σ a)
          · simp only [m, Fin.cons_succ, Function.update_self]
            exact det_gr_nonneg (h0.gr i i k)
          · intro l' hl'
            simp only [m, Fin.cons_succ, Function.update_of_ne hl']
            exact det_gr_nonneg ((hF (s l)).gr i i k))
        (fun k a j => by
          have g := hG p h C hp hn α k hα
          refine hc (fun a => ∃ L, GermsBoundedOnDisc p α L k (m k a) (u a j)) ?_ ⟨1, g.1 j⟩ ?_ ?_ (σ a)
          · simp only [m, u, Fin.cons_zero]
            by_cases hj : j = i.swap
            · subst hj
              rw [Pi.single_eq_same]; exact ⟨1, g.1 i⟩
            · rw [Pi.single_eq_of_ne hj]
              obtain ⟨L, -, hL⟩ := (g.2 _ _ _ zero_le_one (g.1 i)).2.2.2 _ _ _ zero_le_one (g.1 i)
              rw [sub_self, max_self] at hL
              exact ⟨L, hL⟩
          · simp only [m, u, Fin.cons_succ, Function.update_self]
            exact ⟨1, h0.gr i j k⟩
          · intro l' hl'
            simp only [m, u, Fin.cons_succ, Function.update_of_ne hl']
            exact ⟨1, (hF (s l')).gr i j k⟩)
        (fun a j => by
          refine hc (fun a => coeff 0 (u a j 1) = 0) ?_ (hd1 j) ?_ ?_ (σ a)
          · simp only [u, Fin.cons_zero]
            by_cases hj : j = i.swap
            · subst hj
              rw [Pi.single_eq_same]; exact hd1 i
            · rw [Pi.single_eq_of_ne hj]; simp
          · simp only [u, Fin.cons_succ, Function.update_self]
            exact (h0.one i j).1
          · intro l' hl'
            simp only [u, Fin.cons_succ, Function.update_of_ne hl']
            exact ((hF (s l')).one i j).1)
        (fun k ζ hk hζ v hv a ha => by
          refine hc (fun a => a ≠ 0 → sy (fun j => coeff 0 (u a j ζ)) v = 0) (fun h' => (h' rfl).elim) ?_ ?_ ?_ (σ a)
            fun h' => ha (by rw [← h', Equiv.symm_apply_apply])
          · intro _
            simp only [u, Fin.cons_succ, Fin.cons_zero, coeff_zero_dd]
            exact (hD k ζ hk hζ).1 v hv
          · intro _
            simp only [u, Fin.cons_succ, Function.update_self]
            exact h0.tor k ζ hk i v hv
          · intro l' hl' _
            simp only [u, Fin.cons_succ, Function.update_of_ne hl']
            exact (hF (s l')).tor k ζ hk i v hv)
        (by
          have hr : 2 * h - 2 - 1 + 1 = 2 * h - 2 := by have := l.pos; omega
          have := det_lim hp.one_lt b c (2 * h - 2 - 1)
          rw [hr] at this
          refine this.congr fun k => ?_
          rw [Equiv.prod_comp σ (m k)]
          simp only [m, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
          rw [Finset.prod_update_of_mem (Finset.mem_univ l), Finset.prod_const, Finset.card_univ_sdiff,
            Fintype.card_fin, Finset.card_singleton])
      rw [← H]
      congr 1
      ext1 a j
      simp only [Matrix.of_apply]
      generalize σ a = a
      revert a
      refine hc _ ?_ ?_ ?_ ?_
      · simp only [u, Fin.cons_zero]
        by_cases hj : j = i.swap
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      · simp only [u, Fin.cons_succ, Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero l).symm]
      · simp only [u, Fin.cons_succ, Function.update_self]
      · intro l' hl'
        simp only [u, Fin.cons_succ, Function.update_of_ne hl', Function.update_of_ne ((Fin.succ_injective _).ne hl')])
  have hii : F0 i i 1 = 0 := by
    ext k
    have := congrArg (coeff k) (h0.alt 0 1 h1T i i)
    rw [map_neg] at this
    rw [map_zero]
    linear_combination this / 2
  have hz : z = 0 := by simpa [hii, hdi] using congrFun hxz i
  have hj : ∀ j, α i * y j - α j * y i = 0 := fun j => by
    have : F0 i j 1 = 0 := by simpa [hz, hx] using congrFun hxz j
    rw [← (h0.one i j).2, this, map_zero]
  intro j k
  apply mul_left_cancel₀ hi
  linear_combination α j * hj k - α k * hj j

end ProPGrothendieck.SeriesGrowthTranscendence
