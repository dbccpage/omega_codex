import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Filter Submodule

variable {ι D : Type*} [AddCommGroup D] [Module ℚ D] {v : ι → D} {w : ι → ℝ}

theorem eventually_exists_sum_smul_eq_zero (hw : ∀ i, 0 < w i)
    (relation : ∀ l : Module.Dual ℚ D, HasSum (fun i => w i * l (v i)) 0) :
    ∀ᶠ s : Finset ι in atTop, ∃ a : ι → ℚ,
      (∀ i ∈ s, (a i : ℝ) ∈ Set.Ioo (w i / 2) (2 * w i)) ∧ ∑ i ∈ s, a i • v i = 0 := by
  classical
  obtain ⟨I, -, -, spans, indep⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℚ v) (Set.empty_subset Set.univ)
  have extend (u : ι → ℚ) : ∃ l : Module.Dual ℚ D, ∀ k ∈ I, l (v k) = u k := by
    let basis := Module.Basis.span indep.linearIndependent
    obtain ⟨l, hl⟩ := (basis.constr ℚ (u ·)).exists_extend
    exact ⟨l, fun k hk => by simp [← basis.constr_basis ℚ (u ·) ⟨k, hk⟩, ← hl, basis]⟩
  have finite : I.Finite := by
    obtain ⟨l, hl⟩ := extend fun k => ⌈(w k)⁻¹⌉
    have small : ∀ᶠ k in cofinite, w k * l (v k) < 1 :=
      (relation l).summable.tendsto_cofinite_zero.eventually_lt_const zero_lt_one
    exact (eventually_cofinite.1 small).subset fun k hk => by
      simpa [hl k hk, ← inv_le_iff_one_le_mul₀' (hw k)] using Int.le_ceil (w k)⁻¹
  lift I to Finset ι using finite
  choose l hl using fun k => extend (Pi.single k 1)
  have coordinates (i) :
      (∀ k ∉ I, l k (v i) = 0) ∧ ∀ s ≥ I, ∑ k ∈ s, l k (v i) • v k = v i := by
    obtain ⟨a, eq⟩ := (mem_span_image_finset_iff_exists_fun' ℚ).1 (spans ⟨i, trivial, rfl⟩)
    simp +contextual [← eq, hl, Pi.single_apply, Finset.inter_eq_right.2]
  let corrected (s : Finset ι) (u : ι → ℝ) (k) := u k - ∑ i ∈ s, u i * l k (v i)
  have small : ∀ᶠ s in atTop, ∀ k ∈ I, corrected s w k ∈ Set.Ioo (w k / 2) (2 * w k) :=
    I.eventually_all.2 fun k _ => (Tendsto.const_sub (w k) (relation (l k))).eventually_mem
      (Ioo_mem_nhds (by simp [hw k]) (by simp [hw k]))
  filter_upwards [small, eventually_ge_atTop I] with s mem subset
  have near : ∀ᶠ u in nhds w, ∀ k ∈ s, corrected s u k ∈ Set.Ioo (w k / 2) (2 * w k) := by
    refine s.eventually_all.2 fun k _ =>
      ContinuousAt.eventually_mem (by fun_prop) (isOpen_Ioo.mem_nhds ?_)
    by_cases basic : k ∈ I
    · exact mem k basic
    · simp [corrected, (coordinates _).1 k basic, hw k]
  obtain ⟨u, u_mem⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds near
  refine ⟨fun k => u k - ∑ i ∈ s, u i * l k (v i), by simpa [corrected] using u_mem, ?_⟩
  calc _ = ∑ k ∈ s, u k • v k - ∑ i ∈ s, u i • ∑ k ∈ s, l k (v i) • v k := by
        simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, mul_smul]
        rw [Finset.sum_comm]
    _ = 0 := by simp [(coordinates _).2 s subset]

theorem eventually_exists_sum_nsmul_mem_of_hasSum {V : AddSubgroup D} (hw : ∀ i, 0 < w i)
    (relation : ∀ l : Module.Dual ℚ D, (∀ x ∈ V, l x = 0) → HasSum (fun i => w i * l (v i)) 0) :
    ∀ᶠ s : Finset ι in atTop, ∃ d : ℕ, 0 < d ∧ ∃ b : ι → ℕ,
      (∀ i ∈ s, (b i / d : ℝ) ∈ Set.Ioo (w i / 2) (2 * w i)) ∧ ∑ i ∈ s, b i • v i ∈ V := by
  let W := span ℚ (V : Set D)
  have kills (l : Module.Dual ℚ (D ⧸ W)) (x) (hx : x ∈ V) : l (W.mkQ x) = 0 := by
    simp [(Quotient.mk_eq_zero W).2 (subset_span hx)]
  filter_upwards [eventually_exists_sum_smul_eq_zero (v := fun i => W.mkQ (v i)) hw
    fun l => relation (l ∘ₗ W.mkQ) (kills l)] with s ⟨a, a_mem, sum_eq⟩
  have exact : ∑ i ∈ s, a i • v i ∈ W :=
    (Quotient.mk_eq_zero W).1 (by simpa only [← map_smul, ← map_sum] using! sum_eq)
  obtain ⟨t, t_ne, multiple⟩ : ∃ t ≠ (0 : ℤ), t • ∑ i ∈ s, a i • v i ∈ V := by
    simpa [Submonoid.smul_def, ← mem_toAddSubgroup, span_int_eq] using
      multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ exact
  let d := (∏ i ∈ s, (a i).den) * t.natAbs
  have d_pos : 0 < d := by positivity
  have natural (i) (hi : i ∈ s) : ∃ b : ℕ, b = d * a i := by
    obtain ⟨e, he⟩ : (a i).den ∣ d := (Finset.dvd_prod_of_mem _ hi).mul_right _
    have pos : 0 < a i := Rat.cast_pos.1 ((half_pos (hw i)).trans (a_mem i hi).1)
    exact ⟨e * (a i).num.natAbs, by simp [he, abs_of_pos, pos, mul_comm _ (e : ℚ), mul_assoc]⟩
  choose! b hb using natural
  refine ⟨d, d_pos, b, fun i hi => ?_, ?_⟩
  · simpa [show (b i : ℝ) = d * a i from mod_cast hb i hi, d_pos.ne'] using a_mem i hi
  · have sum_b : ∑ i ∈ s, b i • v i = d • ∑ i ∈ s, a i • v i := by
      simp +contextual only [← Nat.cast_smul_eq_nsmul ℚ, hb, mul_smul, Finset.smul_sum]
    obtain ⟨e, he⟩ : t ∣ d := Int.dvd_natCast.2 (dvd_mul_left ..)
    rw [sum_b, ← natCast_zsmul, he, mul_comm, mul_smul]
    exact zsmul_mem multiple e
