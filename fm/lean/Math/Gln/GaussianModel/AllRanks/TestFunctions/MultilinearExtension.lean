import Gln.GaussianModel.AllRanks.TestFunctions.WaveExpansion

noncomputable section

namespace Grand.Test

open MeasureTheory Filter Topology 𝔸

variable {ι κ 𝕜 F : Type} [Fintype ι] [Fintype κ] [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {N k : ℕ} {M : ℝ}

theorem integral_columns (f : κ → (ι → 𝔸) → 𝕜) : ∫ x : ι × κ → 𝔸, ∏ c, f c (fun i => x (i, c)) = ∏ c, ∫ x, f c x := by
  let e : (κ → ι → 𝔸) ≃ᵐ (ι × κ → 𝔸) := ⟨⟨fun x p => x p.2 p.1, fun x c i => x (i, c), fun _ => rfl, fun _ => rfl⟩,
    show Measurable fun (x : κ → ι → 𝔸) (p : ι × κ) => x p.2 p.1 by fun_prop, measurable_pi_iff.2 fun c => measurable_pi_iff.2 fun i => measurable_pi_apply (i, c)⟩
  have : MeasurePreserving e := ⟨e.measurable, (Measure.pi_eq fun s _ => by
    rw [e.map_apply, show e ⁻¹' Set.univ.pi s = Set.univ.pi fun c => Set.univ.pi fun i => s (i, c) from
      Set.ext fun x => ⟨fun h c _ i => h (i, c), fun h p => h p.2 trivial p.1⟩]
    simp only [volume_pi_pi, Fintype.prod_prod_type_right]).symm⟩
  exact (this.integral_comp' _).symm.trans (integral_fintype_prod_volume_eq_prod f)

theorem coeff_columns (φ : κ → Test ι 𝕜) (j : WaveIndex (ι × κ)) : coeff j (columns φ) = ∏ c, coeff (j.part (·, c)) (φ c) := by
  simp only [coeff_apply, ← integral_columns, wave_eq_columns, columns_apply, Finset.prod_smul]

theorem transform_columns (φ : κ → Test ι ℂ) : transform (columns φ) = columns fun c => transform (φ c) := by
  ext; simp only [transform_apply, columns_apply, ← integral_columns, smul_eq_mul, Finset.prod_mul_distrib, ← WaveIndex.psi_sum, Finset.sum_neg_distrib,
    dotProduct, Fintype.sum_prod_type_right]

variable (𝕜) in
def ofReal : Test ι ℝ →ₗ[ℝ] Test ι 𝕜 := map RCLike.ofRealCLM

@[simp] theorem ofReal_apply (φ : Test ι ℝ) (x) : ofReal 𝕜 φ x = φ x := rfl
@[simp] theorem ofReal_real (φ : Test ι ℝ) : ofReal ℝ φ = φ := rfl
@[simp] theorem ofReal_complex (φ : Test ι ℝ) : ofReal ℂ φ = toComplex φ := rfl

theorem sums_scalar (φ : Test ι 𝕜) : Sums (fun j => coeff j φ • ofReal 𝕜 (modulatedWindow j)) φ.level φ := by
  convert φ.sums_wave_smulRight_coeff using 2; ext; simp [RCLike.real_smul_eq_coe_mul, mul_comm]

theorem BoundedAt.mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Test ι E → F} {D : ℕ} (b : BoundedAt T N) (d : D ∣ N) : BoundedAt T D :=
  b.imp fun _ ⟨C, h⟩ => ⟨C, fun φ l => h φ (l.trans d)⟩

theorem eq_of_waves {S T : Test ι 𝕜 →ₗ[𝕜] F} (a : BoundedAt S N) (b : BoundedAt T N)
    (h : ∀ j : WaveIndex ι, j.Fits N → S (ofReal 𝕜 (modulatedWindow j)) = T (ofReal 𝕜 (modulatedWindow j))) (n : N ≠ 0) {φ : Test ι 𝕜} (d : φ.level ∣ N) : S φ = T φ := by
  refine (φ.sums_scalar.apply (a.mono d)).unique ((φ.sums_scalar.apply (b.mono d)).congr_fun fun j => ?_)
  obtain z | z := eq_or_ne (coeff j φ) 0
  · simp [z]
  · rw [map_smul, map_smul, h j ((fits_of_coeff z).imp (lattice_inv_le d n ·) (lattice_inv_le d n ·))]

def synth (v : WaveIndex ι → F) (φ : Test ι 𝕜) : F := ∑' j, coeff j φ • v j

def WaveIndex.Moderate (v : WaveIndex ι → F) (N k : ℕ) (M : ℝ) : Prop := N ≠ 0 ∧ ∀ j : WaveIndex ι, j.Fits N → ‖v j‖ ≤ M * j.size ^ k

namespace WaveIndex.Moderate

variable {v : WaveIndex ι → F} {φ ψ : Test ι 𝕜}

theorem nonneg (h : Moderate v N k M) : 0 ≤ M := by simpa [size] using (norm_nonneg _).trans (h.2 0 (by simp [Fits]))

theorem term_le (h : Moderate v N k M) (d : φ.level ∣ N) (j) : ‖coeff j φ • v j‖ ≤ M * (j.size ^ k * ‖coeff j φ‖) := by
  obtain z | z := eq_or_ne (coeff j φ) 0
  · simp [z]
  · grw [norm_smul, h.2 j ((fits_of_coeff z).imp (lattice_inv_le d h.1 ·) (lattice_inv_le d h.1 ·)), mul_comm, mul_assoc]

variable [CompleteSpace F]

theorem hasSum (h : Moderate v N k M) (d : φ.level ∣ N) : HasSum (fun j => coeff j φ • v j) (synth v φ) :=
  (((φ.summable_coeff k).mul_left M).of_norm_bounded (h.term_le d)).hasSum

theorem add (h : Moderate v N k M) (a : φ.level ∣ N) (b : ψ.level ∣ N) : synth v (φ + ψ) = synth v φ + synth v ψ :=
  (tsum_congr fun j => by rw [map_add, add_smul]).trans ((h.hasSum a).add (h.hasSum b)).tsum_eq

end WaveIndex.Moderate

theorem synth_smul (v : WaveIndex ι → F) (c : 𝕜) (φ : Test ι 𝕜) : synth v (c • φ) = c • synth v φ := by
  simp only [synth, coeff_smul, smul_assoc, tsum_const_smul'']

variable (ι 𝕜) in
theorem norm_synth_le (k : ℕ) : ∃ l, ∃ C > 0, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {v : WaveIndex ι → F} {N M}, WaveIndex.Moderate v N k M →
    ∀ φ : Test ι 𝕜, φ.level ∣ N → ‖synth v φ‖ ≤ M * (C * ((N : ℝ) ^ (9 * Fintype.card ι) * φ.seminorm l)) := by
  obtain ⟨l, C, p, h⟩ := tsum_coeff_le ι 𝕜 k
  refine ⟨l, C, p, fun {F _ _ v N M} m φ d => (tsum_of_norm_bounded ((φ.summable_coeff k).hasSum.mul_left M) (m.term_le d)).trans ?_⟩
  have := m.nonneg
  have := φ.seminorm_nonneg l
  grw [h, Nat.le_of_dvd m.1.bot_lt d]

def extend (T : (κ → Test ι ℝ) → F) (Ψ : Test (ι × κ) 𝕜) : F := synth (fun j => T fun c => modulatedWindow (j.part (·, c))) Ψ

theorem WaveIndex.size_part_le (j : WaveIndex ι) {f : κ → ι} (h : f.Injective) : (j.part f).size ≤ j.size := by
  have (t : ι → ℚ) : ‖real (rat (t ∘ f))‖ ≤ ‖real (rat t)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt ((Finset.sum_map .univ ⟨f, h⟩ (‖real (rat t) ·‖ ^ 2)).ge.trans (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _))
  unfold size; gcongr <;> apply this

variable (ι κ) in
theorem moderate_extend (k : ℕ) : ∃ C > 0, ∀ {F : Type} [NormedAddCommGroup F] {T : (κ → Test ι ℝ) → F} {N M}, N ≠ 0 → 0 ≤ M →
    (∀ φ : κ → Test ι ℝ, (∀ c, (φ c).level ∣ N) → ‖T φ‖ ≤ M * ∏ c, (φ c).seminorm k) →
    WaveIndex.Moderate (fun j : WaveIndex (ι × κ) => T fun c => modulatedWindow (j.part (·, c))) N (k * Fintype.card κ) (M * C) := by
  obtain ⟨C, p, h⟩ := seminorm_wave_le_size_pow ι k
  refine ⟨C ^ Fintype.card κ, by positivity, fun n m b => ⟨n, fun j f => (b _ fun c => (f.part _).level_dvd).trans ?_⟩⟩
  rw [mul_assoc, pow_mul, ← mul_pow, ← Finset.card_univ, ← Finset.prod_const]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => seminorm_nonneg ..) fun c _ => ?_) m
  have := (j.part (·, c)).one_le_size
  grw [h, j.size_part_le (Prod.mk_left_injective c)]

theorem tendsto_multilinear {α : Type} {l : Filter α} (T : MultilinearMap 𝕜 (fun _ : κ => Test ι 𝕜) F)
    (b : ∀ φ : κ → Test ι 𝕜, (∀ c, (φ c).level ∣ N) → ‖T φ‖ ≤ M * ∏ c, (φ c).seminorm k) {φ : κ → Test ι 𝕜} {ψ : α → κ → Test ι 𝕜}
    (d : ∀ c, (φ c).level ∣ N) (e : ∀ a c, (ψ a c).level ∣ N) (t : ∀ c, Tendsto (fun a => (φ c - ψ a c).seminorm k) l (𝓝 0)) :
    Tendsto (fun a => T (ψ a)) l (𝓝 (T φ)) := by
  classical
  have (s : Finset κ) : Tendsto (fun a => T (s.piecewise (ψ a - φ) φ)) l (𝓝 (if s = ∅ then T φ else 0)) := by
    split_ifs with z
    · subst z; simpa using tendsto_const_nhds (x := T φ) (f := l)
    obtain ⟨c, m⟩ := Finset.nonempty_of_ne_empty z
    refine squeeze_zero_norm (fun a => b _ fun c => by by_cases m : c ∈ s <;> simp [m, d, level_sub_dvd (e a c) (d c)]) ?_
    rw [← mul_zero M, ← Finset.prod_eq_zero (f := fun c => if c ∈ s then 0 else (φ c).seminorm k) (Finset.mem_univ c) (by simp [m])]
    refine (tendsto_finsetProd _ fun c _ => ?_).const_mul M
    by_cases m : c ∈ s
    · simpa [m, ← seminorm_neg (φ c - _)] using t c
    · simpa [m] using tendsto_const_nhds (x := (φ c).seminorm k) (f := l)
  simpa only [← T.map_add_univ, sub_add_cancel, Fintype.sum_ite_eq'] using tendsto_finsetSum .univ fun s _ => this s

theorem extend_columns [CompleteSpace F] (T : MultilinearMap 𝕜 (fun _ : κ => Test ι 𝕜) F) (n : N ≠ 0) (m : 0 ≤ M)
    (b : ∀ φ : κ → Test ι 𝕜, (∀ c, (φ c).level ∣ N) → ‖T φ‖ ≤ M * ∏ c, (φ c).seminorm k) {φ : κ → Test ι 𝕜} (d : ∀ c, (φ c).level ∣ N) :
    extend (fun ψ => T fun c => ofReal 𝕜 (ψ c)) (columns φ) = T φ := by
  classical
  obtain ⟨C, -, h⟩ := moderate_extend ι κ k
  let e : (κ → WaveIndex ι) ≃ WaveIndex (ι × κ) := ⟨fun J => (fun p => (J p.2).1 p.1, fun p => (J p.2).2 p.1), fun j c => j.part (·, c), fun _ => rfl, fun _ => rfl⟩
  replace h := (h (T := fun ψ => T fun c => ofReal 𝕜 (ψ c)) n m fun ψ l => (b _ fun c => (level_map_dvd ..).trans (l c)).trans <|
    mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => seminorm_nonneg ..) fun c _ => (seminorm_map_le ..).trans (by simp)) m).hasSum (level_columns_dvd d)
  have t : Tendsto (fun S : Finset (WaveIndex ι) => Fintype.piFinset fun _ : κ => S) atTop atTop := tendsto_atTop.2 fun A =>
    (A.eventually_all.2 fun J _ => eventually_all.2 fun c => eventually_ge_atTop {J c}).mono fun S l J m => by simpa using l J m
  refine tendsto_nhds_unique (Tendsto.comp (e.hasSum_iff.2 h) t) <| (tendsto_multilinear T b d (fun S c => level_sum_dvd fun j _ => ((φ c).sums_scalar.level j).trans (d c))
    fun c => (φ c).sums_scalar.tendsto k).congr fun S => ?_
  simp only [T.map_sum_finset, T.map_smul_univ, Function.comp, coeff_columns]; rfl

end Grand.Test
