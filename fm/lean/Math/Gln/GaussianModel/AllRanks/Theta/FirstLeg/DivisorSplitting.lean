import Gln.GaussianModel.AllRanks.Theta.FirstLeg.Correlation
import Gln.GaussianModel.AllRanks.SmallDirections.VanishingApproximation
namespace Grand.Theta
open Filter Topology MeasureTheory 𝔸 Scalar Test ComplexConjugate Function
variable {n N : ℕ} {K : Set (Fin n → 𝔸)} {σ : Test (Fin n) ℝ} {t : Fin n → 𝔸}

def Splits (K : Set (Fin n → 𝔸)) (φ : Test (Fin n) ℂ) : Prop := ∃ N ≠ 0, φ.level ∣ N ∧ ∀ ε > 0, ∃ κ ν : Test (Fin n) ℂ, κ.level ∣ N ∧ ν.level ∣ N ∧
  Disjoint (tsupport κ) (tsupport ν) ∧ (∀ ξ ∈ K, transform κ ξ = 0 ∧ transform ν ξ = 0) ∧ ‖corr κ ν - embed φ‖ < ε

theorem check_translate (t) (σ : Test (Fin n) ℝ) : check (Test.translate t σ) = modulate t (check σ) :=
  transform_injective (by rw [transform_modulate, transform_check, transform_check]; rfl)

theorem exists_narrow {U : Set (Euc (Fin n))} (u : U ∈ 𝓝 0) (z : N ≠ 0) :
    ∃ χ : Test (Fin n) ℝ, χ.level ∣ N ∧ (∀ x, 0 ≤ χ x) ∧ ∫ x, χ x = 1 ∧ tsupport χ ⊆ {x | real x ∈ U ∧ finite x ∈ lattice (Fin n) N} := by
  obtain ⟨f, s, c, d, r, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) u
  have e := cell_apply (c.toSchwartzMap d) 0 (Nat.cast_ne_zero.2 z)
  have l := level_cell_dvd (c.toSchwartzMap d) (zero_mem _) (dvd_refl N)
  generalize cell (c.toSchwartzMap d) _ _ = χ at e l
  have p (x) : 0 ≤ χ x := by rw [e]; split; exacts [(r ⟨_, rfl⟩).1, le_rfl]
  have q := integral_pos_of_integrable_nonneg_nonzero χ.continuous χ.integrable p (x := 0) (by simp [e, one])
  refine ⟨(∫ x, χ x)⁻¹ • χ, (level_smul_dvd ..).trans l, fun x => mul_nonneg (by positivity) (p x), by simp [integral_const_mul, q.ne'],
    fun x m => And.imp_left (s ·) (closure_minimal (fun x h => ?_)
      (((isClosed_tsupport f).preimage (f := real) (by fun_prop)).inter (isCompact_lattice.isClosed.preimage (f := finite) (by fun_prop))) m)⟩
  have := right_ne_zero_of_mul h
  simp [e] at this; exact ⟨subset_tsupport _ this.2, this.1⟩

theorem splits_translate [NeZero n] (l : σ.level ∣ N) (z : N ≠ 0) (mass : ∫ x, σ x = 0) (r : real t = 0) (far : ∀ ξ ∈ K, finite (ξ - t) ∉ lattice (Fin n) (N : ℚ)⁻¹) :
    Splits K (check (Test.translate t σ)) := by
  obtain ⟨M, M0, d, m⟩ := (divisible_ne_zero.and ((divisible_dvd z).and (eventually_mem_lattice (finite t)))).exists
  have level {S : Test (Fin n) ℂ} (l : S.level ∣ N) := level_modulate_dvd (l.trans d) m
  have zero {S : Test (Fin n) ℂ} (l : S.level ∣ N) {ξ} (m : ξ ∈ K) : transform (modulate t S) ξ = 0 :=
    transform_modulate t S ▸ not_not.1 (mt (lives ((level_transform_dvd S).trans l) z _) (far ξ m))
  have norm (S : Test (Fin n) ℂ) : ‖embed (modulate t S)‖ ≤ ‖embed S‖ := by simpa [r] using norm_embed_modulate t S
  have supp (S : Test (Fin n) ℂ) : tsupport (modulate t S) ⊆ tsupport S := closure_mono fun x => right_ne_zero_of_mul
  rw [check_translate]
  refine ⟨M, M0, level ((level_check σ).trans l), fun ε p => ?_⟩
  obtain ⟨κ, lκ, off, near⟩ := exists_cutoff (check σ) (by simp [← integral_transform, integral_complex_ofReal, mass]) ((level_check σ).trans l) z
    (div_pos p three_pos)
  replace near : ‖embed (check σ - κ)‖ ≤ ε / 3 := le_trans (norm_embed_le_iff.2 fun x => have := weight_pos x;
    ⟨by grw [norm_le_decay]; gcongr; simp, by grw [norm_le_decay]; gcongr; simp⟩) near
  have per {x y} := (hasLevel_iff.2 ⟨z, lκ⟩).periodic (x := x) (y := y)
  have lim : Tendsto (fun u : Euc (Fin n) => vec u 0) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ rfl
  obtain ⟨U, h, o, u⟩ := eventually_nhds_iff.1 <| lim.eventually <| (notMem_tsupport_iff_eventuallyEq.1 off).and <|
    (tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_embed κ).tendsto 0)).eventually_le_const (div_pos p three_pos)
  obtain ⟨χ, lχ, pos, one, sub⟩ := exists_narrow (o.mem_nhds u) z
  replace lχ : (toComplex χ).level ∣ N := (level_map_dvd ..).trans lχ
  refine ⟨_, _, level lκ, level lχ, .mono (supp _) ((supp _).trans ((closure_mono fun x => by simp).trans sub)) (.closure_left ?_ ?_), fun ξ m => ⟨zero lκ m, zero lχ m⟩, ?_⟩
  · exact Set.disjoint_right.2 fun x m ne => ne ((per (by simp) (by simpa using m.2)).trans (h _ m.1).1)
  · exact (o.preimage (f := real) (by fun_prop)).inter ((isOpen_lattice (by simpa)).preimage (f := finite) (by fun_prop))
  rw [corr, ← one_smul ℝ (embed (modulate t (check σ))), ← one, ← integral_smul_const, ← integral_sub (integrable_conj_smul_translate ..) (χ.integrable.smul_const _)]
  refine (norm_integral_le_of_norm_le (χ.integrable.mul_const (ε / 3 + ε / 3)) (.of_forall fun y => ?_)).trans_lt (by rw [integral_mul_const, one]; linarith)
  by_cases m : χ y = 0; simp [m]
  replace m := sub (subset_tsupport _ m)
  rw [← map_smul, ← embed_smul, ← map_sub, show _ - χ y • modulate t (check σ) = χ y • modulate t (Test.translate (-vec (real y) 0) κ - Test.translate (-0) κ - (check σ - κ)) from
    Test.ext fun x => by
      have : conj (psi (t ⬝ᵥ y) : ℂ) * psi (t ⬝ᵥ y) = 1 := by simp [← Circle.coe_inv_eq_conj]
      simp [coe_psi_add, @per (x + y) (x + vec (real y) 0) (by simp) (by simpa using m.2)]
      linear_combination χ y * psi (t ⬝ᵥ x) * κ (x + vec (real y) 0) * this, embed_smul, norm_smul_of_nonneg (pos y)]
  exact mul_le_mul_of_nonneg_left (by grw [norm, map_sub, norm_sub_le, near, map_sub, (h _ m.1).2]) (pos y)

theorem splits_sub {χ : Test (Fin n) ℝ} {p : ℕ} (l : σ.level ∣ N) (lχ : χ.level ∣ N) (z : N ≠ 0) (one : ∀ x, σ x ≠ 0 → χ x = 1) (two : 1 < p)
    (k : ∀ ξ ∈ K, χ ξ = 0 ∧ finite ξ ∈ lattice (Fin n) (N : ℚ)⁻¹) (r : real t = 0) (period : p • finite t ∈ lattice (Fin n) N)
    (far : ∀ j : ℤ, j • finite t ∈ lattice (Fin n) (N : ℚ)⁻¹ → (p : ℤ) ∣ j) : Splits K (check (σ - Test.translate t σ)) := by
  let ω := ∑ j ∈ Finset.range p, Test.translate (j • t) χ
  have sum {x i} (lt : i < p) (m : finite (x - i • t) ∈ lattice (Fin n) (N : ℚ)⁻¹) : ω x = χ (x - i • t) :=
    (Test.sum_apply ..).trans <| Finset.sum_eq_single_of_mem i (by simpa) fun j a ne => by_contra fun h =>
      ne (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 (far _ (by
        simpa only [map_sub, map_nsmul, sub_sub_sub_cancel_left, sub_smul, natCast_zsmul] using sub_mem (lives lχ z _ h) m))) (by simpa using a) lt)
  have prod (x) {i} (lt : i < p) : σ (x - i • t) * ω x = σ (x - i • t) := by
    by_cases h : σ (x - i • t) = 0; rw [h, zero_mul]; rw [sum lt (lives l z _ h), one _ h, mul_one]
  replace prod (x) : (σ - Test.translate t σ) x * ω x = (σ - Test.translate t σ) x := by
    simpa [sub_mul] using congr($(prod x (zero_lt_one.trans two)) - $(prod x two))
  have key (x) : transform (check (σ - Test.translate t σ)) x * conj (transform (check ω) x) = transform (check (σ - Test.translate t σ)) x := by
    simp only [transform_check, toComplex_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, prod]
  refine ⟨(check (σ - Test.translate t σ)).level * (check ω).level, by simp, dvd_mul_right .., fun ε q => ⟨_, _, dvd_mul_right .., dvd_mul_left .., ?_, fun ξ m => ?_, ?_⟩⟩
  · have geom {φ : Test (Fin n) ℝ} (l : φ.level ∣ N) {x} (h : check φ x ≠ 0) : (∑ j ∈ Finset.range p, (psi (t ⬝ᵥ x) : ℂ) ^ j) * (1 - psi (t ⬝ᵥ x)) = 0 := by
      rw [geom_sum_mul_neg, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, ← smul_dotProduct, dotProduct_comm,
        psi_congr (y := 0) z (by rw [map_nsmul]; simp [r]) (by rwa [map_zero, sub_zero, map_nsmul]) (lives ((level_check φ).trans l) z x h)]
      simp
    refine Set.disjoint_of_subset (closure_minimal (t := {x | ∑ j ∈ Finset.range p, (psi (t ⬝ᵥ x) : ℂ) ^ j = 0}) (fun x h => ?_) (isClosed_eq (by fun_prop) (by fun_prop)))
      (closure_minimal (t := {x | (psi (t ⬝ᵥ x) : ℂ) = 1}) (fun x h => ?_) (isClosed_eq (by fun_prop) (by fun_prop)))
      (Set.disjoint_right.2 fun x (e : _ = _) => by simp [e]; omega)
    · rw [mem_support, map_sub, check_translate, Test.sub_apply, modulate_apply, smul_eq_mul, ← one_sub_mul, mul_ne_zero_iff] at h
      exact (mul_eq_zero.1 (geom l h.2)).resolve_right h.1
    · simp only [mem_support, ω, map_sum, check_translate, Test.sum_apply, modulate_apply, smul_dotProduct, AddChar.map_nsmul_eq_pow, Circle.coe_pow, smul_eq_mul,
        ← Finset.sum_mul, mul_ne_zero_iff] at h
      exact (sub_eq_zero.1 ((mul_eq_zero.1 (geom lχ h.2)).resolve_left h.1)).symm
  · have : transform (check ω) ξ = 0 := by simp [sum (x := ξ) (zero_lt_one.trans two) (by simpa using (k ξ m).2), k ξ m]
    exact ⟨by rw [← key, this, map_zero, mul_zero], this⟩
  · rwa [sub_eq_zero.2, norm_zero]
    ext x
    · simp only [translateCorrelation_fst, embed_fst, key, ← inversion (check _) x, smul_eq_mul]
    · rw [translateCorrelation_snd, key, embed_snd]

theorem exists_splits [NeZero n] (c : HasCompactSupport σ) (mass : ∫ x, σ x = 0) (k : IsCompact K) (d : Disjoint K (tsupport σ)) :
    ∃ t, Splits K (check (σ - Test.translate t σ)) ∧ Splits K (check (Test.translate t σ)) := by
  obtain ⟨χ, one, -, -, off⟩ := exists_plateau c k.isClosed.isOpen_compl d.symm.subset_compl_right
  obtain ⟨N, z, l, lχ, m⟩ := (divisible_ne_zero.and <| (divisible_dvd σ.level_ne_zero).and <| (divisible_dvd χ.level_ne_zero).and <|
    eventually_subset_lattice (k.image (f := finite) (by fun_prop))).exists
  let t : Fin n → 𝔸 := vec 0 (ratToFinite fun _ => N / (N ^ 2 + 1))
  have far (j : ℤ) (h : j • finite t ∈ lattice (Fin n) (N : ℚ)⁻¹) : ((N ^ 2 + 1 : ℕ) : ℤ) ∣ j := by
    rw [finite_vec, ← map_zsmul, ratToFinite_mem_lattice] at h
    obtain ⟨i, e⟩ := h 0
    simp only [Pi.smul_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply] at e
    field_simp at e
    exact ⟨j - i, Int.cast_injective (α := ℚ) (by push_cast; linarith)⟩
  refine ⟨t, splits_sub l lχ z (fun x h => one x (subset_tsupport _ h)) (by simp; positivity)
    (fun ξ i => ⟨image_eq_zero_of_notMem_tsupport (off · i), m _ ⟨ξ, i, rfl⟩⟩) rfl ?_ far, splits_translate l z mass rfl fun ξ i h => ?_⟩
  · rw [finite_vec, ← map_nsmul, ratToFinite_mem_lattice]; exact fun _ => ⟨1, by simp; field⟩
  · have := Int.eq_one_of_dvd_one (by positivity) (far 1 (by simpa using sub_mem (m _ ⟨ξ, i, rfl⟩) h))
    simp [z] at this

end Grand.Theta
