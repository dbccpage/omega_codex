import Gln.GaussianModel.AllRanks.Limit.TameClasses
import Gln.GaussianModel.AllRanks.TestFunctions.MultilinearExtension

noncomputable section

namespace Grand.Limit

open Filter Topology
open Test (WaveIndex modulatedWindow coeff columns Sums toComplex)

variable {n N k l : ℕ} {P ι κ 𝕜 I A : Type} [Classes n P] [Fintype ι] [Fintype κ] [RCLike 𝕜] [Module 𝕜 (Class P)] {M M' : ℝ} {R : I → ℝ}

structure LinearAt (T : Test ι 𝕜 → Class P) (N k : ℕ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  map_add {φ ψ : Test ι 𝕜} : φ.level ∣ N → ψ.level ∣ N → T (φ + ψ) = T φ + T ψ
  map_smul (c : 𝕜) {φ : Test ι 𝕜} : φ.level ∣ N → T (c • φ) = c • T φ
  norm_le {φ : Test ι 𝕜} : φ.level ∣ N → ‖T φ‖ ≤ M * φ.seminorm k ^ (root P : ℝ)⁻¹

variable (ι 𝕜) in
def levelSpace (N : ℕ) : Submodule 𝕜 (Test ι 𝕜) where
  carrier := {φ | φ.level ∣ N}
  add_mem' := Test.level_add_dvd
  zero_mem' := ((Test.hasLevel_iff (φ := (0 : Test ι 𝕜))).1 ⟨one_ne_zero, fun h => (h rfl).elim, fun _ _ => rfl⟩).2.trans (one_dvd N)
  smul_mem' c φ := (Test.level_smul_dvd c φ).trans

structure MultiAt (T : (κ → Test ι 𝕜) → Class P) (N k : ℕ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  linear : ∃ F : MultilinearMap 𝕜 (fun _ : κ => levelSpace ι 𝕜 N) (Class P), ∀ φ, F φ = T fun c => φ c
  norm_le {φ : κ → Test ι 𝕜} : (∀ c, (φ c).level ∣ N) → ‖T φ‖ ≤ M * ∏ c, (φ c).seminorm k ^ (root P : ℝ)⁻¹

def Grows (v : WaveIndex ι → Class P) (N k : ℕ) (M : ℝ) : Prop := N ≠ 0 ∧ 0 ≤ M ∧ ∀ j : WaveIndex ι, j.Fits N → ‖v j‖ ≤ M * j.weight ^ k

def waveSum (v : WaveIndex ι → Class P) (φ : Test ι 𝕜) : Class P := ∑' j, coeff j φ • v j

def onWaves (T : (κ → Test ι ℝ) → Class P) (j : WaveIndex (ι × κ)) : Class P := T fun c => modulatedWindow (j.part (·, c))

abbrev extension (T : (κ → Test ι ℝ) → Class P) (Ψ : Test (ι × κ) 𝕜) : Class P := waveSum (onWaves T) Ψ

private theorem root_nonneg (φ : Test ι 𝕜) (k) (s : ℝ) : 0 ≤ φ.seminorm k ^ s := Real.rpow_nonneg (φ.seminorm_nonneg k) s

private theorem tendsto_root {l : Filter A} {f : A → ℝ} (t : Tendsto f l (𝓝 0)) : Tendsto (fun a => f a ^ (root P : ℝ)⁻¹) l (𝓝 0) :=
  Real.zero_rpow (inv_root_pos P).ne' ▸ t.rpow_const (.inr (inv_root_pos P).le)

theorem fits_of_coeff {φ : Test ι 𝕜} {j : WaveIndex ι} (h : coeff j φ ≠ 0) (d : φ.level ∣ N) (hN : N ≠ 0) : j.Fits N :=
  (Test.fits_of_coeff h).imp (fun a i m => 𝔸.multiples_inv_le d hN (a i m)) fun a i m => 𝔸.multiples_inv_le d hN (a i m)

variable (P) in
theorem linearAt_cls : ∃ r, ∃ C > 0, ∀ {ι : Type} [Fintype ι] {u : Test ι ℝ → P → ℝ} {N k M}, 0 ≤ M →
    (∀ φ ψ, φ.level ∣ N → ψ.level ∣ N → ∀ p, u (φ + ψ) p = u φ p + u ψ p) → (∀ (c : ℝ) φ, φ.level ∣ N → ∀ p, u (c • φ) p = c * u φ p) →
    (∀ φ, φ.level ∣ N → Tame (u φ) ∧ TameLE r (u φ) (M * φ.seminorm k)) → LinearAt (fun φ => cls (u φ)) N k (C * M ^ (root P : ℝ)⁻¹) :=
  let ⟨r, C, pos, h⟩ := exists_norm_cls_le P
  ⟨r, C, pos, fun hM a s t => ⟨by positivity, fun d e => (cls_congr (a _ _ d e)).trans (cls_add (t _ d).1 (t _ e).1),
    fun c _ d => (cls_congr (s c _ d)).trans (cls_real_mul ..), fun d => (h _ _ (t _ d).2).trans_eq (by rw [Real.mul_rpow hM (Test.seminorm_nonneg ..), mul_assoc])⟩⟩

namespace LinearAt
variable {T S : Test ι 𝕜 → Class P} {φ : Test ι 𝕜}

theorem mono (h : LinearAt T N k M) (hk : k ≤ l) (hM : M ≤ M') : LinearAt T N l M' :=
  ⟨h.1.trans hM, h.2, h.3, fun d => (h.4 d).trans <| mul_le_mul hM
    (Real.rpow_le_rpow (Test.seminorm_nonneg ..) (Test.seminorm_mono _ hk) (inv_root_pos P).le) (root_nonneg ..) (h.1.trans hM)⟩

theorem of_dvd {D : ℕ} (h : LinearAt T N k M) (d : D ∣ N) : LinearAt T D k M :=
  ⟨h.1, fun a b => h.2 (a.trans d) (b.trans d), fun c _ a => h.3 c (a.trans d), fun a => h.4 (a.trans d)⟩

def linear (h : LinearAt T N k M) : levelSpace ι 𝕜 N →ₗ[𝕜] Class P := ⟨⟨fun φ => T φ, fun φ ψ => h.2 φ.2 ψ.2⟩, fun c φ => h.3 c φ.2⟩

protected theorem map_sub (h : LinearAt T N k M) {ψ} (a : φ.level ∣ N) (b : ψ.level ∣ N) : T (φ - ψ) = T φ - T ψ := h.linear.map_sub ⟨φ, a⟩ ⟨ψ, b⟩

protected theorem map_sum (h : LinearAt T N k M) {φ : A → Test ι 𝕜} (d : ∀ a, (φ a).level ∣ N) (s : Finset A) : T (∑ a ∈ s, φ a) = ∑ a ∈ s, T (φ a) :=
  (congrArg T (Submodule.coe_sum (levelSpace ι 𝕜 N) (fun a => ⟨φ a, d a⟩) s)).symm.trans (map_sum h.linear ..)

theorem tendsto (h : LinearAt T N k M) {F : Filter A} {ψ : A → Test ι 𝕜} (d : φ.level ∣ N) (e : ∀ a, (ψ a).level ∣ N)
    (t : Tendsto (fun a => (φ - ψ a).seminorm k) F (𝓝 0)) : Tendsto (fun a => T (ψ a)) F (𝓝 (T φ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) (mul_zero M ▸ (tendsto_root (P := P) t).const_mul M))
  rw [norm_sub_rev, ← h.map_sub d (e a)]; exact h.norm_le ((levelSpace ι 𝕜 N).sub_mem d (e a))

theorem hasSum (h : LinearAt T N k M) {ψ : A → Test ι 𝕜} (s : Sums ψ N φ) : HasSum (fun a => T (ψ a)) (T φ) :=
  (h.tendsto s.level_dvd (fun _ => (levelSpace ι 𝕜 N).sum_mem fun a _ => s.level a) (s.tendsto k)).congr (h.map_sum s.level)

theorem hasSum_fourier_expansion (h : LinearAt T N k M) (hN : N ≠ 0) (d : φ.level ∣ N) : HasSum (fun j => coeff j φ • T (Test.ofReal 𝕜 (modulatedWindow j))) (T φ) :=
  ((h.of_dvd d).hasSum (Test.sums_scalar φ)).congr_fun fun j => by
    obtain e | ne := eq_or_ne (coeff j φ) 0
    · rw [e, zero_smul, zero_smul]; exact h.linear.map_zero.symm
    · exact (h.map_smul _ ((Test.level_map_dvd ..).trans (fits_of_coeff ne d hN).level_dvd)).symm

theorem eq_of_waves (h : LinearAt T N k M) (h' : LinearAt S N l M') (hN : N ≠ 0)
    (e : ∀ j : WaveIndex ι, j.Fits N → T (Test.ofReal 𝕜 (modulatedWindow j)) = S (Test.ofReal 𝕜 (modulatedWindow j))) (d : φ.level ∣ N) : T φ = S φ :=
  (h.hasSum_fourier_expansion hN d).unique <| (h'.hasSum_fourier_expansion hN d).congr_fun fun j =>
    (eq_or_ne (coeff j φ) 0).elim (fun z => by simp [z]) fun ne => by rw [e j (fits_of_coeff ne d hN)]

end LinearAt

section Waves
variable {v w : WaveIndex ι → Class P} {φ : Test ι 𝕜}

theorem waveSum_congr (hN : N ≠ 0) (d : φ.level ∣ N) (e : ∀ j : WaveIndex ι, j.Fits N → coeff j φ ≠ 0 → v j = w j) : waveSum v φ = waveSum w φ :=
  tsum_congr fun j => (eq_or_ne (coeff j φ) 0).elim (fun z => by simp [z]) fun ne => by rw [e j (fits_of_coeff ne d hN) ne]

theorem extension_congr {T S : (κ → Test ι ℝ) → Class P} {Ψ : Test (ι × κ) 𝕜} (hN : N ≠ 0) (d : Ψ.level ∣ N)
    (e : ∀ φ : κ → Test ι ℝ, (∀ c, (φ c).level ∣ N) → T φ = S φ) : extension T Ψ = extension S Ψ :=
  waveSum_congr hN d fun _ f _ => e _ fun _ => (f.part _).level_dvd

@[simp] theorem waveSum_toComplex (φ : Test ι ℝ) : waveSum v (toComplex φ) = waveSum v φ :=
  tsum_congr fun j => congrArg (· • v j) (Test.coeff_map j Complex.ofRealCLM φ)

theorem waveSum_neg : waveSum (fun j => -v j) φ = -waveSum v φ := by simp [waveSum, tsum_neg]

variable [NormedAlgebra 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (Class P)]

theorem norm_scalar_smul (c : 𝕜) (x : Class P) : ‖c • x‖ = ‖c‖ ^ (root P : ℝ)⁻¹ * ‖x‖ := by
  rw [← algebraMap_smul ℂ c x, norm_smul_class, norm_algebraMap']

variable (P ι 𝕜) in
theorem waveSum_bound (k : ℕ) : ∃ l, ∃ C > 0, ∀ {v : WaveIndex ι → Class P} {N M}, Grows v N k M → ∀ φ : Test ι 𝕜, φ.level ∣ N →
    (Summable fun j => ‖coeff j φ • v j‖) ∧ ∑' j, ‖coeff j φ • v j‖ ≤ C * M * φ.gauge l ^ (root P : ℝ)⁻¹ := by
  obtain ⟨l, C, pos, h⟩ := Test.coeff_le ι 𝕜 ((k + 1) * root P)
  have w (j : WaveIndex ι) := one_pos.trans_le j.one_le_weight
  refine ⟨l, C ^ (root P : ℝ)⁻¹ * ∑' j : WaveIndex ι, j.weight⁻¹, mul_pos (by positivity)
    ((Test.WaveIndex.summable_weight ι).tsum_pos (fun j => (inv_pos.2 (w j)).le) 0 (inv_pos.2 (w 0))), fun {v N M} ⟨hN, hM, g⟩ φ d => ?_⟩
  have g0 := φ.gauge_nonneg l
  have b (j : WaveIndex ι) : ‖coeff j φ • v j‖ ≤ (C * φ.gauge l) ^ (root P : ℝ)⁻¹ * M * j.weight⁻¹ := by
    have := w j
    obtain e | ne := eq_or_ne (coeff j φ) 0
    · rw [e, zero_smul, norm_zero]; positivity
    have x := Real.rpow_le_rpow (by positivity) (h φ j) (inv_root_pos P).le
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), pow_mul, Real.pow_rpow_inv_natCast (by positivity) (root_pos P).ne'] at x
    calc _ ≤ ‖coeff j φ‖ ^ (root P : ℝ)⁻¹ * (M * j.weight ^ k) := by rw [norm_scalar_smul]; gcongr; exact g j (fits_of_coeff ne d hN)
      _ = j.weight ^ (k + 1) * ‖coeff j φ‖ ^ (root P : ℝ)⁻¹ * M * j.weight⁻¹ := by rw [pow_succ]; field_simp
      _ ≤ _ := by gcongr
  have s := (Test.WaveIndex.summable_weight ι).mul_left ((C * φ.gauge l) ^ (root P : ℝ)⁻¹ * M)
  have t := s.of_nonneg_of_le (fun _ => norm_nonneg _) b
  exact ⟨t, (t.tsum_le_tsum b s).trans_eq (by rw [tsum_mul_left, Real.mul_rpow pos.le g0]; ring)⟩

namespace Grows

theorem hasSum (g : Grows v N k M) (d : φ.level ∣ N) : HasSum (fun j => coeff j φ • v j) (waveSum v φ) :=
  let ⟨_, _, _, h⟩ := waveSum_bound P ι 𝕜 k; (h g φ d).1.of_norm.hasSum

theorem waveSum_add (g : Grows v N k M) (g' : Grows w N l M') (d : φ.level ∣ N) : waveSum (fun j => v j + w j) φ = waveSum v φ + waveSum w φ :=
  (((g.hasSum d).add (g'.hasSum d)).congr_fun fun _ => smul_add ..).tsum_eq

theorem waveSum_sub (g : Grows v N k M) (g' : Grows w N l M') (d : φ.level ∣ N) : waveSum (fun j => v j - w j) φ = waveSum v φ - waveSum w φ :=
  (((g.hasSum d).sub (g'.hasSum d)).congr_fun fun _ => smul_sub ..).tsum_eq

theorem waveSum_sum {v : A → WaveIndex ι → Class P} {s : Finset A} (g : ∀ a ∈ s, ∃ k M, Grows (v a) N k M) (d : φ.level ∣ N) :
    waveSum (fun j => ∑ a ∈ s, v a j) φ = ∑ a ∈ s, waveSum (v a) φ :=
  ((hasSum_sum fun a m => let ⟨_, _, g⟩ := g a m; g.hasSum d).congr_fun fun _ => Finset.smul_sum).tsum_eq

theorem waveSum_mul (g : Grows v N k M) (d : φ.level ∣ N) (x : Class P) : waveSum (fun j => x * v j) φ = x * waveSum v φ :=
  (((g.hasSum d).mul_left x).congr_fun fun j => by simp only [← algebraMap_smul ℂ (coeff j φ), mul_smul_comm]).tsum_eq

end Grows

variable (P ι 𝕜) in
theorem linearAt_waveSum (k : ℕ) : ∃ l, ∃ C > 0, ∀ {v : WaveIndex ι → Class P} {N M}, Grows v N k M → LinearAt (waveSum (𝕜 := 𝕜) v) N l (C * M * N ^ l) := by
  obtain ⟨l, C, pos, h⟩ := waveSum_bound P ι 𝕜 k
  refine ⟨l, C, pos, fun {v N M} g => ?_⟩
  have hM := g.2.1
  refine ⟨by positivity, fun a b => (((g.hasSum a).add (g.hasSum b)).congr_fun fun _ => by rw [map_add, add_smul]).tsum_eq, fun c φ d => ?_, fun {φ} d => ?_⟩
  · rw [← algebraMap_smul ℂ c (waveSum v φ)]
    exact (((g.hasSum d).const_smul _).congr_fun fun _ => by rw [Test.coeff_smul, algebraMap_smul, smul_assoc]).tsum_eq
  refine (norm_tsum_le_tsum_norm (h g φ d).1).trans ((h g φ d).2.trans ?_)
  rw [mul_assoc (C * M)]; gcongr
  refine (Real.rpow_le_rpow (φ.gauge_nonneg l) (Test.gauge_le d g.1 le_rfl) (inv_root_pos P).le).trans ?_
  rw [Real.mul_rpow (by positivity) (φ.seminorm_nonneg l)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (one_le_pow₀ (Nat.one_le_cast.2 g.1.bot_lt)) (Nat.cast_inv_le_one _)) (root_nonneg ..)

section Families
variable {v : I → WaveIndex ι → Class P} {φ : I → Test ι 𝕜} {N : I → ℕ} {M : I → ℝ} (g : ∀ i, Grows (v i) (N i) k (M i)) (d : ∀ i, (φ i).level ∣ N i)
  (hN : Bounded R fun i => (N i : ℝ))
include g d hN

theorem bounded_waveSum (hM : Bounded R M) (hφ : ∀ l, Bounded R fun i => (φ i).seminorm l) : Bounded R fun i => waveSum (v i) (φ i) :=
  let ⟨l, C, _, h⟩ := linearAt_waveSum P ι 𝕜 k
  ((((Bounded.const C).mul hM).mul (hN.pow l)).mul ((hφ l).rpow (inv_root_pos P).le)).of_le fun i => (h (g i)).norm_le (d i)

theorem negligible_waveSum (hM : Negligible R M) (hφ : ∀ l, Bounded R fun i => (φ i).seminorm l) : Negligible R fun i => waveSum (v i) (φ i) :=
  let ⟨l, C, _, h⟩ := linearAt_waveSum P ι 𝕜 k
  ((((Bounded.const C).mul_negligible hM).mul_bounded (hN.pow l)).mul_bounded ((hφ l).rpow (inv_root_pos P).le)).of_le fun i => (h (g i)).norm_le (d i)

theorem negligible_waveSum_right (hM : Bounded R M) (hφ : ∀ l, Negligible R fun i => (φ i).seminorm l) : Negligible R fun i => waveSum (v i) (φ i) :=
  let ⟨l, C, _, h⟩ := linearAt_waveSum P ι 𝕜 k
  ((((Bounded.const C).mul hM).mul (hN.pow l)).mul_negligible ((hφ l).rpow (inv_root_pos P))).of_le fun i => (h (g i)).norm_le (d i)

end Families

end Waves

theorem LinearAt.prod [Nonempty κ] {L : κ → Test ι ℝ → Class P} {M : κ → ℝ} (h : ∀ c, LinearAt (L c) N k (M c)) :
    MultiAt (fun φ => ∏ c, L c (φ c)) N k (∏ c, M c) :=
  ⟨Finset.prod_nonneg fun c _ => (h c).1, ⟨(MultilinearMap.mkPiAlgebra ℝ κ (Class P)).compLinearMap fun c => (h c).linear, fun _ => rfl⟩, fun d =>
    (Finset.norm_prod_le' _ Finset.univ_nonempty _).trans <| by rw [← Finset.prod_mul_distrib]; gcongr with c; exact (h c).norm_le (d c)⟩

namespace MultiAt
variable {T S : (κ → Test ι 𝕜) → Class P}

private theorem prod_nonneg (φ : κ → Test ι 𝕜) (k) (s : ℝ) : 0 ≤ ∏ c, (φ c).seminorm k ^ s := Finset.prod_nonneg fun _ _ => root_nonneg ..

theorem mono (h : MultiAt T N k M) (hk : k ≤ l) (hM : M ≤ M') : MultiAt T N l M' :=
  ⟨h.1.trans hM, h.2, fun d => (h.3 d).trans <| mul_le_mul hM (by
    gcongr; exacts [fun _ _ => root_nonneg .., Test.seminorm_nonneg .., Test.seminorm_mono _ hk]) (prod_nonneg ..) (h.1.trans hM)⟩

theorem zero : MultiAt (fun _ : κ → Test ι 𝕜 => (0 : Class P)) N k 0 := ⟨le_rfl, ⟨0, fun _ => rfl⟩, by simp⟩

theorem neg (h : MultiAt T N k M) : MultiAt (fun φ => -T φ) N k M := ⟨h.1, let ⟨F, e⟩ := h.2; ⟨-F, by simp [e]⟩, fun d => (norm_neg _).trans_le (h.3 d)⟩

theorem add (h : MultiAt T N k M) (h' : MultiAt S N k M') : MultiAt (fun φ => T φ + S φ) N k (M + M') :=
  ⟨add_nonneg h.1 h'.1, let ⟨F, e⟩ := h.2; let ⟨F', e'⟩ := h'.2; ⟨F + F', by simp [e, e']⟩, fun d => add_mul M M' _ ▸ norm_add_le_of_le (h.3 d) (h'.3 d)⟩

theorem sub (h : MultiAt T N k M) (h' : MultiAt S N k M') : MultiAt (fun φ => T φ - S φ) N k (M + M') := by simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {T : A → (κ → Test ι 𝕜) → Class P} {M : A → ℝ} {s : Finset A} (h : ∀ a ∈ s, MultiAt (T a) N k (M a)) :
    MultiAt (fun φ => ∑ a ∈ s, T a φ) N k (∑ a ∈ s, M a) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons a s _ ih => simpa only [Finset.sum_cons] using (h a (by simp)).add (ih fun b m => h b (by simp [m]))

theorem mul_left [SMulCommClass 𝕜 (Class P) (Class P)] (h : MultiAt T N k M) (x : Class P) : MultiAt (fun φ => x * T φ) N k (‖x‖ * M) :=
  ⟨mul_nonneg (norm_nonneg _) h.1, let ⟨F, e⟩ := h.2; ⟨(LinearMap.mulLeft 𝕜 x).compMultilinearMap F, by simp [e]⟩,
    fun d => mul_assoc ‖x‖ M _ ▸ norm_mul_le_of_le le_rfl (h.3 d)⟩

variable (P ι κ 𝕜) in
theorem exists_grows (k : ℕ) : ∃ l, ∃ C > 0, ∀ {T : (κ → Test ι 𝕜) → Class P} {N M}, N ≠ 0 → MultiAt T N k M →
    Grows (onWaves fun φ => T fun c => Test.ofReal 𝕜 (φ c)) N l (C * M) := by
  obtain ⟨C, pos, b⟩ := Test.seminorm_wave_le_size_pow ι k
  refine ⟨k * Fintype.card κ, max C 1 ^ Fintype.card κ, by positivity, fun {T N M} hN h => ⟨hN, mul_nonneg (by positivity) h.1, fun j f => ?_⟩⟩
  have hM := h.1
  calc _ ≤ _ := h.3 fun c => (Test.level_map_dvd ..).trans (f.part (·, c)).level_dvd
    _ ≤ M * ∏ _c : κ, max C 1 * j.weight ^ k := by
      gcongr with c
      · exact fun _ _ => root_nonneg ..
      have s : (j.part (·, c)).size ≤ j.weight := let ⟨D, a, _, e⟩ := j.exists_fits
        (j.size_part_le (Prod.mk_left_injective c)).trans ((le_mul_of_one_le_left (zero_le_one.trans j.one_le_size) (Nat.one_le_cast.2 a.bot_lt)).trans e)
      have := zero_le_one.trans (j.part (·, c)).one_le_size
      refine (Real.rpow_le_rpow (Test.seminorm_nonneg ..) ((Test.seminorm_map_le ..).trans ?_) (inv_root_pos P).le).trans
        (Real.rpow_le_self_of_one_le (one_le_mul_of_one_le_of_one_le (le_max_right ..) (one_le_pow₀ j.one_le_weight)) (Nat.cast_inv_le_one _))
      rw [RCLike.ofRealCLM_norm, one_mul]; exact (b _).trans (by gcongr; exact le_max_left ..)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]; ring

theorem grows {T : (κ → Test ι ℝ) → Class P} (h : MultiAt T N k M) (hN : N ≠ 0) : ∃ l M', Grows (onWaves T) N l M' :=
  let ⟨l, _, _, g⟩ := exists_grows P ι κ ℝ k; ⟨l, _, by simpa only [Test.ofReal_real] using g hN h⟩

theorem tendsto (h : MultiAt T N k M) {F : Filter A} {φ : κ → Test ι 𝕜} {ψ : A → κ → Test ι 𝕜} (d : ∀ c, (φ c).level ∣ N) (e : ∀ a c, (ψ a c).level ∣ N)
    (t : ∀ c, Tendsto (fun a => (φ c - ψ a c).seminorm k) F (𝓝 0)) : Tendsto (fun a => T (ψ a)) F (𝓝 (T φ)) := by
  classical
  obtain ⟨L, hL⟩ := h.2
  let x (c) : levelSpace ι 𝕜 N := ⟨φ c, d c⟩
  let y (a c) : levelSpace ι 𝕜 N := ⟨ψ a c, e a c⟩ - x c
  have key (s : Finset κ) : Tendsto (fun a => L (s.piecewise (y a) x)) F (𝓝 (if s = ∅ then T φ else 0)) := by
    obtain rfl | ⟨c, m⟩ := s.eq_empty_or_nonempty
    · simpa [hL, x] using tendsto_const_nhds
    have u (c) : Tendsto (fun a => (s.piecewise (y a) x c).1.seminorm k ^ (root P : ℝ)⁻¹) F (𝓝 (if c ∈ s then 0 else (φ c).seminorm k ^ (root P : ℝ)⁻¹)) := by
      by_cases m : c ∈ s
      · have neg (a) : (ψ a c - φ c).seminorm k = (φ c - ψ a c).seminorm k := by simpa using Test.seminorm_smul (-1 : ℝ) (φ c - ψ a c) k
        simpa [m, y, x, neg] using tendsto_root (P := P) (t c)
      · simpa [m, x] using tendsto_const_nhds
    have z := (tendsto_finsetProd .univ fun c _ => u c).const_mul M
    rw [Finset.prod_eq_zero (Finset.mem_univ c) (by simp [m]), mul_zero] at z
    simpa only [Finset.ne_empty_of_mem m, ite_false, hL] using squeeze_zero_norm (fun a => h.3 fun c => (s.piecewise (y a) x c).2) z
  have := tendsto_finsetSum .univ fun s _ => key s
  simp only [← L.map_add_univ] at this
  simpa [hL, y] using this

theorem extension_columns [NormedAlgebra 𝕜 ℂ] [IsScalarTower 𝕜 ℂ (Class P)] (h : MultiAt T N k M) (hN : N ≠ 0) {φ : κ → Test ι 𝕜}
    (d : ∀ c, (φ c).level ∣ N) : extension (fun ψ => T fun c => Test.ofReal 𝕜 (ψ c)) (columns φ) = T φ := by
  classical
  obtain ⟨L, hL⟩ := h.2
  obtain ⟨_, _, _, g⟩ := exists_grows P ι κ 𝕜 k
  let e : (κ → WaveIndex ι) ≃ WaveIndex (ι × κ) := ⟨fun j => (fun p => (j p.2).1 p.1, fun p => (j p.2).2 p.1), fun j c => j.part (·, c), fun _ => rfl, fun _ => rfl⟩
  have box : Tendsto (fun s : Finset (WaveIndex ι) => Fintype.piFinset fun _ : κ => s) atTop atTop := tendsto_atTop_finset_of_monotone
    (fun _ _ l => Fintype.piFinset_subset _ _ fun _ => l) fun j => ⟨Finset.univ.image j, by simp⟩
  let x (c j) : levelSpace ι 𝕜 N := ⟨_, ((Test.sums_scalar (φ c)).level j).trans (d c)⟩
  refine tendsto_nhds_unique (Tendsto.comp (e.hasSum_iff.2 ((g hN h).hasSum (Test.level_columns_dvd d))) box) <|
    (h.tendsto (ψ := fun s c => (∑ j ∈ s, x c j).1) d (fun s c => (∑ j ∈ s, x c j).2)
      fun c => by simpa only [Submodule.coe_sum] using (Test.sums_scalar (φ c)).tendsto k).congr fun s => ?_
  rw [← hL, L.map_sum_finset]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = coeff (e j) (columns φ) • T fun c => Test.ofReal 𝕜 (modulatedWindow (j c))
  rw [show coeff (e j) (columns φ) = ∏ c, coeff (j c) (φ c) from Test.coeff_columns ..]
  by_cases! z : ∃ c, coeff (j c) (φ c) = 0
  · obtain ⟨c, z⟩ := z
    rw [Finset.prod_eq_zero (Finset.mem_univ c) z, zero_smul]; exact L.map_coord_zero c (by simp [x, z])
  · exact (L.map_smul_univ _ fun c => ⟨_, (Test.level_map_dvd ..).trans (fits_of_coeff (z c) (d c) hN).level_dvd⟩).trans (congrArg _ (hL _))

end MultiAt

end Grand.Limit
