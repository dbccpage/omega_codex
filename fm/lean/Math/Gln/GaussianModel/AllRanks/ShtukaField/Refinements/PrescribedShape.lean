import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.HeckePrimes

set_option backward.isDefEq.respectTransparency false

namespace Grand.Refine
open Filter Topology Matrix NumberField GaussianFoundations.Ideles
open RamanujanBound.Cusp (GA AdelicSpecialLinear global dilate torus coe_torus det_torus dilate_sum)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {k m : ℕ} {R : Type} [CommRing R]

def bidiagonal (d b : Fin k → R) : Matrix (Fin k) (Fin k) R := of fun i j => if i = j then d i else if i.1 + 1 = j then b i else 0

theorem det_bidiagonal (d b : Fin k → R) : (bidiagonal d b).det = ∏ i, d i := by
  rw [det_of_isUpperTriangular fun a b (l : b < a) => by simp only [bidiagonal, of_apply]; grind]; simp [bidiagonal]

theorem adjugate_bidiagonal (d b : Fin (m + 1) → R) : (bidiagonal d b).adjugate 0 (.last m) = (-1) ^ m * ∏ i : Fin m, b i.castSucc := by
  rw [adjugate_fin_succ_eq_det_submatrix, det_of_isLowerTriangular _ fun a b (l : a < b) => by simp [bidiagonal, Fin.ext_iff]; grind]
  simp [bidiagonal, Fin.ext_iff]

theorem norm_inv_apply (𝔭 : FPrime F) (M : GL (Fin k) F) (a b) : ‖𝔭.hom (M⁻¹.1 a b)‖ = ‖𝔭.hom M.1.det‖⁻¹ * ‖𝔭.hom (M.1.adjugate a b)‖ := by simp [inv_def]

theorem torus_mul_apply (t : Fin k → ℝ) (M : GL (Fin k) F) (a b) : (torus F t * global M).1 a b = (dilate F (t a)).1 * algebraMap F _ (M.1 a b) := by
  rw [Units.val_mul, coe_torus, diagonal_mul]; rfl

theorem approaches_bidiagonal [NeZero k] {u : GA k F} (x : Fin k → Adele F) (σ : Equiv.Perm (Fin k)) (e : u.1 = (bidiagonal 1 x).submatrix σ σ) :
    Approaches atBot (fun t => torus F fun _ => t) u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne k)
  obtain ⟨𝔭, ϖ, large, one, det⟩ := exists_primes (F := F) 1
  simp only [one_mul] at one det
  choose b near unit using fun i => exists_units large (x i)
  refine ⟨⟨_, ((continuous_pi fun _ => continuous_id).matrix_diagonal.tendsto _).comp tendsto_dilate⟩,
    fun t => .mkOfDetNeZero ((bidiagonal (fun _ => (ϖ t).1) (b · t)).submatrix σ σ) (by simp [det_bidiagonal]),
    𝔭, fun t => ‖(𝔭 t).hom (ϖ t)‖⁻¹ ^ (m + 1), large, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_, ?_,
    (eventually_all.2 unit).mono fun t h => ⟨σ.symm 0, σ.symm (.last m), ?_⟩⟩
  · simp only [torus_mul_apply, e, GeneralLinearGroup.val_mkOfDetNeZero, submatrix_apply, bidiagonal, of_apply]
    split_ifs
    exacts [one, near _, by simp]
  · have : u.det = 1 := Units.ext (by simp [e, det_bidiagonal])
    simpa only [det_torus, dilate_sum, Finset.prod_const, Finset.card_fin, map_pow, mul_pow, one_pow, this, map_one] using det.pow (m + 1)
  · rw [norm_inv_apply]
    refine le_of_eq_of_le (by simp [det_bidiagonal]) (le_mul_of_one_le_right (by positivity) ?_)
    simpa [adjugate_bidiagonal] using Finset.one_le_prod₀ (s := .univ) fun (i : Fin m) _ => h i.castSucc

theorem approaches_one [NeZero k] : Approaches atBot (fun t => torus F fun _ : Fin k => t) 1 :=
  approaches_bidiagonal 0 1 (Matrix.ext (by simp [bidiagonal, one_apply]))

theorem approaches_transvection {a b : Fin k} (h : a ≠ b) (c : Adele F) : Approaches atBot (fun t => torus F fun _ => t) (SpecialLinearGroup.transvection h c).toGL := by
  obtain ⟨n, rfl⟩ : ∃ m, m + 1 + 1 = k := ⟨k - 2, by have := Fin.val_ne_of_ne h; omega⟩
  obtain ⟨σ, x, y⟩ : ∃ σ : Equiv.Perm (Fin (n + 1 + 1)), σ a = 0 ∧ σ b = 1 :=
    ⟨.swap (Equiv.swap a 0 b) 1 * .swap a 0, by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ((Equiv.injective _).ne h)] <;> simp, by simp⟩
  refine approaches_bidiagonal (Pi.single 0 c) σ (Matrix.ext fun i j => show transvection a b c i j = _ from ?_)
  simp only [transvection, bidiagonal, submatrix_apply, of_apply, Matrix.add_apply, one_apply, single_apply, Pi.single_apply, Pi.one_apply,
    ← σ.injective.eq_iff (a := a), ← σ.injective.eq_iff (a := b), ← σ.injective.eq_iff (a := i), x, y]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; split_ifs <;> first | omega | simp

variable (F) in
theorem exists_round : ∃ r ≥ (2 : ℝ), ∀ w : F, ∃ q : F, algebraMap F _ q ∈ integral F ∧ ‖mixedEmbedding F (w + q)‖ ≤ r := by
  obtain ⟨r, -, dom⟩ := exists_domain_subset F
  refine ⟨max r 2, le_sup_right, fun w => (existsUnique_add_mem_domain (withArch (mixedEmbedding F w) 0)).exists.imp fun q m => ⟨fun v => ?_, le_max_of_le_left ?_⟩⟩
  · simpa only [map_add, ev_withArch, map_zero, zero_add] using (dom m).2 v
  · simpa only [map_add, arch_withArch, arch_algebraMap] using (dom m).1

variable (F k) in
theorem exists_digits [NeZero k] : ∃ r ≥ (0 : ℝ), ∀ (d : Fin k → ℕ) (ϖ : F), (∀ i, 0 < d i) → algebraMap F _ ϖ ∈ cube F (2 * (∏ i, d i : ℕ)) →
    ∃ M : Matrix (Fin k) (Fin k) F, M.det = ϖ ∧ (∃ a b, M.adjugate a b = 1) ∧ ∀ a b, algebraMap F _ (M a b) ∈ cube F (d a * r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne k)
  obtain ⟨r, two, round⟩ := exists_round F
  refine ⟨(m + 1) * r, by positivity, fun d ϖ pos size => ?_⟩
  obtain ⟨L, det, adj, mem⟩ : ∃ L : Matrix _ _ F, L.det = (∏ i, d i : ℕ) ∧ L.adjugate 0 (Fin.last m) = 1 ∧ ∀ a b, algebraMap F _ (L a b) ∈ cube F (d a) := by
    refine ⟨bidiagonal (d ·) (-1), by simp [det_bidiagonal], by simp [adjugate_bidiagonal, ← mul_pow], fun a b => ?_⟩
    simp only [bidiagonal, of_apply]; split_ifs
    · rw [map_natCast]; exact ⟨by simpa using Nat.norm_cast_le (α := mixedEmbedding.mixedSpace F) (d a), natCast_mem ..⟩
    · exact ⟨by simpa using! pos a, by simp⟩
    · exact ⟨by simp, by simp⟩
  have z : (∏ i, d i) ≠ 0 := (Finset.prod_pos fun i _ => pos i).ne'
  have z' : L.det ≠ 0 := det ▸ Nat.cast_ne_zero.2 z
  have (j : Fin (m + 1)) : ∃ q : F, algebraMap F _ q ∈ integral F ∧ ‖mixedEmbedding F (ϖ / L.det * L.adjugate j (.last m) + q)‖ ≤ r ∧ (j = 0 → q = 0) := by
    obtain rfl | ne := eq_or_ne j 0
    swap; · simpa only [ne, false_imp_iff, and_true] using round _
    refine ⟨0, by simp, le_trans ?_ two, fun _ => rfl⟩
    rw [adj, mul_one, add_zero, det, div_eq_inv_mul, ← smul_eq_mul, map_inv_natCast_smul _ F ℝ, norm_smul, norm_inv, Real.norm_natCast,
      inv_mul_le_iff₀' (by positivity), ← arch_algebraMap]
    exact size.1
  choose q int short first using this
  obtain ⟨y, e⟩ : ∃ y, y = (ϖ / L.det) • L.adjugate *ᵥ Pi.single (.last m) 1 + q := ⟨_, rfl⟩
  refine ⟨L.updateCol 0 (L *ᵥ y), ?_, ⟨0, .last m, ?_⟩, fun a b => ?_⟩
  · rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; simp [e, adj, first, mul_div_cancel₀ _ z']
  · rw [adjugate_fin_succ_eq_det_submatrix] at adj ⊢; rwa [submatrix_updateCol_succAbove]
  rw [updateCol_apply]; split_ifs
  swap; · exact cube_mono (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (by simp) (by linarith))) (mem a b)
  constructor
  · rw [arch_algebraMap, mulVec, dotProduct, map_sum]
    refine (norm_sum_le_of_le _ (n := fun _ => d a * r) fun j _ => ?_).trans_eq (by simp; ring)
    rw [map_mul]; exact norm_mul_le_of_le (arch_algebraMap (L a j) ▸ (mem a j).1) (le_of_eq_of_le (by congr 2; simp [e]) (short j))
  · rw [e, mulVec_add, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, div_mul_cancel₀ _ z']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, map_add, map_mul, map_sum]
    refine add_mem (mul_mem size.2 ?_) (sum_mem fun j _ => mul_mem (mem a j).2 (int j))
    rw [Pi.single_apply]; split_ifs <;> simp

variable (F k) in
theorem exists_bounded [NeZero k] : ∃ r, ∀ (t : Fin k → ℝ) (ϖ : Fˣ), (∀ i, t i ≤ 0) → (dilate F (∑ i, t i)).1 * algebraMap F _ ϖ.1 ∈ cube F 2 →
    ∃ M : GL (Fin k) F, M.1.det = ϖ ∧ (∃ a b, M.1.adjugate a b = 1) ∧ ∀ a b, (torus F t * global M).1 a b ∈ cube F r := by
  obtain ⟨r, pos, h⟩ := exists_digits F k
  refine ⟨2 * r, fun t ϖ neg size => ?_⟩
  have := mul_mem_small (N := 1) (by simpa only [small_one] using dilate_mem (F := F) (-∑ i, t i)) size
  rw [small_one, RamanujanBound.Cusp.dilate_neg, Units.inv_mul_cancel_left, mul_comm, ← Finset.sum_neg_distrib, Real.exp_sum] at this
  obtain ⟨M, det, adj, mem⟩ := h (fun i => ⌈(-t i).exp⌉₊) ϖ (fun _ => by positivity) (cube_mono (by push_cast; gcongr; exact Nat.le_ceil _) this)
  refine ⟨.mkOfDetNeZero M (det ▸ ϖ.ne_zero), det, adj, fun a b => ?_⟩
  rw [torus_mul_apply]
  refine cube_mono ?_ (small_subset_cube (mul_mem_small (N := 1) (by simpa only [small_one] using dilate_mem (F := F) (t a)) (mem a b)))
  rw [← mul_assoc]; gcongr
  grw [(Nat.ceil_lt_add_one (Real.exp_nonneg _)).le, mul_add_one, ← Real.exp_add, add_neg_cancel, neg a]; norm_num

variable (F k) in
theorem exists_approaches [NeZero k] : ∃ C : Set (GA k F), IsCompact C ∧ ∀ {I : Type} (𝒰 : Ultrafilter I) (t : I → Fin k → ℝ),
    (∀ j, Tendsto (t · j) 𝒰 atBot) → ∃ A ∈ C, Approaches 𝒰 (fun i => torus F (t i)) A := by
  obtain ⟨r, h⟩ := exists_bounded F k
  choose! M det adj mem using h
  obtain ⟨𝔭, ϖ, large, one, index⟩ := exists_primes (F := F) 1
  simp only [one_mul] at one index
  have K : IsCompact ((cube F r).matrix : Set (Matrix (Fin k) (Fin k) _)) := isCompact_cube.matrix
  refine ⟨_, (SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage K).image SpecialLinearGroup.continuous_toGL, fun 𝒰 t low => ?_⟩
  have neg := eventually_all.2 fun j => (low j).eventually_le_atBot 0
  have sum : Tendsto (fun i => ∑ j, t i j) 𝒰 atBot := tendsto_atBot_mono' _
    (neg.mono fun i h => Finset.single_le_sum (N := ℝᵒᵈ) (f := t i) (fun j _ => h j) (Finset.mem_univ 0)) (low 0)
  have size := (tendsto_sub_nhds_zero_iff.2 (one.comp sum)).eventually_mem (cube_mem_nhds one_pos)
  replace size : ∀ᶠ i in 𝒰, (dilate F (∑ j, t i j)).1 * algebraMap F _ (ϖ (∑ j, t i j)).1 ∈ cube F 2 := size.mono fun i m => by
    simpa [one_add_one_eq_two] using sub_mem_cube m (z' := -1) (s := 1) ⟨by simp, by simp⟩
  obtain ⟨X, x, lim⟩ := K.ultrafilter_le_nhds' (𝒰.map fun i => (torus F (t i) * global (M (t i) (ϖ (∑ j, t i j)))).1) ((neg.and size).mono fun i h => mem _ _ h.1 h.2)
  have unit : X.det = 1 := tendsto_nhds_unique_of_eventuallyEq ((continuous_id.matrix_det.tendsto X).comp lim) (one.comp sum) <| (neg.and size).mono fun i h =>
    (det_mul ..).trans (congrArg₂ _ (congrArg Units.val (det_torus (t i))) (((algebraMap F (Adele F)).map_det _).symm.trans (congrArg _ (det _ _ h.1 h.2))))
  refine ⟨_, ⟨⟨X, unit⟩, x, rfl⟩, ⟨_, (continuous_id.matrix_diagonal.tendsto _).comp (tendsto_pi_nhds.2 fun j => tendsto_dilate.comp (low j))⟩,
    _, _, fun i => ‖(𝔭 (∑ j, t i j)).hom (ϖ (∑ j, t i j))‖⁻¹, large.comp sum, lim, ?_, (neg.and size).mono fun i h => ?_⟩
  · simpa only [det_torus, SpecialLinearGroup.coeToGL_det, map_one, Function.comp_def] using index.comp sum
  · obtain ⟨a, b, e⟩ := adj _ _ h.1 h.2
    exact ⟨a, b, by rw [norm_inv_apply, e, det _ _ h.1 h.2, map_one, norm_one, mul_one]; rfl⟩

end Grand.Refine
