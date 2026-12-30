import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Basic

namespace AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂ Polynomial

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_coeff_le_traceConstant_mul_norm_sum_fin {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ (p ^ m)) (a : Fin (p ^ (m - j)) → ℂ_[p])
    (ha : ∀ i, a i ∈ cyclotomicLayer p (ζ ^ p ^ (m - j))) (i : Fin (p ^ (m - j))) :
    ‖a i‖ ≤ tateSenTraceConstant p j * ‖∑ k : Fin (p ^ (m - j)), ζ ^ (k : ℕ) * a k‖ := by
  have hN : 0 < p ^ (m - j) := pow_pos hp.out.pos _
  obtain ⟨f, hfS, hfa, hfd, hfe⟩ :=
    exists_polynomial_coeff_mem_subfield hN a (cyclotomicLayer p (ζ ^ p ^ (m - j))).toSubfield ha ζ
  generalize hy : (∑ k : Fin (p ^ (m - j)), ζ ^ (k : ℕ) * a k) = y at hfe ⊢
  obtain ⟨hs0, hs1, -⟩ := norm_eq_norm_sub_one_zpow_totient_mul (by omega) hζ
  have hg := taylor_coeff_mem_subfield _ f (one_mem _) hfS
  have hgd : (taylor 1 f).natDegree < p ^ (m - j) := by rw [natDegree_taylor]; exact hfd
  have hev : (taylor 1 f).eval (ζ - 1) = y := by rw [taylor_eval, sub_add_cancel, hfe]
  obtain ⟨h1, -⟩ := exists_norm_eval_eq_norm_coeff_mul_pow ((cyclotomicLayer p (ζ ^ p ^ (m - j))) : Set ℂ_[p]) hs0 hs1 (p ^ (m - j))
    (cyclotomicTower_norm_mem_zpow hj hjm hζ) (ζ - 1) rfl (taylor 1 f) hg hgd
  rw [hev] at h1
  have hB0 : 0 ≤ ‖y‖ / ‖ζ - 1‖ ^ (p ^ (m - j) - 1) :=
    div_nonneg (norm_nonneg _) (pow_nonneg hs0.le _)
  have hgB : ∀ k, ‖(taylor 1 f).coeff k‖ ≤ ‖y‖ / ‖ζ - 1‖ ^ (p ^ (m - j) - 1) := by
    intro k
    by_cases hk : k < p ^ (m - j)
    · rw [le_div_iff₀ (pow_pos hs0 _)]
      calc ‖(taylor 1 f).coeff k‖ * ‖ζ - 1‖ ^ (p ^ (m - j) - 1)
            ≤ ‖(taylor 1 f).coeff k‖ * ‖ζ - 1‖ ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0.le hs1.le (by omega))
              (norm_nonneg _)
        _ ≤ ‖y‖ := h1 k
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact hB0
  have hft : f = taylor (-1) (taylor 1 f) := by rw [taylor_taylor, neg_add_cancel, taylor_zero]
  have hai : ‖a i‖ ≤ ‖y‖ / ‖ζ - 1‖ ^ (p ^ (m - j) - 1) := by
    rw [← hfa i, hft]
    exact taylor_bound _ (by rw [norm_neg, norm_one]) hB0 hgB _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h2 := normRootOfUnitySubOne_holds p j hj _ (isPrimitiveRoot_pow_prime_pow_sub hjm hζ)
  rw [norm_primitiveRoot_pow_sub_one hj hjm hζ] at h2
  set t := ‖ζ - 1‖ ^ p ^ (m - j) with ht
  have ht0 : 0 ≤ t := pow_nonneg hs0.le _
  have hφ0 : Nat.totient (p ^ j) ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.out.pos j)).ne'
  have htv : t = ((p : ℝ)⁻¹) ^ (((Nat.totient (p ^ j) : ℕ) : ℝ)⁻¹) := by
    rw [← h2, Real.pow_rpow_inv_natCast ht0 hφ0]
  have hφr : ((Nat.totient (p ^ j) : ℕ) : ℝ) = (p : ℝ) ^ (j - 1) * ((p : ℝ) - 1) := by
    rw [Nat.totient_prime_pow hp.out (by omega), Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  have hCt : tateSenTraceConstant p j * t = 1 := by
    rw [htv, tateSenTraceConstant, hφr, one_div, ← Real.mul_rpow hp0.le (inv_nonneg.2 hp0.le),
      mul_inv_cancel₀ hp0.ne', Real.one_rpow]
  have htle : t ≤ ‖ζ - 1‖ ^ (p ^ (m - j) - 1) :=
    pow_le_pow_of_le_one hs0.le hs1.le (by omega)
  have key : 1 ≤ tateSenTraceConstant p j * ‖ζ - 1‖ ^ (p ^ (m - j) - 1) := by
    rw [← hCt]
    exact mul_le_mul_of_nonneg_left htle (le_trans zero_le_one (tateSenTraceConstant_ge1 j))
  refine hai.trans ?_
  rw [div_le_iff₀ (pow_pos hs0 _)]
  nlinarith [norm_nonneg y]

def IsBoundedComponentSum (ζ : ℕ → ℂ_[p]) (l n : ℕ) (M : ℝ) (y : ℂ_[p]) : Prop :=
  ∃ a : ℕ → ℂ_[p], (∀ i, a i ∈ cyclotomicLayer p (ζ l)) ∧ a 0 = 0 ∧ (∀ i, ‖a i‖ ≤ M) ∧
    y = ∑ k ∈ Finset.range (p ^ (n - l)), ζ n ^ k * a k

section Zeta

variable {ζ : ℕ → ℂ_[p]} (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)

include hζ hc in
theorem norm_coeff_le_traceConstant_mul_norm_sum {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) (a : ℕ → ℂ_[p])
    (ha : ∀ i, a i ∈ cyclotomicLayer p (ζ l)) {i : ℕ} (hi : i < p ^ (n - l)) :
    ‖a i‖ ≤ tateSenTraceConstant p l * ‖∑ k ∈ Finset.range (p ^ (n - l)), ζ n ^ k * a k‖ := by
  have hfe : ∑ k ∈ Finset.range (p ^ (n - l)), ζ n ^ k * a k =
      ∑ k : Fin (p ^ (n - l)), ζ n ^ (k : ℕ) * a k := Finset.sum_range (fun k => ζ n ^ k * a k)
  rw [hfe]
  have ha' : ∀ k : Fin (p ^ (n - l)), a k ∈ cyclotomicLayer p (ζ n ^ p ^ (n - l)) := by
    intro k; rw [compatible_root_pow_prime_pow_sub hc h]; exact ha k
  exact norm_coeff_le_traceConstant_mul_norm_sum_fin hl h (hζ n) (fun k => a k) ha' ⟨i, hi⟩

include hζ hc in
theorem exists_cyclotomicLayer_expansion_norm_le {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) {y : ℂ_[p]}
    (hy : y ∈ cyclotomicLayer p (ζ n)) :
    ∃ a : ℕ → ℂ_[p], (∀ i, a i ∈ cyclotomicLayer p (ζ l)) ∧
      y = ∑ k ∈ Finset.range (p ^ (n - l)), ζ n ^ k * a k ∧ ∀ i, ‖a i‖ ≤ tateSenTraceConstant p l * ‖y‖ := by
  obtain ⟨a, ha, hya⟩ := cyclotomicTower_span_powers h (hζ n) hy
  rw [compatible_root_pow_prime_pow_sub hc h] at ha
  set a' : ℕ → ℂ_[p] := fun i => if i < p ^ (n - l) then a i else 0 with ha'def
  have hmem : ∀ i, a' i ∈ cyclotomicLayer p (ζ l) := fun i => by
    simp only [ha'def]; split_ifs
    · exact ha i
    · exact zero_mem _
  have hsum : y = ∑ k ∈ Finset.range (p ^ (n - l)), ζ n ^ k * a' k := by
    rw [hya]
    exact Finset.sum_congr rfl (fun k hk => by simp only [ha'def, if_pos (Finset.mem_range.1 hk)])
  refine ⟨a', hmem, hsum, fun i => ?_⟩
  by_cases hi : i < p ^ (n - l)
  · have := norm_coeff_le_traceConstant_mul_norm_sum hζ hc hl h a' hmem hi
    rwa [← hsum] at this
  · simp only [ha'def, if_neg hi, norm_zero]
    exact mul_nonneg (le_trans zero_le_one (tateSenTraceConstant_ge1 l)) (norm_nonneg _)

include hζ hc in
theorem cyclotomicLayer_expansion_unique {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) (a b : ℕ → ℂ_[p])
    (ha : ∀ i, a i ∈ cyclotomicLayer p (ζ l)) (hb : ∀ i, b i ∈ cyclotomicLayer p (ζ l))
    (he : ∑ k ∈ Finset.range (p ^ (n - l)), ζ n ^ k * a k =
      ∑ k ∈ Finset.range (p ^ (n - l)), ζ n ^ k * b k) {i : ℕ} (hi : i < p ^ (n - l)) :
    a i = b i := by
  have hd : ∀ i, (a - b) i ∈ cyclotomicLayer p (ζ l) := fun i => sub_mem (ha i) (hb i)
  have hs := norm_coeff_le_traceConstant_mul_norm_sum hζ hc hl h (a - b) hd hi
  have e : ∑ k ∈ Finset.range (p ^ (n - l)), ζ n ^ k * (a - b) k = 0 := by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, he, sub_self]
  rw [e, norm_zero, mul_zero] at hs
  have := norm_le_zero_iff.1 hs
  rw [Pi.sub_apply, sub_eq_zero] at this
  exact this

theorem isBoundedComponentSum_zero {l n : ℕ} {M : ℝ} (hM : 0 ≤ M) : IsBoundedComponentSum ζ l n M 0 :=
  ⟨fun _ => 0, fun _ => zero_mem _, rfl, fun _ => by rw [norm_zero]; exact hM, by simp⟩

theorem isBoundedComponentSum_nonneg {l n : ℕ} {M : ℝ} {y : ℂ_[p]} (hy : IsBoundedComponentSum ζ l n M y) : 0 ≤ M := by
  obtain ⟨a, -, h0, hb, -⟩ := hy
  have := hb 0
  rwa [h0, norm_zero] at this

theorem isBoundedComponentSum_add {l n : ℕ} {M M' : ℝ} {y y' : ℂ_[p]} (hy : IsBoundedComponentSum ζ l n M y)
    (hy' : IsBoundedComponentSum ζ l n M' y') : IsBoundedComponentSum ζ l n (max M M') (y + y') := by
  obtain ⟨a, ha, h0, hb, rfl⟩ := hy
  obtain ⟨a', ha', h0', hb', rfl⟩ := hy'
  refine ⟨a + a', fun i => add_mem (ha i) (ha' i), by simp [h0, h0'], fun i => ?_, ?_⟩
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hb i) (hb' i))
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by rw [Pi.add_apply, mul_add])

theorem isBoundedComponentSum_neg {l n : ℕ} {M : ℝ} {y : ℂ_[p]} (hy : IsBoundedComponentSum ζ l n M y) :
    IsBoundedComponentSum ζ l n M (-y) := by
  obtain ⟨a, ha, h0, hb, rfl⟩ := hy
  refine ⟨-a, fun i => neg_mem (ha i), by simp [h0], fun i => by rw [Pi.neg_apply, norm_neg]; exact hb i, ?_⟩
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun k _ => by rw [Pi.neg_apply, mul_neg])

theorem isBoundedComponentSum_le {l n : ℕ} {M M' : ℝ} (hMM : M ≤ M') {y : ℂ_[p]} (hy : IsBoundedComponentSum ζ l n M y) :
    IsBoundedComponentSum ζ l n M' y := by
  obtain ⟨a, ha, h0, hb, rfl⟩ := hy
  exact ⟨a, ha, h0, fun i => (hb i).trans hMM, rfl⟩

theorem isBoundedComponentSum_sum {l n : ℕ} {M : ℝ} (hM : 0 ≤ M) {ι : Type} (s : Finset ι) (f : ι → ℂ_[p])
    (hf : ∀ i ∈ s, IsBoundedComponentSum ζ l n M (f i)) : IsBoundedComponentSum ζ l n M (∑ i ∈ s, f i) := by
  refine Finset.sum_induction f (IsBoundedComponentSum ζ l n M) (fun a b ha hb => ?_) (isBoundedComponentSum_zero hM) hf
  have := isBoundedComponentSum_add ha hb
  rwa [max_self] at this

include hζ in
theorem zeta_pow_pow_prime_pow_ne_one {l n k : ℕ} (h : l ≤ n) (hk0 : k ≠ 0) (hk : k < p ^ (n - l)) :
    (ζ n ^ k) ^ p ^ l ≠ 1 := by
  rw [← pow_mul, Ne, (hζ n).pow_eq_one_iff_dvd]
  intro hd
  have e : p ^ n = p ^ (n - l) * p ^ l := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [e] at hd
  have hd2 := Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos l) hd
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd2
  omega

include hζ hc in
theorem isBoundedComponentSum_gen {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) {w b : ℂ_[p]} (hw : w ^ p ^ n = 1)
    (hw' : w ^ p ^ l ≠ 1) (hb : b ∈ cyclotomicLayer p (ζ l)) : IsBoundedComponentSum ζ l n ‖b‖ (w * b) := by
  classical
  obtain ⟨j, -, rfl⟩ := (hζ n).eq_pow_of_pow_eq_one hw
  set N := p ^ (n - l) with hN
  have hNpos : 0 < N := pow_pos hp.out.pos _
  have hsplit : ζ n ^ j = ζ n ^ (j % N) * ζ l ^ (j / N) := by
    conv_lhs => rw [← Nat.mod_add_div j N]
    rw [pow_add, pow_mul, hN, compatible_root_pow_prime_pow_sub hc h]
  have hl1 : ‖ζ l‖ = 1 := norm_eq_one_of_pow_eq_one₂ (pow_ne_zero l hp.out.ne_zero) (hζ l).pow_eq_one
  have hk0 : j % N ≠ 0 := by
    intro h0
    apply hw'
    rw [hsplit, h0, pow_zero, one_mul, ← pow_mul, mul_comm, pow_mul, (hζ l).pow_eq_one, one_pow]
  have hc0 : ζ l ^ (j / N) * b ∈ cyclotomicLayer p (ζ l) :=
    mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _) hb
  refine ⟨fun i => if i = j % N then ζ l ^ (j / N) * b else 0, fun i => ?_, ?_, fun i => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hc0
    · exact zero_mem _
  · simp only [if_neg (Ne.symm hk0)]
  · dsimp only; split_ifs
    · rw [norm_mul, norm_pow, hl1, one_pow, one_mul]
    · rw [norm_zero]; exact norm_nonneg _
  · dsimp only
    rw [Finset.sum_eq_single (j % N)]
    · rw [if_pos rfl, hsplit, mul_assoc]
    · intro k _ hk; rw [if_neg hk, mul_zero]
    · intro hn; exact absurd (Finset.mem_range.2 (Nat.mod_lt j hNpos)) hn

include hζ hc in
theorem isBoundedComponentSum_succ {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) {M : ℝ} {y : ℂ_[p]}
    (hy : IsBoundedComponentSum ζ l n M y) : IsBoundedComponentSum ζ l (n + 1) M y := by
  have hM := isBoundedComponentSum_nonneg hy
  obtain ⟨a, ha, h0, hb, rfl⟩ := hy
  refine isBoundedComponentSum_sum hM _ _ (fun k hk => ?_)
  by_cases hk0 : k = 0
  · subst hk0; rw [h0, mul_zero]; exact isBoundedComponentSum_zero hM
  · have hw : (ζ n ^ k) ^ p ^ (n + 1) = 1 := by
      rw [← pow_mul, (hζ n).pow_eq_one_iff_dvd]
      exact Dvd.dvd.mul_left (pow_dvd_pow p (Nat.le_succ n)) k
    exact isBoundedComponentSum_le (hb k) (isBoundedComponentSum_gen hζ hc hl (h.trans (Nat.le_succ n)) hw
      (zeta_pow_pow_prime_pow_ne_one hζ h hk0 (Finset.mem_range.1 hk)) (ha k))

include hζ hc in
theorem isBoundedComponentSum_mono {l n m : ℕ} (hl : 1 ≤ l) (h : l ≤ n) (hnm : n ≤ m) {M : ℝ} {y : ℂ_[p]}
    (hy : IsBoundedComponentSum ζ l n M y) : IsBoundedComponentSum ζ l m M y := by
  induction m, hnm using Nat.le_induction with
  | base => exact hy
  | succ m hnm ih => exact isBoundedComponentSum_succ hζ hc hl (h.trans hnm) ih

include hζ hc in
theorem isBoundedComponentSum_Kl {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) {M : ℝ} {z : ℂ_[p]}
    (hz : z ∈ cyclotomicLayer p (ζ l)) (hX : IsBoundedComponentSum ζ l n M z) : z = 0 := by
  classical
  obtain ⟨a, ha, h0, -, hz'⟩ := hX
  have hNpos : 0 < p ^ (n - l) := pow_pos hp.out.pos _
  have hb : ∀ i, (fun i => if i = 0 then z else 0) i ∈ cyclotomicLayer p (ζ l) := fun i => by
    simp only; split_ifs
    · exact hz
    · exact zero_mem _
  have hbs : ∑ k ∈ Finset.range (p ^ (n - l)), ζ n ^ k * (fun i => if i = 0 then z else 0) k = z := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro hn; exact absurd (Finset.mem_range.2 hNpos) hn
  have := cyclotomicLayer_expansion_unique hζ hc hl h a _ ha hb (hz'.symm.trans hbs.symm) hNpos
  rw [h0] at this
  simp only [if_pos rfl] at this
  exact this.symm

include hc in
theorem isBoundedComponentSum_memK {l n : ℕ} (h : l ≤ n) {M : ℝ} {y : ℂ_[p]} (hy : IsBoundedComponentSum ζ l n M y) :
    y ∈ cyclotomicLayer p (ζ n) := by
  obtain ⟨a, ha, -, -, rfl⟩ := hy
  exact sum_mem (fun k _ => mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)
    (cyclotomicLevel_mono hc h (ha k)))

theorem smul_ne_one (σ : baseGaloisGroup p) {u : ℂ_[p]} (hu : u ≠ 1) : σ • u ≠ 1 := by
  intro h1
  apply hu
  rw [← baseGaloisGroup_inv_smul_smul σ u, h1, padicComplex_galois_smul_one]

include hζ hc in
theorem isBoundedComponentSum_smul {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) (σ : baseGaloisGroup p)
    (hσ : ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ))) {M : ℝ} {y : ℂ_[p]}
    (hy : IsBoundedComponentSum ζ l n M y) : IsBoundedComponentSum ζ l n M (σ • y) := by
  have hM := isBoundedComponentSum_nonneg hy
  obtain ⟨a, ha, h0, hb, rfl⟩ := hy
  rw [baseGaloisGroup_smul_sum]
  refine isBoundedComponentSum_sum hM _ _ (fun k hk => ?_)
  rw [AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_smul_mul₂, smul_eq_of_mem_cyclotomicLayer_of_level hζ σ hσ (ha k)]
  by_cases hk0 : k = 0
  · subst hk0; rw [h0, mul_zero]; exact isBoundedComponentSum_zero hM
  · have hw : (σ • ζ n ^ k) ^ p ^ n = 1 := by
      rw [← AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_pow, ← pow_mul, mul_comm, pow_mul, (hζ n).pow_eq_one, one_pow,
        padicComplex_galois_smul_one]
    have hw' : (σ • ζ n ^ k) ^ p ^ l ≠ 1 := by
      rw [← AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_pow]
      exact smul_ne_one σ (zeta_pow_pow_prime_pow_ne_one hζ h hk0 (Finset.mem_range.1 hk))
    exact isBoundedComponentSum_le (hb k) (isBoundedComponentSum_gen hζ hc hl h hw hw' (ha k))

include hζ hc in
theorem exists_isBoundedComponentSum_sub {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) {y : ℂ_[p]} (hy : y ∈ cyclotomicLayer p (ζ n)) :
    ∃ z ∈ cyclotomicLayer p (ζ l), ‖z‖ ≤ tateSenTraceConstant p l * ‖y‖ ∧
      IsBoundedComponentSum ζ l n (tateSenTraceConstant p l * ‖y‖) (y - z) := by
  classical
  obtain ⟨a, ha, hya, hb⟩ := exists_cyclotomicLayer_expansion_norm_le hζ hc hl h hy
  have hNpos : 0 < p ^ (n - l) := pow_pos hp.out.pos _
  refine ⟨a 0, ha 0, hb 0, fun i => if i = 0 then 0 else a i, fun i => ?_, by simp, fun i => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact zero_mem _
    · exact ha i
  · dsimp only; split_ifs
    · rw [norm_zero]; exact mul_nonneg (le_trans zero_le_one (tateSenTraceConstant_ge1 l)) (norm_nonneg _)
    · exact hb i
  · have e : ∀ k, ζ n ^ k * a k = ζ n ^ k * (if k = 0 then 0 else a k) + (if k = 0 then a 0 else 0) := by
      intro k; by_cases hk : k = 0
      · subst hk; simp
      · simp [hk]
    conv_lhs => rw [hya]
    rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.2 hNpos), add_sub_cancel_right]

include hζ hc in
theorem smul_mem_cyclotomicLayer {l n : ℕ} (hl : 1 ≤ l) (h : l ≤ n) (σ : baseGaloisGroup p)
    (hσ : ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ))) {y : ℂ_[p]} (hy : y ∈ cyclotomicLayer p (ζ n)) :
    σ • y ∈ cyclotomicLayer p (ζ n) := by
  obtain ⟨z, hz, -, hX⟩ := exists_isBoundedComponentSum_sub hζ hc hl h hy
  have e : y = z + (y - z) := by ring
  rw [e, AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_add_padicComplex, smul_eq_of_mem_cyclotomicLayer_of_level hζ σ hσ hz]
  exact add_mem (cyclotomicLevel_mono hc h hz) (isBoundedComponentSum_memK hc h (isBoundedComponentSum_smul hζ hc hl h σ hσ hX))

end Zeta

end

end AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower
