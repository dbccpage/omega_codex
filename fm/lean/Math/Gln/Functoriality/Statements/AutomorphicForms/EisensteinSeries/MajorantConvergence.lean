import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.EisensteinMajorantConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks)
open AutomorphicRepComparison (HasAdelicLeviComponent)
open RankinSelbergTheory (G)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK LogIdeleNorm AdelicMaximalCompact₂ ideleToAdele jG tG aT adK jG_tG_eq_self adelicEmbedding_rational_eq_map)
open UnitaryWhittaker (ht)
open UnitaryWhittaker.B1 (hR BK lx)
section ord
variable {r : ℕ} {m : Fin r → ℕ}
theorem sig_val (i : Fin r) (a : Fin (m i)) : (finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin (m i)) : ℕ) =
    ∑ x ∈ Finset.range i, (if h : x < r then m ⟨x, h⟩ else 0) + a := by
  rw [finSigmaFinEquiv_apply, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dif_pos (x.2.trans i.2)]; rfl
theorem sig_lt {i j : Fin r} (h : i < j) (a : Fin (m i)) (b : Fin (m j)) :
    finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin (m i)) < finSigmaFinEquiv ⟨j, b⟩ := by
  rw [Fin.lt_def, sig_val, sig_val]
  have h1 : ∑ x ∈ Finset.range (i + 1), (if h : x < r then m ⟨x, h⟩ else 0) ≤
      ∑ x ∈ Finset.range j, (if h : x < r then m ⟨x, h⟩ else 0) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Fin.lt_def.1 h))
  rw [Finset.sum_range_succ, dif_pos i.2] at h1
  have := a.2
  simp only [Fin.eta] at h1
  omega
theorem sig_lt_same {i : Fin r} (a b : Fin (m i)) :
    finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin (m i)) < finSigmaFinEquiv ⟨i, b⟩ ↔ a < b := by
  rw [Fin.lt_def, sig_val, sig_val, Fin.lt_def]; omega
theorem sig_le {i j : Fin r} {a : Fin (m i)} {b : Fin (m j)}
    (h : finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin (m i)) < finSigmaFinEquiv ⟨j, b⟩) : i ≤ j :=
  not_lt.1 fun h' => lt_asymm h (sig_lt h' b a)
theorem up_of {A : Type} [CommRing A] {P : GL (Fin (∑ i, m i)) A} {b : ∀ i, GL (Fin (m i)) A} (h : HasLeviBlocks P b)
    (hb : ∀ i, (b i).val.IsUpperTriangular) : P.val.IsUpperTriangular := fun x y hxy => by
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  rcases (sig_le hxy).eq_or_lt with rfl | hl
  · rw [h.2]; exact hb _ ((sig_lt_same _ _).1 hxy)
  · exact h.1 (by simpa using hl)
theorem blk_of {A : Type} [CommRing A] {P : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A} (h : P.BlockTriangular id) :
    P.BlockTriangular fun a => (finSigmaFinEquiv.symm a).1 := fun x y hxy => by
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  exact h (sig_lt (by simpa using hxy) c a)
theorem levi_blockDiagonalGL {A : Type} [CommRing A] (y : ∀ i, GL (Fin (m i)) A) : HasLeviBlocks (blockDiagonalGL₄ y) y := by
  have e : ∀ x z, (blockDiagonalGL₄ y).val (finSigmaFinEquiv x) (finSigmaFinEquiv z) =
      Matrix.blockDiagonal' (fun i => (y i).val) x z := fun x z => by
    show Matrix.blockDiagonal' (fun i => (y i).val) (finSigmaFinEquiv.symm (finSigmaFinEquiv x))
      (finSigmaFinEquiv.symm (finSigmaFinEquiv z)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨fun x z h => ?_, fun i a b => by rw [e, Matrix.blockDiagonal'_apply_eq]⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := finSigmaFinEquiv.surjective z
  have : j < i := by simpa using h
  rw [e, Matrix.blockDiagonal'_apply_ne _ _ _ this.ne']
theorem real_bd (hm : ∀ i, 0 < m i) {l : Fin (∑ i, m i) → ℝ} {C c : ℝ} (c0 : 0 ≤ c)
    (h1 : ∀ p : ℕ, -C ≤ ∑ b with p ≤ b.val, l b)
    (h2 : ∀ i (a b : Fin (m i)), a ≤ b → -c ≤ l (finSigmaFinEquiv ⟨i, a⟩) - l (finSigmaFinEquiv ⟨i, b⟩))
    {h : Fin r → ℝ} (h3 : ∀ i, h i = ∑ a, l (finSigmaFinEquiv ⟨i, a⟩)) (h4 : ∑ i, h i = 0) :
    (∀ i, -C ≤ tail h i) ∧ ∀ a, l a ≤ (∑ i, m i : ℕ) * (c + ∑ i, (tail h i + C)) := by
  let la : ∀ i, Fin (m i) := fun i => ⟨m i - 1, by have := hm i; omega⟩
  have hla : ∀ i (a : Fin (m i)), a ≤ la i := fun i a => Fin.le_def.2 (by have := a.2; simp only [la]; omega)
  let z : Fin r → Fin (∑ i, m i) := fun i => finSigmaFinEquiv ⟨i, la i⟩
  have t1 : ∀ i, tail h i = ∑ b with z i < b, l b := fun i => by
    rw [Finset.sum_filter, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, tail, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [h3]; exact Finset.sum_congr rfl fun a _ => (if_pos (sig_lt hij _ _)).symm
    · refine (Finset.sum_eq_zero fun a _ => if_neg fun hh => ?_).symm
      rcases (sig_le hh).eq_or_lt with rfl | hl
      · exact absurd ((sig_lt_same _ _).1 hh) (not_lt.2 (hla _ a))
      · exact hij hl
  have t2 : ∀ i, -C ≤ tail h i := fun i => by
    rw [t1]; exact h1 ((z i).val + 1)
  have t3 : ∀ i, -C ≤ l (z i) + tail h i := fun i => by
    have := h1 (z i).val
    rw [show (Finset.univ.filter fun b : Fin (∑ i, m i) => (z i).val ≤ b.val) =
      insert (z i) (Finset.univ.filter fun b => z i < b) by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, Fin.lt_def]
        omega, Finset.sum_insert (by simp)] at this
    rw [t1]; exact this
  refine ⟨t2, fun a => ?_⟩
  set M := c + ∑ i, (tail h i + C) with hM
  have p0 : ∀ i, 0 ≤ tail h i + C := fun i => by linarith [t2 i]
  have M0 : 0 ≤ M := add_nonneg c0 (Finset.sum_nonneg fun i _ => p0 i)
  have t4 : ∀ b, 0 ≤ l b + M := fun b => by
    obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective b
    have := Finset.single_le_sum (f := fun i => tail h i + C) (fun i _ => p0 i) (Finset.mem_univ i)
    have := h2 i a _ (hla i a)
    have := t3 i
    simp only [z] at this
    linarith
  have t5 : ∑ b, l b = 0 := by
    rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, ← h4]
    exact Finset.sum_congr rfl fun i _ => (h3 i).symm
  have := Finset.single_le_sum (f := fun b => l b + M) (fun b _ => t4 b) (Finset.mem_univ a)
  rw [Finset.sum_add_distrib, t5, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
  linarith
end ord
variable {K : Type} [Field K] [NumberField K]
theorem exists_reduction_upperTriangular_mul_compact (K : Type) [Field K] [NumberField K] (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ g : GL (Fin n) (AdeleRingProduct K), ∃ γ : GL (Fin n) K, ∃ b,
    ∃ k ∈ AdelicMaximalCompact₂ K (Fin n), b.val.IsUpperTriangular ∧ GeneralLinearGroup.map (φK K) γ * g = b * k ∧
      ∀ i j, i ≤ j → -c ≤ LogIdeleNorm (b.val i i) - LogIdeleNorm (b.val j j) := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  obtain ⟨c, hc⟩ := LocalHarmonicAnalysis.Red.red (adK χ).lg (adK χ).minkowskiRankTwo_data (AdelicMaximalCompact₂ K (Fin n)) (isCompact_iUnion fun i => isCompact_iUnion fun j =>
    (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ).image (SymplecticTransfer.gl_entry_cont i j)) (fun k hk a c => Set.mem_iUnion₂.2 ⟨a, c, k, hk, rfl⟩) LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL
  obtain ⟨c', hc'⟩ := LocalHarmonicAnalysis.Red.chain (ι := Fin n) c
  refine ⟨|c'|, abs_nonneg _, fun g => ?_⟩
  obtain ⟨γ, b, k, hk, hb, e, hl⟩ := hc g
  refine ⟨γ, b, k, hk, hb, e, fun i j hij => (neg_le_neg (le_abs_self c')).trans
    (hc' (fun i => LogIdeleNorm (b.val i i)) (fun i j h => ?_) i j hij)⟩
  have : LogIdeleNorm (b.val j j) - c ≤ LogIdeleNorm (b.val i i) := hl i j h
  linarith
theorem neg_le_sum_logNorm_diag_tail (K : Type) [Field K] [NumberField K] (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : GL (Fin n) K) (b k : GL (Fin n) (AdeleRingProduct K)),
    k ∈ AdelicMaximalCompact₂ K (Fin n) → b.val.IsUpperTriangular → GeneralLinearGroup.map (φK K) γ = b * k →
      ∀ p : ℕ, -C ≤ ∑ a : Fin n with p ≤ a.val, LogIdeleNorm (b.val a a) := by
  obtain ⟨C, e, C0, h⟩ := UnitaryWhittaker.B1.lowB (K := K) (m := n)
  have l0 := Real.log_nonneg (UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (1 : GL (Fin n) (AdeleRingProduct K))⁻¹)
  have p0 : 0 ≤ C + e * Real.log (ht (1 : GL (Fin n) (AdeleRingProduct K))⁻¹) := by positivity
  refine ⟨_, p0, fun γ b k hk hb he p => ?_⟩
  obtain ⟨t, ht'⟩ := UnitaryWhittaker.B1.exists_t hb
  by_cases hp : p < n
  · refine (h γ 1 b k t hk hb ht' (by rw [mul_one]; exact he) p hp).trans_eq ?_
    have : ∀ a : Fin n, LogIdeleNorm (b.val a a) = lx t a := fun a => by rw [ht', LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, lx, dif_pos a.2]
    simp only [this]
    rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun a => if p ≤ a then lx t a else 0), ← Finset.sum_filter,
      ← Finset.sum_Ico_eq_sum_range]
    congr 1; ext a; simp [and_comm]
  · rw [Finset.filter_false_of_mem fun a _ => by have := a.2; omega, Finset.sum_empty]; linarith
theorem exists_height_borel_mul_le_exp (K : Type) [Field K] [NumberField K] (n : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ (γ : GL (Fin n) K) (b k : GL (Fin n) (AdeleRingProduct K)),
    k ∈ AdelicMaximalCompact₂ K (Fin n) → b.val.IsUpperTriangular → GeneralLinearGroup.map (φK K) γ = b * k →
      ∃ δ ∈ BK K n, ∀ M, 0 ≤ M → (∀ a, LogIdeleNorm (b.val a a) ≤ M) → hR (δ * γ) ≤ D * Real.exp M := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  obtain ⟨ω, S, B, w, s, -, h⟩ := UnitaryWhittaker.B1.borel_eq_rational_mul_compact_mul_torus_mul_compact (m := n) χ
  obtain ⟨C1, c1, h1⟩ := UnitaryWhittaker.B1.ht_cpt w
  obtain ⟨C2, c2, h2⟩ := UnitaryWhittaker.B1.ht_cpt (s.mul (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ))
  refine ⟨C1 * ((1 + n) * Real.exp |B|) * C2, by positivity, fun γ b k hk hb he => ?_⟩
  obtain ⟨δ, hδ, u, hu, τ, y, hy, hτ, e⟩ := h b hb
  refine ⟨δ⁻¹, inv_mem hδ, fun M M0 hM => ?_⟩
  have e1 : GeneralLinearGroup.map (φK K) (δ⁻¹ * γ) = u * aT τ * (y * k) := by
    rw [map_mul, map_inv, he, e]; group
  have d1 : (1 : ℝ) ≤ dK K := by exact_mod_cast dK_pos
  have B0 := abs_nonneg B
  have t1 : ∀ a, τ a ≤ |B| + M := fun a => by
    have := (abs_le.1 (hτ a)).1
    have := hM a
    have := le_abs_self B
    by_cases h0 : τ a ≤ 0
    · linarith
    · nlinarith
  have t2 : ht (aT τ : GL (Fin n) (AdeleRingProduct K)) ≤ (1 + n) * Real.exp (|B| + M) := by
    refine (UnitaryWhittaker.B1.ht_aT τ).trans ?_
    have a1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Real.exp_le_exp.2 (t1 a)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at a1
    have := Real.one_le_exp (add_nonneg B0 M0)
    linarith
  have q1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (aT τ : GL (Fin n) (AdeleRingProduct K))
  have q2 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (y * k)
  rw [hR, e1]
  refine (UnitaryWhittaker.AdelicUnitaryHeight.ht_mul _ _).trans ((mul_le_mul ((UnitaryWhittaker.AdelicUnitaryHeight.ht_mul _ _).trans
    (mul_le_mul (h1 u hu) t2 (by linarith) (by linarith))) (h2 _ ⟨y, hy, k, hk, rfl⟩) (by linarith) (by positivity)).trans_eq ?_)
  rw [Real.exp_add]; ring
theorem logAbsDet_up {n : ℕ} {b : GL (Fin n) (AdeleRingProduct K)} (hb : b.val.IsUpperTriangular) : LogAbsDet (tG b) = ∑ a, LogIdeleNorm (b.val a a) := by
  rw [LogAbsDet, ← LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, jG_tG_eq_self, det_of_isUpperTriangular hb]
  exact LocalHarmonicAnalysis.FlathNumberField.lgK.prod _ fun a => LocalHarmonicAnalysis.Red.up_unit hb a
theorem rep_bd (hB : Bas) (hL : Lev) {r : ℕ} {m : Fin r → ℕ} (hm : ∀ i, 0 < m i) {Hf : G K (∑ i, m i) → Fin r → ℝ}
    (hH : IsIwasawaLogHeight m Hf) : ∃ C D : ℝ, 0 < D ∧ ∀ γ, ∃ δ ∈ RationalParabolic₂ K m, (∀ i, -C ≤ tail (Hf (rationalToAdelicGL₄ K _ γ)) i) ∧
      hR (δ * γ) ≤ D * Real.exp ((∑ i, m i : ℕ) * ∑ i, (tail (Hf (rationalToAdelicGL₄ K _ γ)) i + C)) := by
  obtain ⟨L1, -, -, -, L5, L6, -, L8, L9, L10, -⟩ := hL hB K r m hm
  have B2 : ∀ n (a b : G K n), LogAbsDet (a * b) = LogAbsDet a + LogAbsDet b := fun n => (hB K n).2.1
  have B3 : ∀ n γ, LogAbsDet (rationalToAdelicGL₄ K (Fin n) γ) = 0 := fun n => (hB K n).2.2.1
  have B4 : ∀ n, ∀ k ∈ StandardMaximalCompactAdelic K n, LogAbsDet k = 0 := fun n => (hB K n).2.2.2.1
  have B5 : ∀ n (g : G K n), g ∈ StandardMaximalCompactAdelic K n ↔ jG g ∈ AdelicMaximalCompact₂ K (Fin n) := fun n => (hB K n).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  choose c c0 hc using fun i => exists_reduction_upperTriangular_mul_compact K (m i)
  obtain ⟨C, C0, hC⟩ := neg_le_sum_logNorm_diag_tail K (∑ i, m i)
  obtain ⟨D, D0, hD⟩ := exists_height_borel_mul_le_exp K (∑ i, m i)
  refine ⟨C, D * Real.exp ((∑ i, m i : ℕ) * ∑ i, c i), by positivity, fun γ => ?_⟩
  obtain ⟨p, y, k, hk, hp, e⟩ := L9 (rationalToAdelicGL₄ K _ γ)
  choose δ b κ hκ hb he hl using fun i => hc i (jG (y i))
  have hκ' : ∀ i, tG (κ i) ∈ StandardMaximalCompactAdelic K (m i) := fun i => (B5 _ _).2 (by rw [jG_tG_eq_self]; exact hκ i)
  have he' : ∀ i, rationalToAdelicGL₄ K _ (δ i) * y i = tG (b i) * tG (κ i) := fun i => LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by
    rw [map_mul, map_mul, adelicEmbedding_rational_eq_map, jG_tG_eq_self, jG_tG_eq_self, he])
  have hq := (L6 _ _ (L5 _ _ _ _ (L5 _ _ _ _ ((L10 (blockDiagonalGL₄ δ)).2.2 δ (levi_blockDiagonalGL δ)) hp)
    (L6 _ _ (L1 fun i => tG (κ i))).1)).2.2.2
  set q := jG (rationalToAdelicGL₄ K _ (blockDiagonalGL₄ δ) * p * (adelicBlockDiagonal fun i => tG (κ i))⁻¹) with hq0
  have hq' : HasLeviBlocks q b := by
    convert hq using 2 with i
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [he', mul_inv_cancel_right, jG_tG_eq_self]
  have hup := up_of hq' hb
  have hk' : jG ((adelicBlockDiagonal fun i => tG (κ i)) * k) ∈ AdelicMaximalCompact₂ K _ := (B5 _ _).1 (mul_mem (L8 _ hκ') hk)
  have e2 : GeneralLinearGroup.map (φK K) (blockDiagonalGL₄ δ * γ) = q * jG ((adelicBlockDiagonal fun i => tG (κ i)) * k) := by
    rw [← adelicEmbedding_rational_eq_map, hq0, ← map_mul, map_mul (rationalToAdelicGL₄ K _), e]; congr 1; group
  have hy : Hf (rationalToAdelicGL₄ K _ γ) = fun i => LogAbsDet (y i) := by rw [e]; exact hH.2 p y k hk hp
  have cs : ∀ i, c i ≤ ∑ i, c i := fun i => Finset.single_le_sum (fun i _ => c0 i) (Finset.mem_univ i)
  have s0 : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => c0 i
  obtain ⟨r1, r2⟩ := real_bd hm (l := fun a => LogIdeleNorm (q.val a a)) (h := Hf (rationalToAdelicGL₄ K _ γ)) s0 (hC _ _ _ hk' hup e2)
    (fun i a a' h => by
      simp only [hq'.2]
      exact (neg_le_neg (cs i)).trans (hl i a a' h))
    (fun i => by
      have := congrArg LogAbsDet (he' i)
      rw [B2, B2, B3, B4 _ _ (hκ' i), logAbsDet_up (hb i)] at this
      simp only [hq'.2, hy]; linarith)
    (by
      have := B3 _ γ
      rw [e, B2, B4 _ _ hk, (L6 _ _ hp).2.1] at this
      simp only [hy]; linarith)
  obtain ⟨ε, hε, hε'⟩ := hD _ _ _ hk' hup e2
  refine ⟨ε * blockDiagonalGL₄ δ, mul_mem ((L10 ε).2.1.2 (blk_of hε)) ((L10 _).1.2 ⟨δ, levi_blockDiagonalGL δ⟩), r1, ?_⟩
  have s1 : 0 ≤ ∑ i, (tail (Hf (rationalToAdelicGL₄ K _ γ)) i + C) := Finset.sum_nonneg fun i _ => by linarith [r1 i]
  rw [mul_assoc ε]
  refine (hε' _ (by positivity) r2).trans_eq ?_
  rw [mul_add, Real.exp_add, mul_assoc]
end IsobaricSumTheory.EisensteinMajorantConvergence
namespace IsobaricSumTheory
open UnitaryWhittaker.B1 (hR)
theorem eisenstein_majorant_convergence_holds : EisensteinSumBound := by
  intro hB hL K _ _ r m hm Hf hH
  obtain ⟨C, D, D0, h⟩ := EisensteinMajorantConvergence.rep_bd hB hL hm hH
  obtain ⟨κ, κ0, hκ⟩ := UnitaryWhittaker.B1.ht_sum (K := K) (m := ∑ i, m i)
  refine ⟨κ * (∑ i, m i : ℕ), by positivity, fun σ hσ => ?_⟩
  choose δ hδ h1 h2 using h
  have cl : ∀ x : Cos K m, Quotient.mk _ (δ x.out * x.out) = x := fun x => by
    conv_rhs => rw [← Quotient.out_eq x]
    exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using inv_mem (hδ x.out)))
  have inj : Function.Injective fun x : Cos K m => δ x.out * x.out := fun x y e => by
    rw [← cl x, ← cl y]; exact congrArg _ e
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun x => ?_)
    (((hκ κ le_rfl).comp_injective inj).mul_left (Real.exp (C * ∑ i, σ i) * D ^ κ))
  have a1 := h1 x.out
  have a2 := h2 x.out
  set T := fun i => tail (Hf (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ x.out)) i with hT
  have p1 := UnitaryWhittaker.B1.one_le_rationalHeight (δ x.out * x.out)
  have a3 := Real.log_le_log (by linarith) a2
  rw [Real.log_mul D0.ne' (Real.exp_pos _).ne', Real.log_exp] at a3
  show _ ≤ _ * hR (δ x.out * x.out) ^ (-κ)
  rw [Real.rpow_def_of_pos D0, Real.rpow_def_of_pos (by linarith), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have a4 : κ * (∑ i, m i : ℕ) * ∑ i, (T i + C) ≤ ∑ i, σ i * (T i + C) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hσ i) (by linarith [a1 i])
  have a5 : ∑ i, σ i * (T i + C) = ∑ i, σ i * T i + C * ∑ i, σ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have a6 := mul_le_mul_of_nonneg_left a3 κ0
  show -∑ i, σ i * T i ≤ _
  linarith
end IsobaricSumTheory
end
