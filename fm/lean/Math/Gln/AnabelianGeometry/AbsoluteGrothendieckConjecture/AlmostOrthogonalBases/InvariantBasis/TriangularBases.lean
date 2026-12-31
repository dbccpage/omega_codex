import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.InvariantBasis.ClassComponents

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def initialCombination {m Q : ℕ} (e : Fin m → Fin Q → S.Ainf) (k : ℕ) (c : Fin m → S.Ainf) :
    Fin Q → S.Ainf :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), c j • e j

section Lin

variable {S} {m Q : ℕ} (e : Fin m → Fin Q → S.Ainf)

theorem filter_val_lt_succ_eq_insert (kk : Fin m) :
    Finset.univ.filter (fun j : Fin m => j.val < kk.val + 1) =
      insert kk (Finset.univ.filter (fun j : Fin m => j.val < kk.val)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

theorem notMem_filter_val_lt_self (kk : Fin m) :
    kk ∉ Finset.univ.filter (fun j : Fin m => j.val < kk.val) := by
  simp

theorem sum_filter_val_lt_succ {M : Type*} [AddCommMonoid M] (kk : Fin m) (f : Fin m → M) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < kk.val + 1), f j =
      f kk + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < kk.val), f j := by
  rw [filter_val_lt_succ_eq_insert, Finset.sum_insert (notMem_filter_val_lt_self kk)]

theorem sum_filter_val_lt_eq_of_eq_zero {M : Type*} [AddCommMonoid M] {k i : ℕ} (hki : k ≤ i) (f : Fin m → M)
    (hf : ∀ l : Fin m, k ≤ l.val → f l = 0) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i), f j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), f j := by
  symm
  refine Finset.sum_subset (fun j hj => ?_) (fun j hj hj' => hf j ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'; omega

theorem initialCombination_zero (c : Fin m → S.Ainf) : initialCombination S e 0 c = 0 := by
  unfold initialCombination
  simp

theorem initialCombination_succ (kk : Fin m) (c : Fin m → S.Ainf) :
    initialCombination S e (kk.val + 1) c = c kk • e kk + initialCombination S e kk.val c := by
  unfold initialCombination
  rw [sum_filter_val_lt_succ]

theorem triangularCombination_eq (U : Fin m → Fin m → S.PS) (kk : Fin m) :
    triangularCombination S U e kk = S.mono 0 (U kk kk) • e kk + initialCombination S e kk.val (fun j => S.mono 0 (U j kk)) := by
  have hs := initialCombination_succ e kk (fun j => S.mono 0 (U j kk))
  rw [← hs]
  unfold triangularCombination initialCombination
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

theorem initialCombination_smul (k : ℕ) (a : S.Ainf) (c : Fin m → S.Ainf) :
    a • initialCombination S e k c = initialCombination S e k (fun j => a * c j) := by
  unfold initialCombination
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]

theorem initialCombination_sub (k : ℕ) (c d : Fin m → S.Ainf) :
    initialCombination S e k c - initialCombination S e k d = initialCombination S e k (fun j => c j - d j) := by
  unfold initialCombination
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [sub_smul]

theorem initialCombination_add (k : ℕ) (c d : Fin m → S.Ainf) :
    initialCombination S e k c + initialCombination S e k d = initialCombination S e k (fun j => c j + d j) := by
  unfold initialCombination
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [add_smul]

theorem smul_sub_top_term_eq_initialCombination (U : Fin m → Fin m → S.PS) (kk : Fin m) (c : Fin m → S.Ainf) :
    S.mono 0 (U kk kk) • initialCombination S e (kk.val + 1) c - c kk • triangularCombination S U e kk =
      initialCombination S e kk.val (fun j => S.mono 0 (U kk kk) * c j - c kk * S.mono 0 (U j kk)) := by
  rw [initialCombination_succ, triangularCombination_eq, smul_add, smul_add, smul_smul, smul_smul, mul_comm (c kk),
    initialCombination_smul, initialCombination_smul, ← initialCombination_sub]
  abel

theorem entriesMem_initialCombination {n k : ℕ} (he : ∀ k i, e k i ∈ S.A n S.F') {c : Fin m → S.Ainf}
    (hc : ∀ j, c j ∈ S.A n S.F') : entriesMem S n (initialCombination S e k c) :=
  entriesMem_sum _ fun j _ => entriesMem_smul (hc j) (he j)

theorem entriesMem_triangularCombination {n : ℕ} (he : ∀ k i, e k i ∈ S.A n S.F') {U : Fin m → Fin m → S.PS}
    {kk : Fin m} (hU : ∀ j, U j kk ∈ S.PolydiscTateAlgebra S.F') : entriesMem S n (triangularCombination S U e kk) :=
  entriesMem_sum _ fun j _ => entriesMem_smul (mono0_mem S (hU j)) (he j)

end Lin

section Clear

variable {S} {m Q : ℕ} {e : Fin m → Fin Q → S.Ainf} {U : Fin m → Fin m → S.PS} {n i : ℕ}

theorem exists_denominator_initialCombination_eq_sum (hU : ∀ j k : Fin m, k.val < i → U j k ∈ S.PolydiscTateAlgebra S.F')
    (hUd : ∀ k : Fin m, k.val < i → U k k ≠ 0) :
    ∀ k, k ≤ i → k ≤ m → ∀ c : Fin m → S.Ainf, (∀ j, c j ∈ S.A n S.F') →
      ∃ D ∈ S.PolydiscTateAlgebra S.F', D ≠ 0 ∧ ∃ ν : Fin m → S.Ainf, (∀ l, ν l ∈ S.A n S.F') ∧
        S.mono 0 D • initialCombination S e k c =
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < k), ν l • triangularCombination S U e l := by
  intro k
  induction k with
  | zero =>
    intro _ _ c _
    refine ⟨1, one_mem _, one_ne_zero, 0, fun _ => zero_mem _, ?_⟩
    rw [initialCombination_zero, smul_zero]
    simp
  | succ k ih =>
    intro hk hkm' c hc
    have hkm : k < m := by omega
    let kk : Fin m := ⟨k, hkm⟩
    have hkk : kk.val < i := by show k < i; omega
    obtain ⟨D, hD, hD0, ν, hν, heq⟩ := ih (by omega) (by omega)
      (fun j => S.mono 0 (U kk kk) * c j - c kk * S.mono 0 (U j kk))
      (fun j => sub_mem (mul_mem (mono0_mem S (hU kk kk hkk)) (hc j))
        (mul_mem (hc kk) (mono0_mem S (hU j kk hkk))))
    refine ⟨D * U kk kk, mul_mem hD (hU kk kk hkk), mul_ne_zero hD0 (hUd kk hkk),
      fun l => if l = kk then S.mono 0 D * c kk else ν l, fun l => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact mul_mem (mono0_mem S hD) (hc kk)
      · exact hν l
    · have hdec := smul_sub_top_term_eq_initialCombination e U kk c
      have h1 : S.mono 0 (U kk kk) • initialCombination S e (kk.val + 1) c =
          c kk • triangularCombination S U e kk + initialCombination S e kk.val
            (fun j => S.mono 0 (U kk kk) * c j - c kk * S.mono 0 (U j kk)) := by
        rw [← hdec]; abel
      show S.mono 0 (D * U kk kk) • initialCombination S e (kk.val + 1) c = _
      rw [mono0_mul, mul_smul, h1, smul_add, heq, smul_smul,
        show k + 1 = kk.val + 1 from rfl, sum_filter_val_lt_succ]
      dsimp only
      rw [if_pos rfl]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have : l ≠ kk := fun h => by
        rw [h] at hl; exact notMem_filter_val_lt_self kk hl
      rw [if_neg this]

end Clear

section Top

variable {S} {m Q : ℕ} {e : Fin m → Fin Q → S.Ainf} {U : Fin m → Fin m → S.PS} {n i : ℕ} {C : ℝ}

theorem top_coeff_norm_le (hW : W4Norm S) (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    (he : ∀ k i, e k i ∈ S.A n S.F') (hAO : almostOrthogonalUpTo S n U e i C) (kk : Fin m) (hkk : kk.val < i)
    (c : Fin m → S.Ainf) (hc : ∀ j, c j ∈ S.A n S.F') :
    S.snorm (c kk) * vectorSpectralNorm S (triangularCombination S U e kk) ≤
      C * S.gauss (U kk kk) * vectorSpectralNorm S (initialCombination S e (kk.val + 1) c) := by
  obtain ⟨hU, hUd, hB⟩ := hAO
  obtain ⟨D, hD, hD0, ν, hν, heq⟩ := exists_denominator_initialCombination_eq_sum hU hUd kk.val hkk.le kk.isLt.le
    (fun j => S.mono 0 (U kk kk) * c j - c kk * S.mono 0 (U j kk))
    (fun j => sub_mem (mul_mem (mono0_mem S (hU kk kk hkk)) (hc j))
      (mul_mem (hc kk) (mono0_mem S (hU j kk hkk))))
  have hdec := smul_sub_top_term_eq_initialCombination e U kk c
  have h1 : S.mono 0 (U kk kk) • initialCombination S e (kk.val + 1) c =
      c kk • triangularCombination S U e kk + initialCombination S e kk.val
        (fun j => S.mono 0 (U kk kk) * c j - c kk * S.mono 0 (U j kk)) := by
    rw [← hdec]; abel
  let la : Fin m → S.Ainf := fun l =>
    if l = kk then S.mono 0 D * c kk else if l.val < kk.val then ν l else 0
  have hla : ∀ l, la l ∈ S.A n S.F' := fun l => by
    dsimp only [la]
    split_ifs
    · exact mul_mem (mono0_mem S hD) (hc kk)
    · exact hν l
    · exact zero_mem _
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i), la j • triangularCombination S U e j =
      S.mono 0 D • (S.mono 0 (U kk kk) • initialCombination S e (kk.val + 1) c) := by
    rw [sum_filter_val_lt_eq_of_eq_zero (k := kk.val + 1) (by omega) _ (fun l hl => by
      have h2 : l ≠ kk := fun h => by rw [h] at hl; omega
      have h3 : ¬ l.val < kk.val := by omega
      simp only [la, if_neg h2, if_neg h3, zero_smul]), sum_filter_val_lt_succ, h1, smul_add, heq,
      smul_smul]
    simp only [la, if_pos rfl]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l.val < kk.val := by simpa using hl
    have : l ≠ kk := fun h => by rw [h] at hl'; omega
    rw [if_neg this, if_pos hl']
  have hb := hB la hla kk hkk
  rw [hsum] at hb
  have hlc := entriesMem_initialCombination (k := kk.val + 1) e he hc
  rw [vectorSpectralNorm_smul_of_entriesMem S hW hT (mono0_mem S hD) (entriesMem_smul (mono0_mem S
      (hU kk kk hkk)) hlc), vectorSpectralNorm_smul_of_entriesMem S hW hT (mono0_mem S (hU kk kk hkk)) hlc,
    snorm_mono_zero_eq_gauss S hW hT hD, snorm_mono_zero_eq_gauss S hW hT (hU kk kk hkk)] at hb
  have hla_kk : la kk = S.mono 0 D * c kk := by simp [la]
  rw [hla_kk, snorm_mul_of_mem S hW hT (mono0_mem S hD) (hc kk),
    snorm_mono_zero_eq_gauss S hW hT hD] at hb
  have hDp := gauss_pos_of_mem_OP S hD hD0
  have : S.gauss D * (S.snorm (c kk) * vectorSpectralNorm S (triangularCombination S U e kk)) ≤
      S.gauss D * (C * S.gauss (U kk kk) * vectorSpectralNorm S (initialCombination S e (kk.val + 1) c)) := by
    calc _ = S.gauss D * S.snorm (c kk) * vectorSpectralNorm S (triangularCombination S U e kk) := by ring
      _ ≤ _ := hb
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hDp

end Top

section Comp

variable {S} {m Q : ℕ} {e : Fin m → Fin Q → S.Ainf} {U : Fin m → Fin m → S.PS} {n i : ℕ} {C : ℝ}

theorem spectral_snorm_zero : S.snorm 0 = 0 :=
  le_antisymm ((AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tate_snorm_le_qnorm S 0).trans
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.qnorm_zero S).le) (spectral_snorm_nonneg S 0)

def componentBoundConst (C CF : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (componentBoundConst C CF k * max 1 C) (CF * C)

theorem componentBoundConst_nonneg {C CF : ℝ} (hC : 0 ≤ C) (hCF : 0 ≤ CF) : ∀ k, 0 ≤ componentBoundConst C CF k
  | 0 => le_rfl
  | k + 1 => le_max_of_le_right (mul_nonneg hCF hC)

theorem vectorSpectralNorm_component_le (hW : W4Norm S) (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    (he : ∀ k i, e k i ∈ S.A n S.F') (hAO : almostOrthogonalUpTo S n U e i C) (hC : 0 ≤ C) {CF : ℝ}
    (hCF0 : 0 ≤ CF) (hCF : ∀ y : powerSeriesGroupRing S, isRepresentative S n y → ∀ a0 : padicRationalSpace p S.h,
        S.gauss (classComponent S a0 y) ≤ CF * S.snorm (groupRingQuotMk S y))
    (a0 : padicRationalSpace p S.h) :
    ∀ k, k ≤ i → k ≤ m → ∀ c : Fin m → powerSeriesGroupRing S, (∀ j, isRepresentative S n (c j)) →
      vectorSpectralNorm S (initialCombination S e k (fun j => S.mono 0 (classComponent S a0 (c j)))) ≤
        componentBoundConst C CF k * vectorSpectralNorm S (initialCombination S e k (fun j => groupRingQuotMk S (c j))) := by
  intro k
  induction k with
  | zero =>
    intro _ _ c _
    rw [initialCombination_zero, initialCombination_zero]
    refine (vectorSpectralNorm_le_of_forall_le S le_rfl fun j => by rw [Pi.zero_apply, spectral_snorm_zero]).trans ?_
    simp [componentBoundConst]
  | succ k ih =>
    intro hk hkm' c hc
    have hU := hAO.1
    have hUd := hAO.2.1
    have hkm : k < m := by omega
    let kk : Fin m := ⟨k, hkm⟩
    have hkk : kk.val < i := by show k < i; omega
    have hUk := hU kk kk hkk
    set u := U kk kk with hu
    let c' : Fin m → powerSeriesGroupRing S := fun j =>
      AddMonoidAlgebra.single 0 u * c j - c kk * AddMonoidAlgebra.single 0 (U j kk)
    have hc' : ∀ j, isRepresentative S n (c' j) := fun j =>
      isRepresentative_sub (isRepresentative_mul0 hUk (hc j)) (isRepresentative_mul0' (hU j kk hkk) (hc kk))
    have ih' := ih (by omega) (by omega) c' hc'
    have hmk : ∀ j, groupRingQuotMk S (c' j) =
        S.mono 0 u * groupRingQuotMk S (c j) - groupRingQuotMk S (c kk) * S.mono 0 (U j kk) := fun j => by
      simp only [c', groupRingQuotMk_sub, groupRingQuotMk_mul, groupRingQuotMk_single]
    have hpt : ∀ j, S.mono 0 (classComponent S a0 (c' j)) =
        S.mono 0 u * S.mono 0 (classComponent S a0 (c j)) -
          S.mono 0 (classComponent S a0 (c kk)) * S.mono 0 (U j kk) := fun j => by
      simp only [c', classComponent_sub, classComponent_mul0, classComponent_mul0', almostOrth_mono_sub,
        mono0_mul]
    have hW' : initialCombination S e k (fun j => groupRingQuotMk S (c' j)) =
        S.mono 0 u • initialCombination S e (k + 1) (fun j => groupRingQuotMk S (c j)) -
          groupRingQuotMk S (c kk) • triangularCombination S U e kk := by
      rw [show k + 1 = kk.val + 1 from rfl, smul_sub_top_term_eq_initialCombination]
      simp only [hmk]
      rfl
    have hP' : initialCombination S e k (fun j => S.mono 0 (classComponent S a0 (c' j))) =
        S.mono 0 u • initialCombination S e (k + 1) (fun j => S.mono 0 (classComponent S a0 (c j))) -
          S.mono 0 (classComponent S a0 (c kk)) • triangularCombination S U e kk := by
      rw [show k + 1 = kk.val + 1 from rfl, smul_sub_top_term_eq_initialCombination]
      simp only [hpt]
      rfl
    rw [hW', hP'] at ih'
    set W := initialCombination S e (k + 1) (fun j => groupRingQuotMk S (c j)) with hWdef
    set P := initialCombination S e (k + 1) (fun j => S.mono 0 (classComponent S a0 (c j))) with hPdef
    have hcA : ∀ j, groupRingQuotMk S (c j) ∈ S.A n S.F' := fun j => groupRingQuotMk_mem (hc j)
    have hpA : ∀ j, S.mono 0 (classComponent S a0 (c j)) ∈ S.A n S.F' := fun j =>
      mono0_mem S (classComponent_mem (hc j) a0)
    have hWV : entriesMem S n W := entriesMem_initialCombination e he hcA
    have hPV : entriesMem S n P := entriesMem_initialCombination e he hpA
    have hbV : entriesMem S n (triangularCombination S U e kk) := entriesMem_triangularCombination e he (fun j => hU j kk hkk)
    have htop := top_coeff_norm_le hW hT he hAO kk hkk (fun j => groupRingQuotMk S (c j)) hcA
    have hgu := gauss_pos_of_mem_OP S hUk (hUd kk hkk)
    have hu0 := mono0_mem (n := n) S hUk
    have hW'b : vectorSpectralNorm S (S.mono 0 u • W - groupRingQuotMk S (c kk) • triangularCombination S U e kk) ≤
        max 1 C * S.gauss u * vectorSpectralNorm S W := by
      refine (vectorSpectralNorm_sub_le_max S (entriesMem_smul hu0 hWV) (entriesMem_smul (hcA kk) hbV)).trans
        (max_le ?_ ?_)
      · rw [vectorSpectralNorm_smul_of_entriesMem S hW hT hu0 hWV, snorm_mono_zero_eq_gauss S hW hT hUk]
        have := mul_le_mul_of_nonneg_right (le_max_left 1 C)
          (mul_nonneg (powerSeries_gauss_nonneg S u) (vectorSpectralNorm_nonneg S W))
        linarith
      · rw [vectorSpectralNorm_smul_of_entriesMem S hW hT (hcA kk) hbV]
        refine htop.trans ?_
        have := mul_le_mul_of_nonneg_right (le_max_right 1 C)
          (mul_nonneg (powerSeries_gauss_nonneg S u) (vectorSpectralNorm_nonneg S W))
        linarith
    have hpk := hCF (c kk) (hc kk) a0
    have hK := componentBoundConst_nonneg hC hCF0 k
    have hmain : S.gauss u * vectorSpectralNorm S P ≤
        S.gauss u * (componentBoundConst C CF (k + 1) * vectorSpectralNorm S W) := by
      have e1 : S.mono 0 u • P = (S.mono 0 u • P - S.mono 0 (classComponent S a0 (c kk)) •
          triangularCombination S U e kk) + S.mono 0 (classComponent S a0 (c kk)) • triangularCombination S U e kk := by abel
      have h2 := vectorSpectralNorm_add_le_max S (entriesMem_sub (entriesMem_smul hu0 hPV) (entriesMem_smul (hpA kk) hbV))
        (entriesMem_smul (hpA kk) hbV)
      rw [← e1, vectorSpectralNorm_smul_of_entriesMem S hW hT hu0 hPV, snorm_mono_zero_eq_gauss S hW hT hUk,
        vectorSpectralNorm_smul_of_entriesMem S hW hT (hpA kk) hbV,
        snorm_mono_zero_eq_gauss S hW hT (classComponent_mem (hc kk) a0)] at h2
      refine h2.trans (max_le ?_ ?_)
      · refine ih'.trans ?_
        calc componentBoundConst C CF k * vectorSpectralNorm S (S.mono 0 u • W - groupRingQuotMk S (c kk) • triangularCombination S U e kk)
            ≤ componentBoundConst C CF k * (max 1 C * S.gauss u * vectorSpectralNorm S W) :=
              mul_le_mul_of_nonneg_left hW'b hK
          _ = S.gauss u * ((componentBoundConst C CF k * max 1 C) * vectorSpectralNorm S W) := by ring
          _ ≤ S.gauss u * (componentBoundConst C CF (k + 1) * vectorSpectralNorm S W) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (vectorSpectralNorm_nonneg S W)) (powerSeries_gauss_nonneg S u)
      · calc S.gauss (classComponent S a0 (c kk)) * vectorSpectralNorm S (triangularCombination S U e kk)
            ≤ CF * S.snorm (groupRingQuotMk S (c kk)) * vectorSpectralNorm S (triangularCombination S U e kk) :=
              mul_le_mul_of_nonneg_right hpk (vectorSpectralNorm_nonneg S _)
          _ = CF * (S.snorm (groupRingQuotMk S (c kk)) * vectorSpectralNorm S (triangularCombination S U e kk)) := by ring
          _ ≤ CF * (C * S.gauss u * vectorSpectralNorm S W) := mul_le_mul_of_nonneg_left htop hCF0
          _ = S.gauss u * ((CF * C) * vectorSpectralNorm S W) := by ring
          _ ≤ S.gauss u * (componentBoundConst C CF (k + 1) * vectorSpectralNorm S W) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (vectorSpectralNorm_nonneg S W)) (powerSeries_gauss_nonneg S u)
    exact le_of_mul_le_mul_left hmain hgu

end Comp

end

end AbsoluteGrothendieck.UniformSenBounds.Core
