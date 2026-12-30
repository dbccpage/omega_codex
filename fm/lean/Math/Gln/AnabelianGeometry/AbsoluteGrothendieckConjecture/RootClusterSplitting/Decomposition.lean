import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.RootSplitting

open Polynomial

namespace AbsoluteGrothendieck

noncomputable section

variable {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]

def isIdempotentClusterDecomposition (U e0 : B →L[K] B) (P : K[X]) (ε r : ℝ) (n : ℕ) (f : Fin n → B →L[K] B)
    (b : Fin n → K) : Prop :=
  (∀ i, IsIdempotentElem (f i)) ∧ (∀ i j, i ≠ j → f i * f j = 0) ∧ ∑ i, f i = e0 ∧
    (∀ i, ∀ T : B →L[K] B, Commute T U → Commute T e0 → Commute T (f i)) ∧
    (∀ i, b i ∈ P.roots) ∧ (∀ i, ∀ s : ℝ, r < s → hasPowerGrowthLe (subScalarContinuousLinearMap U (b i) * f i) s) ∧
    (0 < ε → ∀ i, (∃ ρ : ℝ, ρ < r ∧ ∀ s : ℝ, ρ < s → hasPowerGrowthLe (subScalarContinuousLinearMap U (b i) * f i) s) ∨
      (f i = e0 ∧ ∀ a ∈ P.roots, ‖a - b i‖ ≤ r))

theorem normRootRadius_le {ε μ : ℝ} {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hμ : 0 < μ) (hε0 : 0 ≤ ε)
    (hε : ε < μ ^ (k + l)) :
    (ε / μ ^ l) ^ ((1 : ℝ) / k) ≤ ε ^ ((1 : ℝ) / (k + l : ℕ)) ∧
      (0 < ε → (ε / μ ^ l) ^ ((1 : ℝ) / k) < ε ^ ((1 : ℝ) / (k + l : ℕ))) := by
  have hk1 : (0 : ℝ) < (1 : ℝ) / k := one_div_pos.mpr (Nat.cast_pos.mpr hk)
  have hkl1 : (0 : ℝ) < (1 : ℝ) / (k + l : ℕ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  rcases hε0.eq_or_lt with rfl | hεpos
  · refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
    rw [zero_div, Real.zero_rpow hk1.ne', Real.zero_rpow hkl1.ne']
  · have hlt : (ε / μ ^ l) ^ ((1 : ℝ) / k) < ε ^ ((1 : ℝ) / (k + l : ℕ)) := by
      set r := ε ^ ((1 : ℝ) / (k + l : ℕ)) with hr
      have hr0 : 0 < r := Real.rpow_pos_of_pos hεpos _
      have hrk : r ^ (k + l) = ε := by
        rw [hr, one_div, Real.rpow_inv_natCast_pow hεpos.le (by omega)]
      have hrμ : r < μ := by
        have h' : r ^ (k + l) < μ ^ (k + l) := by rw [hrk]; exact hε
        exact lt_of_pow_lt_pow_left₀ (k + l) hμ.le h'
      have h1 : ε / μ ^ l < r ^ k := by
        rw [← hrk, pow_add, mul_div_assoc]
        have h2 : r ^ l / μ ^ l < 1 := by
          rw [div_lt_one (pow_pos hμ l)]
          exact pow_lt_pow_left₀ hrμ hr0.le (by omega)
        calc r ^ k * (r ^ l / μ ^ l) < r ^ k * 1 := mul_lt_mul_of_pos_left h2 (pow_pos hr0 k)
          _ = r ^ k := mul_one _
      calc (ε / μ ^ l) ^ ((1 : ℝ) / k) < (r ^ k) ^ ((1 : ℝ) / k) :=
            Real.rpow_lt_rpow (div_nonneg hεpos.le (pow_pos hμ l).le) h1 hk1
        _ = r := by rw [one_div, Real.pow_rpow_inv_natCast hr0.le (by omega)]
    exact ⟨hlt.le, fun _ => hlt⟩

theorem idempotent_mul_sum_orthogonal {n : ℕ} {f : Fin n → B →L[K] B} {e0 : B →L[K] B}
    (hi : ∀ i, IsIdempotentElem (f i)) (ho : ∀ i j, i ≠ j → f i * f j = 0)
    (hs : ∑ i, f i = e0) (i : Fin n) : f i * e0 = f i ∧ e0 * f i = f i := by
  classical
  constructor
  · rw [← hs, Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => ho i j (Ne.symm hj))
      (fun h => absurd (Finset.mem_univ i) h), (hi i).eq]
  · rw [← hs, Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => ho j i hj)
      (fun h => absurd (Finset.mem_univ i) h), (hi i).eq]

theorem isIdempotentClusterDecomposition_append {U e0 e : B →L[K] B} {P : K[X]} {ε r ε₁ r₁ ε₂ r₂ : ℝ}
    (hUe0 : Commute U e0) (he : IsIdempotentElem e) (hee0 : e * e0 = e)
    (hcomm : ∀ T : B →L[K] B, Commute T U → Commute T e0 → Commute T e)
    {Q R : K[X]} (hQR : Q * R = P) (hQ0 : Q ≠ 0) (hR0 : R ≠ 0)
    (h₁ : r₁ ≤ r) (h₂ : r₂ ≤ r) (h₁' : 0 < ε → r₁ < r) (h₂' : 0 < ε → r₂ < r)
    (hε₁ : 0 < ε → 0 < ε₁) (hε₂ : 0 < ε → 0 < ε₂)
    {n₁ n₂ : ℕ} {f₁ : Fin n₁ → B →L[K] B} {b₁ : Fin n₁ → K} {f₂ : Fin n₂ → B →L[K] B}
    {b₂ : Fin n₂ → K} (hp₁ : isIdempotentClusterDecomposition U e Q ε₁ r₁ n₁ f₁ b₁)
    (hp₂ : isIdempotentClusterDecomposition U (e0 - e) R ε₂ r₂ n₂ f₂ b₂) :
    isIdempotentClusterDecomposition U e0 P ε r (n₁ + n₂) (Fin.append f₁ f₂) (Fin.append b₁ b₂) := by
  obtain ⟨i₁, o₁, s₁, c₁, t₁, g₁, w₁⟩ := hp₁
  obtain ⟨i₂, o₂, s₂, c₂, t₂, g₂, w₂⟩ := hp₂
  have he0e : e0 * e = e := (hcomm e0 hUe0.symm (Commute.refl e0)).eq.trans hee0
  have hz1 : e * (e0 - e) = 0 := by rw [mul_sub, hee0, he.eq, sub_self]
  have hz2 : (e0 - e) * e = 0 := by rw [sub_mul, he0e, he.eq, sub_self]
  have hP0 : P ≠ 0 := hQR ▸ mul_ne_zero hQ0 hR0
  have hrootsQ : ∀ a ∈ Q.roots, a ∈ P.roots := fun a ha => by
    rw [← hQR, roots_mul (hQR ▸ hP0)]; exact Multiset.mem_add.mpr (Or.inl ha)
  have hrootsR : ∀ a ∈ R.roots, a ∈ P.roots := fun a ha => by
    rw [← hQR, roots_mul (hQR ▸ hP0)]; exact Multiset.mem_add.mpr (Or.inr ha)
  have hcross : ∀ i j, f₁ i * f₂ j = 0 ∧ f₂ j * f₁ i = 0 := by
    intro i j
    obtain ⟨a1, a2⟩ := idempotent_mul_sum_orthogonal i₁ o₁ s₁ i
    obtain ⟨b1, b2⟩ := idempotent_mul_sum_orthogonal i₂ o₂ s₂ j
    constructor
    · rw [← a1, ← b2, mul_assoc, ← mul_assoc e, hz1, zero_mul, mul_zero]
    · rw [← b1, ← a2, mul_assoc, ← mul_assoc (e0 - e), hz2, zero_mul, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact i₁ i
    · rw [Fin.append_right]; exact i₂ j
  · intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left]
        exact o₁ i j fun h => hij (by rw [h])
      | right j => rw [Fin.append_left, Fin.append_right]; exact (hcross i j).1
    | right i =>
      induction j using Fin.addCases with
      | left j => rw [Fin.append_right, Fin.append_left]; exact (hcross j i).2
      | right j =>
        rw [Fin.append_right, Fin.append_right]
        exact o₂ i j fun h => hij (by rw [h])
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [s₁, s₂, add_sub_cancel]
  · intro i T hTU hTe0
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact c₁ i T hTU (hcomm T hTU hTe0)
    · rw [Fin.append_right]; exact c₂ j T hTU (hTe0.sub_right (hcomm T hTU hTe0))
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hrootsQ _ (t₁ i)
    · rw [Fin.append_right]; exact hrootsR _ (t₂ j)
  · intro i s hs
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact g₁ i s (h₁.trans_lt hs)
    · rw [Fin.append_right, Fin.append_right]; exact g₂ j s (h₂.trans_lt hs)
  · intro hε i
    left
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      rcases w₁ (hε₁ hε) i with ⟨ρ, hρ, hg⟩ | ⟨-, -⟩
      · exact ⟨ρ, hρ.trans_le h₁, hg⟩
      · exact ⟨r₁, h₁' hε, g₁ i⟩
    · rw [Fin.append_right, Fin.append_right]
      rcases w₂ (hε₂ hε) j with ⟨ρ, hρ, hg⟩ | ⟨-, -⟩
      · exact ⟨ρ, hρ.trans_le h₂, hg⟩
      · exact ⟨r₂, h₂' hε, g₂ j⟩

variable [IsUltrametricDist K] [IsAlgClosed K] [IsUltrametricDist B] [CompleteSpace B]

theorem prodXSubC_monic (S : Multiset K) : (prodXSubC S).Monic :=
  monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a

theorem prodXSubC_natDegree (S : Multiset K) : (prodXSubC S).natDegree = Multiset.card S :=
  natDegree_multiset_prod_X_sub_C_eq_card S

theorem prodXSubC_roots (S : Multiset K) : (prodXSubC S).roots = S :=
  roots_multiset_prod_X_sub_C S

theorem exists_idempotentClusterDecomposition_piece (m : ℕ) : ∀ (U e0 : B →L[K] B) (P : K[X]), ‖U‖ ≤ 1 →
    IsIdempotentElem e0 → Commute U e0 → P.Monic → P.natDegree = m → 0 < m →
    (∀ a ∈ P.roots, ‖a‖ ≤ 1) → ∀ ε : ℝ, 0 ≤ ε → hasPowerGrowthLe (aeval U P * e0) ε →
    ∃ (n : ℕ) (f : Fin n → B →L[K] B) (b : Fin n → K),
      isIdempotentClusterDecomposition U e0 P ε (ε ^ ((1 : ℝ) / m)) n f b := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro U e0 P hU he0 hUe0 hP hdeg hm hroots1 ε hε0 hgr
  classical
  obtain ⟨a1, ha1⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree hP.ne_zero, hdeg]; exact_mod_cast hm.ne')
  have ha1r : a1 ∈ P.roots := (mem_roots hP.ne_zero).mpr ha1
  obtain ⟨aj, hajr, hmax⟩ := P.roots.toFinset.exists_max_image (fun a => ‖a - a1‖)
    ⟨a1, Multiset.mem_toFinset.mpr ha1r⟩
  rw [Multiset.mem_toFinset] at hajr
  have hmax' : ∀ a ∈ P.roots, ‖a - a1‖ ≤ ‖aj - a1‖ := fun a ha =>
    hmax a (Multiset.mem_toFinset.mpr ha)
  set μ := ‖aj - a1‖ with hμ
  have hm1 : ((1 : ℝ) / m) ≠ 0 := (one_div_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  by_cases hsplit : ε < μ ^ m
  ·
    have hμ0 : 0 < μ := by
      rcases (norm_nonneg (aj - a1)).eq_or_lt with h | h
      · rw [← hμ] at h; rw [← h, zero_pow hm.ne'] at hsplit; linarith
      · exact h
    obtain ⟨e, he, hee0, hcomm, hgQ, hgR⟩ :=
      exists_idempotent_splitting_near_far_roots hU he0 hUe0 hP hε0 hgr ha1r hajr hmax' (by rw [hdeg]; exact hsplit)
    set Q := prodXSubC (nearRoots P a1 μ) with hQ
    set R := prodXSubC (farRoots P a1 μ) with hR
    set k := Multiset.card (nearRoots P a1 μ) with hk
    set l := Multiset.card (farRoots P a1 μ) with hl
    have hQR : Q * R = P := prod_near_far hP a1 μ
    have hQm : Q.Monic := prodXSubC_monic _
    have hRm : R.Monic := prodXSubC_monic _
    have hQd : Q.natDegree = k := prodXSubC_natDegree _
    have hRd : R.natDegree = l := prodXSubC_natDegree _
    have hkl : k + l = m := by
      rw [← hQd, ← hRd, ← natDegree_mul hQm.ne_zero hRm.ne_zero, hQR, hdeg]
    have hk0 : 0 < k := Multiset.card_pos_iff_exists_mem.mpr
      ⟨a1, Multiset.mem_filter.mpr ⟨ha1r, by simpa using hμ0⟩⟩
    have hl0 : 0 < l := Multiset.card_pos_iff_exists_mem.mpr
      ⟨aj, Multiset.mem_filter.mpr ⟨hajr, le_rfl⟩⟩
    have hUe : Commute U e := hcomm U (Commute.refl U) hUe0
    have he0e : Commute e0 e := hcomm e0 hUe0.symm (Commute.refl e0)
    have he' : IsIdempotentElem (e0 - e) := by
      unfold IsIdempotentElem
      rw [sub_mul, mul_sub, mul_sub, he0.eq, he0e.eq, hee0, he.eq]; abel
    have hrQ : ∀ a ∈ Q.roots, ‖a‖ ≤ 1 := fun a ha => by
      rw [hQ, prodXSubC_roots] at ha
      exact hroots1 a (Multiset.mem_of_mem_filter ha)
    have hrR : ∀ a ∈ R.roots, ‖a‖ ≤ 1 := fun a ha => by
      rw [hR, prodXSubC_roots] at ha
      exact hroots1 a (Multiset.mem_of_mem_filter ha)
    have hε1 : 0 ≤ ε / μ ^ l := div_nonneg hε0 (pow_pos hμ0 l).le
    have hε2 : 0 ≤ ε / μ ^ k := div_nonneg hε0 (pow_pos hμ0 k).le
    obtain ⟨n₁, f₁, b₁, hp₁⟩ := ih k (by omega) U e Q hU he hUe hQm hQd hk0 hrQ _ hε1 hgQ
    obtain ⟨n₂, f₂, b₂, hp₂⟩ := ih l (by omega) U (e0 - e) R hU he' (hUe0.sub_right hUe) hRm
      hRd hl0 hrR _ hε2 hgR
    have hsplit' : ε < μ ^ (k + l) := by rw [hkl]; exact hsplit
    have hsplit'' : ε < μ ^ (l + k) := by rw [add_comm, hkl]; exact hsplit
    obtain ⟨r1a, r1b⟩ := normRootRadius_le hk0 hl0 hμ0 hε0 hsplit'
    obtain ⟨r2a, r2b⟩ := normRootRadius_le hl0 hk0 hμ0 hε0 hsplit''
    have hmk : ((m : ℕ) : ℝ) = ((k + l : ℕ) : ℝ) := by rw [hkl]
    have hml : ((m : ℕ) : ℝ) = ((l + k : ℕ) : ℝ) := by rw [add_comm, hkl]
    refine ⟨n₁ + n₂, Fin.append f₁ f₂, Fin.append b₁ b₂,
      isIdempotentClusterDecomposition_append hUe0 he hee0 hcomm hQR hQm.ne_zero hRm.ne_zero ?_ ?_ ?_ ?_
        (fun h => div_pos h (pow_pos hμ0 l)) (fun h => div_pos h (pow_pos hμ0 k)) hp₁ hp₂⟩
    · rw [hmk]; exact r1a
    · rw [hml]; exact r2a
    · intro h; rw [hmk]; exact r1b h
    · intro h; rw [hml]; exact r2b h
  ·
    push Not at hsplit
    have hμ0 : 0 ≤ μ := norm_nonneg _
    have hrad0 : 0 ≤ ε ^ ((1 : ℝ) / m) := Real.rpow_nonneg hε0 _
    have hμr : μ ≤ ε ^ ((1 : ℝ) / m) := by
      have : μ = (μ ^ m) ^ ((1 : ℝ) / m) := by
        rw [one_div, Real.pow_rpow_inv_natCast hμ0 hm.ne']
      rw [this]
      exact Real.rpow_le_rpow (pow_nonneg hμ0 m) hsplit (one_div_pos.mpr (Nat.cast_pos.mpr hm)).le
    have hradm : (ε ^ ((1 : ℝ) / m)) ^ m = ε := by
      rw [one_div, Real.rpow_inv_natCast_pow hε0 hm.ne']
    refine ⟨1, fun _ => e0, fun _ => a1, fun _ => he0, fun i j hij => absurd (Subsingleton.elim i j) hij,
      by simp, fun _ T _ h => h, fun _ => ha1r, ?_, ?_⟩
    · intro _ s hs
      have hs0 : 0 < s := hrad0.trans_lt hs
      have hεs : ε < s ^ P.natDegree := by
        rw [hdeg, ← hradm]; exact pow_lt_pow_left₀ hs hrad0 hm.ne'
      exact powerGrowth_sub_of_one_cluster he0 hUe0 hP (by rw [hdeg]; exact hm) a1 hmax' hs0 (hμr.trans hs.le) hε0 hεs hgr
    · intro _ _
      right
      exact ⟨rfl, fun a ha => (hmax' a ha).trans hμr⟩

end

end AbsoluteGrothendieck
