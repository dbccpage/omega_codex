import Mathlib

open Matrix MeasureTheory Metric
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Gauss

section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {r : ℕ}

theorem det_le_prod {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (c : ι → ℝ) (h : ∀ i j, ‖M i j‖ ≤ c j) : ‖M.det‖ ≤ ∏ j, c j := by
  rw [det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Finset.prod_nonneg fun j _ => (norm_nonneg _).trans (h j j)) fun σ _ => ?_
  have : ‖((Equiv.Perm.sign σ : ℤ) : K)‖ = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  rw [norm_mul, this, one_mul, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h _ _

theorem det_le (A : Matrix (Fin r) (Fin r) K) (y b : Fin r → K) {T : ℝ} (hT : 1 ≤ T) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hy : ‖y‖ ≤ T) (hb : ‖b‖ ≤ 1) :
    ‖(A + vecMulVec y b).det‖ ≤ T := by
  have e : A + vecMulVec y b = A - replicateCol Unit y * replicateRow Unit (-b) := by
    ext i j; simp [mul_apply, vecMulVec_apply]
  rw [e, ← det_fromBlocks_one₁₁]
  refine (det_le_prod _ (Sum.elim (fun _ => T) fun _ => 1) ?_).trans_eq (by simp)
  rintro (i | i) (j | j)
  · simpa using hT
  · simpa using (norm_le_pi_norm b j).trans hb
  · simpa using (norm_le_pi_norm y i).trans hy
  · simpa using hA i j

theorem dot_le (x y : Fin r → K) : ‖x ⬝ᵥ y‖ ≤ ‖x‖ * ‖y‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by
    rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)

theorem vecMul_le (b : Fin r → K) {A : Matrix (Fin r) (Fin r) K} (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖b ᵥ* A‖ ≤ ‖b‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => (dot_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => hA i j))
end

theorem reps (V : Type) [NormedAddCommGroup V] [IsUltrametricDist V] [ProperSpace V] {ρ : ℝ} (h0 : 0 < ρ) : ∃ (Γ : Type) (_ : Fintype Γ) (p : Γ → V),
    (∀ a, ‖p a‖ ≤ 1) ∧ (∀ a b, ‖p a - p b‖ ≤ ρ → a = b) ∧ (∀ x, ‖x‖ ≤ 1 → ∃ a, ‖x - p a‖ ≤ ρ) ∧
    ∀ u, ‖u‖ ≤ 1 → ∃ σ : Γ ≃ Γ, ∀ a, ‖p (σ a) - (p a + u)‖ ≤ ρ := by
  let O : AddSubgroup V := IsUltrametricDist.closedBall_openAddSubgroup V one_pos
  let P : AddSubgroup V := IsUltrametricDist.closedBall_openAddSubgroup V h0
  have mO (x) : x ∈ O ↔ ‖x‖ ≤ 1 := mem_closedBall_zero_iff
  have mP (x) : x ∈ P ↔ ‖x‖ ≤ ρ := mem_closedBall_zero_iff
  have : CompactSpace O := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : V) 1)
  have : Finite (O ⧸ P.addSubgroupOf O) := AddSubgroup.quotient_finite_of_isOpen _
    ((IsUltrametricDist.closedBall_openAddSubgroup V h0).isOpen.preimage continuous_subtype_val)
  have k (x y : O) : (x : O ⧸ P.addSubgroupOf O) = y ↔ ‖x.1 - y.1‖ ≤ ρ := by
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, mP]; rfl
  refine ⟨O ⧸ P.addSubgroupOf O, .ofFinite _, fun a => a.out.1, fun a => (mO _).1 a.out.2, fun a b h => ?_, fun x hx => ?_, fun u hu => ?_⟩
  · simpa using (k _ _).2 h
  · exact ⟨(⟨x, (mO _).2 hx⟩ : O), (k ⟨x, (mO _).2 hx⟩ _).1 (by simp)⟩
  · exact ⟨Equiv.addRight ((⟨u, (mO _).2 hu⟩ : O) : O ⧸ P.addSubgroupOf O), fun a => (k _ (a.out + ⟨u, (mO _).2 hu⟩)).1 (by simp)⟩

theorem card_le {V Γ : Type} [NormedAddCommGroup V] [IsUltrametricDist V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddLeftInvariant]
    [Fintype Γ] {p : Γ → V} {ρ : ℝ} (h1 : ρ ≤ 1) (le : ∀ a, ‖p a‖ ≤ 1) (sep : ∀ a b, ‖p a - p b‖ ≤ ρ → a = b) :
    Fintype.card Γ * μ (closedBall 0 ρ) ≤ μ (closedBall 0 1) := by
  have e (a) : μ (closedBall (p a) ρ) = μ (closedBall 0 ρ) := by
    rw [← measure_preimage_add μ (p a)]; simp
  have := measure_iUnion (μ := μ) (f := fun a => closedBall (p a) ρ) (fun a b ne => Set.disjoint_left.2 fun x ha hb => ne (sep a b (by
    rw [← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ x _).trans (max_le (mem_closedBall'.1 ha) hb)))) fun _ => measurableSet_closedBall
  simp only [e, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rw [← this]
  refine measure_mono (Set.iUnion_subset fun a x hx => ?_)
  exact (IsUltrametricDist.dist_triangle_max _ (p a) _).trans (max_le (hx.trans h1) (by simpa using le a))

theorem parseval {Γ H : Type} [Fintype Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (w : Γ → Γ → ℂ)
    (o : ∀ b b', ∑ a, conj (w a b) * w a b' = if b = b' then (Fintype.card Γ : ℂ)⁻¹ else 0) (x : Γ → H) {M : ℝ} (M0 : 0 ≤ M) (h : ∀ b, ‖x b‖ ≤ M) :
    ∑ a, ‖∑ b, w a b • x b‖ ≤ √(Fintype.card Γ) * M := by
  have e : ∑ a, inner ℂ (∑ b, w a b • x b) (∑ b, w a b • x b) = ∑ b, (Fintype.card Γ : ℂ)⁻¹ * inner ℂ (x b) (x b) := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, mul_comm (w _ b), o]
    simp
  simp only [inner_self_eq_norm_sq_to_K] at e
  have e' : ∑ a, ‖∑ b, w a b • x b‖ ^ 2 = ∑ b, (Fintype.card Γ : ℝ)⁻¹ * ‖x b‖ ^ 2 := by
    apply Complex.ofReal_injective; push_cast; exact e
  have l : ∑ b, (Fintype.card Γ : ℝ)⁻¹ * ‖x b‖ ^ 2 ≤ M ^ 2 := by
    calc _ ≤ ∑ _b : Γ, (Fintype.card Γ : ℝ)⁻¹ * M ^ 2 := Finset.sum_le_sum fun b _ => by have := h b; gcongr
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_of_le_one_left (by positivity) mul_inv_le_one
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), e', Finset.card_univ]
  gcongr

theorem fourier {K : Type} [NormedField K] [IsUltrametricDist K] [ProperSpace K] (r : ℕ) (ψ : AddChar K ℂ) (n1 : ∀ x, ‖ψ x‖ = 1)
    (sd : ∀ x, (∀ u, ‖u‖ ≤ 1 → ψ (u * x) = 1) ↔ ‖x‖ ≤ 1) {t : K} (t0 : t ≠ 0) : ∃ (Γ : Type) (_ : Fintype Γ) (p : Γ → Fin r → K) (w : Γ → Γ → ℂ),
    (∀ a, ‖p a‖ ≤ 1) ∧ (∀ a b, ‖p a - p b‖ ≤ ‖t‖⁻¹ → a = b) ∧
    (∀ x, ‖x‖ ≤ 1 → ∃ b₀, ‖x - p b₀‖ ≤ ‖t‖⁻¹ ∧ ∀ b, ∑ a, ψ (x ⬝ᵥ t • p a) * w a b = if b = b₀ then 1 else 0) ∧
    ∀ b b', ∑ a, conj (w a b) * w a b' = if b = b' then (Fintype.card Γ : ℂ)⁻¹ else 0 := by
  have tp := norm_pos_iff.2 t0
  obtain ⟨Γ, _, p, le, sep, sur, sh⟩ := reps (Fin r → K) (inv_pos.2 tp)
  have one (x : K) (h : ‖x‖ ≤ 1) : ψ x = 1 := by simpa using (sd x).2 h 1 (by simp)
  have tri (d u : Fin r → K) (h : ‖d‖ * ‖u‖ ≤ ‖t‖⁻¹) : ψ (d ⬝ᵥ t • u) = 1 := one _ <| (dot_le _ _).trans <| by
    rw [norm_smul, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h tp.le).trans_eq (mul_inv_cancel₀ tp.ne')
  have orth (d : Fin r → K) (hd : ‖d‖ ≤ 1) : ∑ a, ψ (d ⬝ᵥ t • p a) = if ‖d‖ ≤ ‖t‖⁻¹ then (Fintype.card Γ : ℂ) else 0 := by
    split_ifs with h
    · rw [Finset.sum_congr rfl fun a _ => tri d _ ((mul_le_of_le_one_right (norm_nonneg _) (le a)).trans h)]; simp
    rw [pi_norm_le_iff_of_nonneg (inv_pos.2 tp).le] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have : ¬‖t * d i‖ ≤ 1 := by rw [norm_mul, not_le, ← inv_lt_iff_one_lt_mul₀' tp]; exact hi
    rw [← sd] at this
    push Not at this
    obtain ⟨u, hu, ne⟩ := this
    obtain ⟨σ, hσ⟩ := sh (Pi.single i u) (by simpa [Pi.norm_single] using hu)
    have e : ∑ a, ψ (d ⬝ᵥ t • p a) = ψ (u * (t * d i)) * ∑ a, ψ (d ⬝ᵥ t • p a) := by
      rw [← σ.sum_comp, Finset.mul_sum, σ.sum_comp fun a => ψ (u * (t * d i)) * ψ (d ⬝ᵥ t • p a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_one (_ * _), ← tri d _ ((mul_le_of_le_one_left (norm_nonneg _) hd).trans (hσ a)), ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      simp only [dotProduct_smul, dotProduct_sub, dotProduct_add, dotProduct_single, smul_eq_mul]
      ring
    by_contra c
    exact ne ((mul_eq_right₀ c).1 e.symm)
  have ult (x y : Fin r → K) {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x - y‖ ≤ c := by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by simpa using hy))
  obtain ⟨a₀, -⟩ := sur 0 (by simp)
  have c0 : (Fintype.card Γ : ℂ) ≠ 0 := by
    have : Nonempty Γ := ⟨a₀⟩
    exact_mod_cast Fintype.card_ne_zero
  have inv (x) (hx : ‖x‖ ≤ 1) (b₀) (h : ‖x - p b₀‖ ≤ ‖t‖⁻¹) (b) :
      ∑ a, ψ (x ⬝ᵥ t • p a) * ((Fintype.card Γ : ℂ)⁻¹ * ψ (-(p b ⬝ᵥ t • p a))) = if b = b₀ then 1 else 0 := by
    simp only [mul_left_comm (ψ _), ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_dotProduct, ← Finset.mul_sum]
    have : ‖x - p b‖ ≤ ‖t‖⁻¹ ↔ b = b₀ := ⟨fun h' => sep _ _ (by simpa using ult _ _ h h'), fun e => e ▸ h⟩
    rw [orth _ (ult _ _ hx (le b))]
    simp only [this]
    split_ifs
    exacts [inv_mul_cancel₀ c0, mul_zero _]
  refine ⟨Γ, _, p, fun a b => (Fintype.card Γ : ℂ)⁻¹ * ψ (-(p b ⬝ᵥ t • p a)), le, sep, fun x hx => (sur x hx).imp fun b₀ h => ⟨h, inv x hx b₀ h⟩, fun b b' => ?_⟩
  have cj (z : K) : conj (ψ (-z)) = ψ z := by
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (n1 z), Complex.conj_conj]
  simp only [map_mul, cj, map_inv₀, Complex.conj_natCast, mul_assoc, ← Finset.mul_sum]
  rw [inv _ (le b) b (by simp)]
  simp [eq_comm]

theorem coef_zero {N : ℕ} {a : ℕ → ℂ} {S : Set ℂ} (hS : S.Infinite) (h : ∀ X ∈ S, ∑ j ∈ Finset.range N, X ^ j * a j = 0) : ∀ j < N, a j = 0 := by
  have : ∑ j ∈ Finset.range N, Polynomial.monomial j (a j) = 0 := Polynomial.eq_zero_of_infinite_isRoot _ (hS.mono fun X hX => by
    simpa [Polynomial.eval_finsetSum, mul_comm] using h X hX)
  intro j hj
  simpa [Polynomial.coeff_monomial, hj] using congrArg (Polynomial.coeff · j) this

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Gauss
