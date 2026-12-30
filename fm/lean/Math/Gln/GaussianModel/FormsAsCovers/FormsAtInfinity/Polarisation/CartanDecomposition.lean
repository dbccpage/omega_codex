import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Minors
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.BasicSymbols
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.RightTranslations

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Newton (rightAt size dom βC)
open Matrix
open scoped MatrixGroups

variable {n : ℕ} {x : Point n} {H l B R : ℝ} {g γ : Matrix (Fin n) (Fin n) ℂ}

theorem MinorsLE.mono (h : MinorsLE g B) (l : B ≤ R) : MinorsLE g R := ⟨fun _ _ => (h.1 ..).trans l, fun _ _ _ _ => (h.2 ..).trans l⟩

theorem MinorsLE.transpose (h : MinorsLE g B) : MinorsLE gᵀ B := ⟨fun _ _ => h.1 .., fun i j k m => by simpa [mul_comm] using h.2 k m i j⟩

theorem MinorsLE.mul (h : MinorsLE g B) (le : ∀ i k, ‖γ i k‖ ≤ R) (B0 : 0 ≤ B) (one : 1 ≤ n * R) : MinorsLE (g * γ) ((n * R) ^ 2 * B) := by
  refine ⟨fun i k => (norm_mul_entry h.1 le i k).trans (by grw [← le_self_pow₀ one two_ne_zero]; linarith), fun i j k m =>
    le_of_eq_of_le (congrArg norm ?_) (norm_comb_le (h := γᵀ) (fun _ _ => le ..) le (k, m) fun b => h.2 i j b.1 b.2)⟩
  rw [mul_comm ((g * γ) i m)]
  simp only [mul_apply, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Fintype.sum_prod_type, transpose_apply]; congr! 2; ring

theorem minors_of_rank {u v : Vec n} (l1 : 1 ≤ l) (B1 : 1 ≤ B) (a : ∀ i k, ‖u i * v k‖ ≤ B) (b : ∀ i k, ‖g i k - l * (u i * v k)‖ ≤ B) : MinorsLE g (6 * B ^ 2 * l) := by
  have a (i k) : ‖l * (u i * v k)‖ ≤ l * B := norm_mul_le_of_le (by simp [abs_of_pos (one_pos.trans_le l1)]) (a i k)
  have c (i k) : ‖g i k‖ ≤ 2 * (l * B) := by grw [norm_le_insert' _ (l * (u i * v k)), a, b]; nlinarith
  refine ⟨fun i k => (c i k).trans (by grw [← le_self_pow₀ B1 two_ne_zero]; nlinarith), fun i j k m => ?_⟩
  exact le_of_eq_of_le (congrArg norm (by ring)) ((norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le (b i k) (c j m)) (norm_mul_le_of_le (a i k) (b j m)))
    (norm_add_le_of_le (norm_mul_le_of_le (b i m) (c j k)) (norm_mul_le_of_le (a i m) (b j k)))).trans_eq (by ring))

theorem size_parts (h : size x ≤ H) : ‖x.2.1‖ ≤ H ∧ ‖x.2.1‖⁻¹ ≤ H ∧ ‖detAt x‖ ≤ H ∧ ‖detAt x‖⁻¹ ≤ H ∧ ‖yAt x‖ ≤ H := by
  have a := norm_nonneg x.2.1; have b := norm_nonneg (detAt x); have := norm_nonneg (yAt x); have := inv_nonneg.2 a; have := inv_nonneg.2 b
  unfold size at h; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem natural_iff (l0 : 0 < l) : Tail.Natural H l x ↔ x ∈ dom n ∧ size x ≤ H ∧ MinorsLE (of x.1) (H * l) ∧ MinorsLE (of x.1)⁻¹ (H * l) ∧
    (∀ k, l * ‖((of x.1)⁻¹ *ᵥ x.2.1) k‖ ≤ H) ∧ (∀ k, ‖x.2.2 k‖ ≤ H * l) ∧ l ^ 2 ≤ H * (1 + ‖x.2.2 ᵥ* (of x.1)⁻¹‖) := by
  have d (z : ℂ) : ‖z / l‖ ≤ H ↔ ‖z‖ ≤ H * l := by simp [abs_of_pos l0, div_le_iff₀ l0]
  have m (z : ℂ) : ‖l * z‖ = l * ‖z‖ := by simp [l0.le]
  have e (s) : Tail.mat s x = fun i k => (bif s then (of x.1)⁻¹ᵀ else of x.1) i k := by ext; cases s <;> simp [Tail.mat]
  refine ⟨fun h => ?_, fun ⟨a, b, g, inv, π, α, far⟩ => ⟨a, b, ?_, by simpa only [Newton.βC_apply] using far⟩⟩
  · have two (s) : MinorsLE (bif s then (of x.1)⁻¹ᵀ else of x.1) (H * l) :=
      ⟨fun i k => by simpa only [Tail.atom, d, e] using h.atom (.entry s i k), fun i j k m => by simpa only [Tail.atom, d, e] using h.atom (.minor s i j k m)⟩
    exact ⟨h.mem, h.size, two false, (two true).transpose, fun k => by simpa only [Tail.atom, m, Newton.invEntryCoef_apply] using! h.atom (.pi k), fun k => (d _).1 (h.atom (.alpha k)),
      by simpa only [Newton.βC_apply] using h.far⟩
  rintro (⟨_ | _⟩ | ⟨_ | _⟩ | _ | _ | _) <;> simp only [Tail.atom, d, m, e, Newton.invEntryCoef_apply]
  exacts [g.1 .., inv.1 .., g.2 .., inv.transpose.2 .., π _, α _, (norm_le_pi_norm ..).trans (size_parts b).1]

theorem rightAt_eq (γ : SL(n, ℂ)) (x : Point n) : rightAt γ x = move 1 γ.1 x := by simp only [move, one_mul, one_mulVec]; rfl

variable [NeZero n]

variable (n) in
theorem exists_cartan (M : ℝ) : ∃ H, ∀ x ∈ dom n, size x ≤ M → ∃ l ≥ 1, ∃ y γ, Tail.Natural H l y ∧ rightAt γ y = x := by
  obtain ⟨B, B1, MB⟩ : ∃ B ≥ 1, M ≤ B := ⟨_, le_max_left 1 M, le_max_right ..⟩
  have B2 : B ≤ B ^ 2 := le_self_pow₀ B1 two_ne_zero
  have B3 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ B1 (by simp)
  refine ⟨150 * B ^ 3, fun x hx s => ?_⟩
  obtain ⟨p₁, p₂, d₁, d₂, hy⟩ := size_parts (s.trans MB)
  obtain ⟨c, root⟩ := IsAlgClosed.exists_pow_nat_eq (detAt x) (NeZero.pos n)
  have c0 : c ≠ 0 := ne_zero_pow (NeZero.ne n) (root ▸ hx.2)
  have le {r : ℝ} (h : r ^ n ≤ B) : r ≤ B := le_of_pow_le_pow_left₀ (NeZero.ne n) (by linarith) (h.trans (le_self_pow₀ B1 (NeZero.ne n)))
  have c₁ : ‖c‖ ≤ B := le (by rwa [← norm_pow, root]); have c₂ : ‖c⁻¹‖ ≤ B := le (by rwa [← norm_pow, inv_pow, root, norm_inv])
  obtain ⟨i, top⟩ := exists_norm_eq x.2.1
  have p0 := norm_pos_iff.2 hx.1
  obtain ⟨τ, τp, nτ⟩ : ∃ τ, τ ⬝ᵥ x.2.1 = 1 ∧ ‖τ‖ = ‖x.2.1‖⁻¹ := ⟨Pi.single i (x.2.1 i)⁻¹, by simp [norm_pos_iff.1 (top ▸ p0)], by simp [Pi.norm_single, top]⟩
  have bE (i k) : ‖x.2.1 i * τ k‖ ≤ 1 := (norm_mul_le_of_le (norm_le_pi_norm ..) (norm_le_pi_norm ..)).trans_eq (by rw [nτ, mul_inv_cancel₀ p0.ne'])
  obtain ⟨β, eβ, βp⟩ : ∃ β, x.2.2 ᵥ* (of x.1)⁻¹ = β + yAt x • τ ∧ β ⬝ᵥ x.2.1 = 0 := ⟨_, (sub_add_cancel ..).symm, by simp [yAt_eq_inv', τp]⟩
  have yτ : ‖yAt x • τ‖ ≤ B ^ 2 := by grw [norm_smul, nτ, hy, p₂, sq]
  obtain ⟨l, l1, ν, τν, bF, βν, βl, lβ⟩ : ∃ l ≥ (1 : ℝ), ∃ ν, τ ⬝ᵥ ν = 0 ∧ (∀ i k, ‖ν i * β k‖ ≤ 2) ∧ (l = 1 ∨ β ⬝ᵥ ν = 1) ∧ ‖β‖ ≤ l ^ 2 ∧ l ^ 2 ≤ 1 + ‖β‖ := by
    obtain small | big := le_total ‖β‖ 1
    · exact ⟨1, le_rfl, 0, by simpa⟩
    obtain ⟨j, top⟩ := exists_norm_eq β
    refine ⟨√‖β‖, Real.one_le_sqrt.2 big, (β j)⁻¹ • (Pi.single j 1 - τ j • x.2.1), by simp [τp], fun i k => ?_,
      .inr (by simp [βp, norm_pos_iff.1 (top ▸ one_pos.trans_le big)]), by simp, by simp⟩
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_comm (τ j)]
    grw [norm_mul, norm_mul, norm_sub_le, bE, norm_le_pi_norm (Pi.single j _), Pi.norm_single, norm_le_pi_norm β k, norm_inv, top]; field_simp; norm_num
  have l0 : (l : ℂ) ≠ 0 := by simpa using (one_pos.trans_le l1).ne'
  have nl : ‖(l : ℂ)‖ = l := by simp; linarith
  let A (s : ℂ) := 1 + vecMulVec ((s - 1) • x.2.1) τ + vecMulVec ((s⁻¹ - 1) • ν) β
  have inv : (c • A l)⁻¹ = c⁻¹ • A (l : ℂ)⁻¹ := inv_eq_left_inv <| by
    rw [smul_mul_smul, inv_mul_cancel₀ c0, one_smul]
    obtain rfl | βν := βν
    · simp [A]
    simp only [A, mul_add, add_mul, one_mul, mul_one, vecMulVec_mul_vecMulVec, dotProduct_smul, τp, βp, τν, βν]
    ext; simp [vecMulVec_apply]; field_simp; ring
  have det : (c • A l).det = detAt x := by
    rw [det_smul, Fintype.card_fin, root, show A l = (1 + vecMulVec (((l : ℂ) - 1) • x.2.1) τ) * (1 + vecMulVec (((l : ℂ)⁻¹ - 1) • ν) β) by
      simp only [A, mul_add, add_mul, one_mul, mul_one, vecMulVec_mul_vecMulVec, dotProduct_smul, τν]; simp, det_mul]
    simp only [vecMulVec_eq _root_.Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, τp]
    obtain e | e := βν <;> simp [e, l0]
  have u : IsUnit (c • A l).det := det ▸ hx.2.isUnit
  let y : Point n := (of.symm (c • A l), x.2.1, (β + yAt x • τ) ᵥ* (c • A l))
  have eg : of y.1 = c • A l := rfl
  have ey : y.2.2 ᵥ* (of y.1)⁻¹ = β + yAt x • τ := by rw [eg, vecMul_vecMul, mul_nonsing_inv _ u, vecMul_one]
  have minors {c : ℂ} {u v a b : Vec n} (hc : ‖c‖ ≤ B) (p : ∀ i k, ‖u i * v k‖ ≤ 2) (q : ∀ i k, ‖a i * b k‖ ≤ 2) :
      MinorsLE (c • (1 + vecMulVec (((l : ℂ) - 1) • u) v + vecMulVec (((l : ℂ)⁻¹ - 1) • a) b)) (150 * B ^ 3 * l) := by
    refine (minors_of_rank (u := c • u) (v := v) (B := B * 5) l1 (by linarith) (fun i k => ?_) fun i k => ?_).mono (by gcongr ?_ * _; linarith)
    · rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; exact norm_mul_le_of_le hc ((p i k).trans (by norm_num))
    have a : ‖(1 : Matrix (Fin n) (Fin n) ℂ) i k‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
    have b : ‖(l : ℂ)⁻¹ - 1‖ ≤ 1 := by
      norm_cast; exact abs_sub_le_of_nonneg_of_le (by positivity) (inv_le_one_of_one_le₀ l1) zero_le_one le_rfl
    exact le_of_eq_of_le (congrArg norm (by simp [vecMulVec_apply]; ring))
      (norm_mul_le_of_le hc ((norm_add_le_of_le (norm_sub_le_of_le a (p i k)) (norm_mul_le_of_le b (q i k))).trans (by norm_num)))
  have bE (i k) := (bE i k).trans one_le_two
  refine ⟨l, l1, y, ⟨(c • A l)⁻¹ * of x.1, by rw [det_mul, det_nonsing_inv, det]; exact Ring.inverse_mul_cancel _ hx.2.isUnit⟩,
    (natural_iff (by linarith)).2 ⟨⟨hx.1, u.ne_zero⟩, le_of_eq_of_le ?_ (s.trans (by linarith)), minors c₁ bE bF, ?_, fun k => ?_, fun k => ?_, ?_⟩, ?_⟩
  · rw [size, ← yAt_eq_inv' y, ey, ← eβ, detAt, eg, det]; simp only [y, yAt_eq_inv']; rfl
  · rw [eg, inv]; simpa only [A, inv_inv, add_right_comm] using minors c₂ bF bE
  · rw [eg, inv, show ((c⁻¹ • A (l : ℂ)⁻¹) *ᵥ y.2.1) k = c⁻¹ * x.2.1 k / l by simp [A, y, smul_mulVec, add_mulVec, vecMulVec_mulVec, τp, βp]; ring, norm_div, nl,
      mul_div_cancel₀ _ (by linarith)]
    exact (norm_mul_le_of_le c₂ ((norm_le_pi_norm ..).trans p₁)).trans (by linarith)
  · rw [show y.2.2 k = c * (β k / l + l * (yAt x • τ) k) by
      obtain e | e := βν <;> simp [A, y, vecMul_smul, vecMul_add, vecMul_vecMulVec, τp, βp, τν, e] <;> ring]
    grw [norm_mul, c₁, norm_add_le, norm_mul, norm_div, nl, norm_le_pi_norm β, βl, norm_le_pi_norm (_ • τ), yτ]; field_simp; nlinarith
  · grw [ey, lβ, norm_le_add_norm_add β (yAt x • τ), yτ]; nlinarith [norm_nonneg (β + yAt x • τ)]
  refine (rightAt_eq _ _).trans (show move 1 ((c • A l)⁻¹ * of x.1) y = x from ?_)
  rw [move, eg]
  simp only [one_mul, mul_nonsing_inv_cancel_left _ _ u, y, vecMul_vecMul, ← eβ, mul_assoc, nonsing_inv_mul (of x.1) hx.2.isUnit, vecMul_one, one_mulVec]; rfl

variable (n) in
theorem exists_distant (H M : ℝ) : ∃ C : ℕ, ∀ R ≥ 2, ∀ l ≥ 1, ∀ (x : Point n) (γ : SL(n, ℂ)), Tail.Natural H l x → 1 ≤ M * ‖x.2.2 ᵥ* (of x.1)⁻¹‖ →
    (∀ i k, ‖γ.1 i k‖ ≤ R) → (∀ i k, ‖γ.1⁻¹ i k‖ ≤ R) → R ≤ R ^ C ∧ H ≤ R ^ C ∧ Distant (R ^ C) l (rescale l (l : ℂ)⁻¹ (rightAt γ x)) := by
  obtain ⟨C, h₁, h₂, h₃⟩ := ((convex_divisor_aux_of_bounded fun R => (n * R) ^ 2 * H).and ((convex_divisor_aux_of_bounded fun _ => H * (M + 1)).and (convex_divisor_aux_of_bounded fun R => R))).exists
  refine ⟨C, fun R R2 l l1 x γ nat far a b => ?_⟩
  have l0 : 0 < l := by linarith
  have nl : ‖(l : ℂ)‖ = l := by simp [l0.le]
  obtain ⟨hx, s, g, inv, π, α, β⟩ := (natural_iff l0).1 nat
  obtain ⟨p₁, p₂, -, -, hy⟩ := size_parts s
  have H0 := (norm_nonneg _).trans p₁
  have one : 1 ≤ n * R := one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.one_le) (by linarith)
  have b₂ := h₁ R R2
  have b₁ : n * R * H ≤ R ^ C := le_trans (by gcongr; exact le_self_pow₀ one two_ne_zero) b₂
  have b₀ := (le_mul_of_one_le_left H0 one).trans b₁
  have pi {v : Vec n} {B} (h : ∀ k, ‖v k‖ ≤ B) : ‖v‖ ≤ B := (pi_norm_le_iff_of_nonempty _).2 h
  have eg : of (rescale l (l : ℂ)⁻¹ (rightAt γ x)).1 = of x.1 * γ.1 := rfl
  have ep : (rescale l (l : ℂ)⁻¹ (rightAt γ x)).2.1 = (l : ℂ) • x.2.1 := rfl
  have eα : (rescale l (l : ℂ)⁻¹ (rightAt γ x)).2.2 = (l : ℂ)⁻¹ • x.2.2 ᵥ* γ.1 := rfl
  generalize rescale _ _ _ = y at *
  have eβ : y.2.2 ᵥ* (of y.1)⁻¹ = (l : ℂ)⁻¹ • x.2.2 ᵥ* (of x.1)⁻¹ := by
    rw [eα, eg, Matrix.mul_inv_rev, smul_vecMul, vecMul_vecMul, mul_nonsing_inv_cancel_left _ _ (by simp)]
  refine ⟨h₃ R R2, b₀, l1, by simpa [detAt, eg] using hx.2, ?_, eg ▸ (g.mul a (by positivity) one).mono (by grw [← mul_assoc, b₂]), ?_,
    by grw [ep, norm_smul, nl, p₁, b₀, mul_comm], ?_, ?_, pi fun k => ?_, ?_⟩
  · rw [← yAt_eq_inv', eβ, ep, smul_dotProduct, dotProduct_smul, inv_smul_smul₀ (by simpa using l0.ne'), yAt_eq_inv']; exact hy.trans b₀
  · simpa [eg, Matrix.mul_inv_rev] using (inv.transpose.mul (γ := γ.1⁻¹ᵀ) (fun _ _ => b ..) (by positivity) one).transpose.mono (R := R ^ C * l) (by grw [← mul_assoc, b₂])
  · grw [ep, norm_smul, nl, ← b₀, ← p₂, mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx.1), mul_one]
  · rw [eα, norm_smul, norm_inv, nl, inv_mul_le_iff₀ l0]
    exact pi fun k => (norm_dot_le ..).trans (by grw [pi α, pi (a · k), ← b₁]; linarith)
  · rw [eg, ep, Matrix.mul_inv_rev, ← mulVec_mulVec, mulVec_smul (of x.1)⁻¹]
    exact (norm_dot_le ..).trans (by grw [pi (b k), pi (v := (l : ℂ) • _) (B := H) fun k => by rw [Pi.smul_apply, norm_smul, nl]; exact π k, ← mul_assoc, b₁])
  rw [eβ, norm_smul, norm_inv, nl, mul_left_comm, le_inv_mul_iff₀ l0]
  grw [← h₂ R R2]; linarith [mul_le_mul_of_nonneg_left far H0]

end FormsAsCovers.Infinity.Polar
