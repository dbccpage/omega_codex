import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Fractions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Logarithm
noncomputable section
open Filter Topology Function
open scoped Nat
namespace ArtinSoluble.C.Rec.FExp
open Disc
variable {p : ℕ} [Fact p.Prime] {ι X V : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace V] {D : Disc p ι X}
  {g g' W t : X → ℂ_[p]} {f : ι → X → ℂ_[p]} {v : V → X} {Ψ : V → ℂ_[p]}

def der {K : Type} [Field K] (c : ι → K) (P : MvPolynomial ι K) : MvPolynomial ι K := ∑ i, c i • P.pderiv i

theorem taylor {K : Type} [Field K] [CharZero K] (c : ι → K) (P : MvPolynomial ι K) : ∃ m, (der c)^[m] P = 0 ∧
    MvPolynomial.aeval (fun i => .X i + .C (c i)) P = ∑ n ∈ Finset.range m, (n ! : K)⁻¹ • (der c)^[n] P := by
  let Φ : MvPolynomial ι K →ₐ[K] Polynomial (MvPolynomial ι K) := MvPolynomial.aeval fun i => .C (.X i) + c i • .X
  have hX (i) : Φ (.X i) = .C (.X i) + c i • .X := MvPolynomial.aeval_X _ _
  clear_value Φ
  have h1 : Semiconj Φ (der c) Polynomial.derivative := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp [der]
    | add P Q h k => rw [map_add, map_add, ← h, ← k]; simp [der, Finset.sum_add_distrib]
    | mul_X P i h =>
      have : der c (P * .X i) = c i • P + .X i * der c P := by
        simp [der, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
      simp [this, h, hX]; ring
  have h2 (a : K) : (Φ P).eval (.C a) = MvPolynomial.aeval (fun i => .X i + .C (c i * a)) P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q h k => simp [h, k]
    | mul_X P i h => simp [h, hX, MvPolynomial.smul_eq_C_mul]
  have h0 (P) : (Φ P).coeff 0 = P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q h k => simp [h, k]
    | mul_X P i h => simp [h, hX]
  have h3 (n) : (der c)^[n] P = (n ! : K) • (Φ P).coeff n := by
    rw [← h0 ((der c)^[n] P), h1.iterate_right n, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      Nat.cast_smul_eq_nsmul]
  refine ⟨(Φ P).natDegree + 1, by rw [h3]; simp, ?_⟩
  simpa [h3, Nat.factorial_ne_zero, Polynomial.eval_eq_sum_range] using (h2 1).symm

theorem exp_log (ht : t ∈ D.hol) (h : ∀ x, ‖t x‖ < 1) (m : ℕ) : ∃ U ∈ D.hol, ∃ H ∈ D.hol, (∀ x, t x = 0 → U x = 1) ∧
    (∀ x, P.padicLogarithm (1 + t x) = U x * t x) ∧ 1 + t = t ^ m * H + ∑ n ∈ Finset.range m, (n ! : ℂ_[p])⁻¹ • (U * t) ^ n := by
  have alg {A : Type} [CommRing A] (j : ℚ →+* A) (t : A) (s : ℕ → A) (hs : ∀ M, s M = j (MultiplicativeGroup.lc M) + s (M + 1) * t) :
      t ^ m ∣ 1 + t - ∑ n ∈ Finset.range m, j (n ! : ℚ)⁻¹ * (s 0 * t) ^ n := by
    let π := Ideal.Quotient.mk (.span {t ^ m})
    let _ : Algebra ℚ (A ⧸ Ideal.span {t ^ m}) := (π.comp j).toAlgebra
    have z : π t ^ m = 0 := by rw [← map_pow]; exact Ideal.Quotient.mk_singleton_self _
    have := MultiplicativeGroup.exp_log ⟨m, z⟩ (fun n => π (s n)) fun M => congrArg π (hs M)
    rw [IsNilpotent.exp_eq_sum (k := m) (by rw [mul_pow, z, mul_zero])] at this
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_sum]
    exact this.symm
  have mem (M) : (fun x => MultiplicativeGroup.tail M (t x)) ∈ D.hol := MultiplicativeGroup.series_mem (MultiplicativeGroup.norm_lc M) (fun _ => Subring.mem_top _) ht h
  obtain ⟨H, e⟩ := alg (((Pi.constRingHom X ℂ_[p]).comp (Rat.castHom _)).codRestrict D.hol fun _ => const_mem trivial) ⟨t, ht⟩
    (fun M => ⟨_, mem M⟩) fun M => by ext x; simpa using MultiplicativeGroup.tail_succ (h x) M
  refine ⟨_, mem 0, H, H.2, fun x hx => by rw [MultiplicativeGroup.tail_succ (h x)]; simp [hx, MultiplicativeGroup.lc],
    fun x => by rw [MultiplicativeGroup.padicLog_eq_tail_mul (p := p) (by simpa using h x), add_sub_cancel_left], funext fun x => ?_⟩
  simpa using congrArg (fun y : D.hol => y.1 x) (eq_add_of_sub_eq e)

theorem isRationalFractionData_mul_of_mem_ratOn (h : D.IsRationalFractionData f v Ψ g) (k : g' ∈ D.ratOn (v '' support Ψ)) : D.IsRationalFractionData f v Ψ (g' * g) :=
  { h with rat := mul_mem k h.rat }
theorem isRationalFractionData_hol_mul (h : D.IsRationalFractionData f v Ψ g) (k : g' ∈ D.hol) : D.IsRationalFractionData f v Ψ (g' * g) := isRationalFractionData_mul_of_mem_ratOn h (hol_le_ratOn k)

theorem sum_hol {σ : Type} (s : Finset σ) (c : σ → ℂ_[p]) {u : σ → X → ℂ_[p]} (hu : ∀ i, u i ∈ D.hol) :
    ∑ i ∈ s, c i • u i ∈ D.hol := sum_mem fun i _ => Div.smul_hol _ (hu i)

theorem dfrac_sum (h : D.IsRationalFractionData f v Ψ g) {σ : Type} (s : Finset σ) (c : σ → ℂ_[p]) {u : σ → X → ℂ_[p]} (hu : ∀ i, u i ∈ D.hol) (P) :
    D.dfrac f v Ψ ((∑ i ∈ s, c i • u i) * g) P = ∑ i ∈ s, c i • D.dfrac f v Ψ (u i * g) P := by
  induction s using Finset.cons_induction with
  | empty => simpa using LinearMap.congr_fun (h.smul_right 0) P
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_mul, (isRationalFractionData_hol_mul h (Div.smul_hol _ (hu i))).add_right (isRationalFractionData_hol_mul h (sum_hol s c hu)),
      smul_mul_assoc, (isRationalFractionData_hol_mul h (hu i)).smul_right, LinearMap.add_apply, ih, LinearMap.smul_apply]

theorem dfrac_der (h : D.IsRationalFractionData f v Ψ g) (c : ι → ℂ_[p]) (n : ℕ) (P) :
    D.dfrac f v Ψ ((∑ i, c i • f i) ^ n * g) P = D.dfrac f v Ψ g ((der c)^[n] P) := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    have k := isRationalFractionData_hol_mul h (pow_mem (sum_hol .univ c h.zeros.mem) n)
    rw [iterate_succ_apply, ← ih, pow_succ', mul_assoc, dfrac_sum k _ _ h.zeros.mem, der, map_sum]
    simp only [k.dfrac_pderiv, map_smul]

theorem dfrac_one (h : D.IsRationalFractionData f v Ψ g) (ht : t ∈ D.hol) (lt : ∀ x, ‖t x‖ < 1) {c : ι → ℂ_[p]}
    (hl : ∀ x, P.padicLogarithm (1 + t x) = ∑ i, c i * f i x) (h0 : ∀ a, Ψ a ≠ 0 → t (v a) = 0) (P) :
    D.dfrac f v Ψ ((1 + t) * g) P = D.dfrac f v Ψ g (MvPolynomial.aeval (fun i => .X i + .C (c i)) P) := by
  obtain ⟨m, z, e⟩ := taylor c P
  obtain ⟨U, hU, H, hH, U1, lg, E⟩ := exp_log ht lt m
  have eU : U * t = ∑ i, c i • f i := by ext x; simp [← lg, hl]
  have U0 (a) (k : Ψ a ≠ 0) : U (v a) ≠ 0 := by simp [U1 _ (h0 a k)]
  have k := isRationalFractionData_mul_of_mem_ratOn (isRationalFractionData_hol_mul h hH) (pow_mem (inv_mem_ratOn (hol_le_ratOn hU) (Set.forall_mem_image.2 U0)) m)
  have mem := pow_mem (mul_mem hU ht)
  rw [E, add_mul, (isRationalFractionData_hol_mul h (mul_mem (pow_mem ht m) hH)).add_right (isRationalFractionData_hol_mul h (sum_hol _ _ mem)), LinearMap.add_apply,
    dfrac_sum h _ _ mem, (isRationalFractionData_hol_mul k (mem m)).congr_right hU U0 (g' := t ^ m * H * g) fun x hx => by simp [mul_pow]; field_simp,
    eU, dfrac_der k, z, e]
  simp [dfrac_der h]

theorem near_div {u w : ℂ_[p]} (hu : ‖u - 1‖ < 1) (hw : ‖w - 1‖ < 1) : w ≠ 0 ∧ ‖u / w - 1‖ < 1 ∧ P.padicLogarithm (u / w) = P.padicLogarithm u - P.padicLogarithm w := by
  have n : ‖w‖ = 1 := by simpa using MultiplicativeGroup.norm_one_add hw
  have w0 : w ≠ 0 := by rintro rfl; simp at n
  have : ‖u / w - 1‖ < 1 := by simpa [div_sub_one w0, n] using Ser.sub_lt' hu hw
  exact ⟨w0, this, by rw [eq_sub_iff_add_eq, ← MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt this hw, div_mul_cancel₀ _ w0]⟩

theorem padicLog_prod₃ {σ : Type} (s : Finset σ) {u : σ → ℂ_[p]} (h : ∀ i, ‖u i - 1‖ < 1) :
    ‖∏ i ∈ s, u i - 1‖ < 1 ∧ P.padicLogarithm (∏ i ∈ s, u i) = ∑ i ∈ s, P.padicLogarithm (u i) := by
  induction s using Finset.cons_induction with
  | empty => simp [MultiplicativeGroup.padicLog_eq_tail_mul]
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons, MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt (h i) ih.1, ih.2, ← sub_add_sub_cancel _ (u i), ← mul_sub_one]
    have n : ‖u i‖ = 1 := by simpa using MultiplicativeGroup.norm_one_add (h i)
    exact ⟨Ser.add_lt' (by simpa [n] using ih.1) (h i), rfl⟩

theorem locConst {w : V → ℂ_[p]} (hw : Continuous w) (lt : ∀ a, ‖w a - 1‖ < 1) (h0 : ∀ a, P.padicLogarithm (w a) = 0) : IsLocallyConstant w := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  have k b := near_div (lt b) (lt a)
  filter_upwards [(((hw.tendsto a).div_const (w a)).sub_const 1).norm.eventually (ge_mem_nhds (a := 1 / 3) (by simp [(k a).1]))] with b hb
  simpa [(k b).2.2, h0, sub_eq_zero, div_eq_one_iff_eq (k a).1] using (MultiplicativeGroup.norm_padicLog_eq hb).symm

theorem isRationalFractionData_locallyConstant_mul (h : D.IsRationalFractionData f v Ψ g) {w : V → ℂ_[p]} (hw : IsLocallyConstant w) : D.IsRationalFractionData f v (w * Ψ) g :=
  ⟨h.zeros, hw.mul h.smooth, h.compact.mul_left, ratOn_mono (Set.image_mono (support_mul_subset_right _ _)) h.rat⟩

end FExp

open FExp in
theorem Disc.IsRationalFractionData.dfrac_exp {p : ℕ} [Fact p.Prime] {ι X V : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace V] {D : Disc p ι X}
    {g W : X → ℂ_[p]} {f : ι → X → ℂ_[p]} {v : V → X} {Ψ : V → ℂ_[p]} (h : D.IsRationalFractionData f v Ψ g) (hW : W ∈ D.hol)
    (lt : ∀ x, ‖W x - 1‖ < 1) {c : ι → ℂ_[p]} (hl : ∀ x, P.padicLogarithm (W x) = ∑ i, c i * f i x) (Q : MvPolynomial ι ℂ_[p]) :
    D.dfrac f v Ψ (W * g) Q = D.dfrac f v (W ∘ v * Ψ) g (MvPolynomial.aeval (fun i => .X i + .C (c i)) Q) := by
  classical
  have l0 (a) : P.padicLogarithm (W (v a)) = 0 := by simp [hl, h.zeros.zero]
  have lc : IsLocallyConstant (W ∘ v) := locConst (continuous_iff_continuousAt.2 fun a =>
    tendsto_of_T hW fun i b => (h.zeros.cont i b).tendsto a) (fun _ => lt _) l0
  obtain ⟨S, hS⟩ : ∃ S : Finset V, ∀ a, Ψ a ≠ 0 → ∃ b ∈ S, W (v a) = W (v b) := by
    obtain ⟨S, -, k⟩ := h.compact.elim_nhds_subcover _ fun a _ => lc.eventually_eq a
    exact ⟨S, fun a ha => by simpa using k (subset_tsupport _ ha)⟩
  induction S using Finset.induction generalizing Ψ with
  | empty =>
    rw [show Ψ = (0 : ℂ_[p]) • Ψ from funext (by simpa using hS), mul_smul_comm, (isRationalFractionData_hol_mul h hW).smul_left, (isRationalFractionData_locallyConstant_mul h lc).smul_left]
    simp
  | insert b S _ ih =>
    obtain ⟨Φ, Φ', k, k', rfl, h1, h2⟩ : ∃ Φ Φ', D.IsRationalFractionData f v Φ g ∧ D.IsRationalFractionData f v Φ' g ∧ Ψ = Φ + Φ' ∧
        (∀ a, Φ a ≠ 0 → W (v a) = W (v b)) ∧ ∀ a, Φ' a ≠ 0 → ∃ b ∈ S, W (v a) = W (v b) := by
      refine ⟨_, _, isRationalFractionData_locallyConstant_mul h (lc.comp fun z => if z = W (v b) then 1 else 0), isRationalFractionData_locallyConstant_mul h (lc.comp fun z => if z = W (v b) then 0 else 1),
        funext fun a => ?_, fun a => ?_, fun a => ?_⟩ <;> by_cases e : W (v a) = W (v b) <;> simp [e]
      simpa [e] using hS a
    rw [mul_add, (isRationalFractionData_hol_mul k hW).add_left (isRationalFractionData_hol_mul k' hW), (isRationalFractionData_locallyConstant_mul k lc).add_left (isRationalFractionData_locallyConstant_mul k' lc), LinearMap.add_apply,
      LinearMap.add_apply, ih k' h2, add_left_inj]
    have n x := near_div (lt x) (lt (v b))
    have w0 := (n (v b)).1
    have m := sub_mem (Div.smul_hol (W (v b))⁻¹ hW) (one_mem _)
    have e : W ∘ v * Φ = W (v b) • Φ := funext fun a => by by_cases e : Φ a = 0 <;> simp [e, h1 a]
    rw [e, k.smul_left, LinearMap.smul_apply, ← dfrac_one k m (fun x => by simpa [inv_mul_eq_div] using (n x).2.1)
      (fun x => by rw [← hl]; simpa [inv_mul_eq_div, l0] using (n x).2.2) fun a ha => by simp [h1 a ha, w0],
      add_sub_cancel, smul_mul_assoc, (isRationalFractionData_hol_mul k hW).smul_right]
    simp [w0]

end ArtinSoluble.C.Rec
