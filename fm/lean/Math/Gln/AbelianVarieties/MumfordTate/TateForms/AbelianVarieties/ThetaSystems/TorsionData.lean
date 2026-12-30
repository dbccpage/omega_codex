import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.TorsionField
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.TaylorSize
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.FourierDecay
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.EntireFunctions.ZeroSetNull
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.EntireFunctions.TorsionPointProportion

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

def zmodIntegerLift {N : ℕ} (P : Fin n → ZMod N) : Fin n → ℤ := fun i => ((P i).val : ℤ)

theorem torsionPoint_eq_rationalVector_zmodIntegerLift {N : ℕ} (P : Fin n → ZMod N) : rc (pt N P) = rq N (zmodIntegerLift P) := by
  funext i
  simp only [rc, pt, rq, zmodIntegerLift]
  push_cast
  rfl

theorem norm_torsionPoint_le_two {N : ℕ} (hN : N ≠ 0) (P : Fin n → ZMod N) : ‖rc (pt N P)‖ ≤ 2 := by
  haveI : NeZero N := ⟨hN⟩
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  have h1 : ((P i).val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt (P i)).le
  have h2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h3 : ((P i).val : ℝ) / N ≤ 1 := (div_le_one h2).2 h1
  have h4 : (0 : ℝ) ≤ ((P i).val : ℝ) / N := by positivity
  simp only [rc, pt]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h4]
  linarith

theorem fourierBound_mono {B B' c : ℝ} {f : (Fin n → ℝ) → ℂ} (h : Four B c f) (k : B ≤ B') :
    Four B' c f := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, fun m => (h1 m).trans (mul_le_mul_of_nonneg_right k (Real.exp_pos _).le), h2⟩

theorem exists_taylor_approximation_exp_bound (T : ThetaSystem₂ X g ι) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : ℕ) (a : Fin n),
    ∃ (v : Fin g → ℂ) (κ : ℂ), ‖v‖ ≤ C ∧ ‖κ‖ ≤ C ∧
      (∀ k, ∃ p q : ℤ, (3 : ℂ) ^ D * v k = p + q * I) ∧
      (∃ p q : ℤ, (3 : ℂ) ^ D * κ = p + q * I) ∧ ∀ x : Fin n → ℝ, ‖rc x‖ ≤ 2 →
        ‖κ * tay (T.Y T.o) v D (rc x) - ee (x a) * T.Y T.o (rc x) 0‖ ≤ C * Real.exp (-D) := by
  choose b κ hκ hs using T.shift
  choose C hC h using fun a => tay_near (T.an T.o) (b a) (κ a)⁻¹
  have hle : ∀ a, C a ≤ 1 + ∑ a, C a := fun a => by
    have := Finset.single_le_sum (f := C) (fun i _ => (zero_le_one.trans (hC i))) (Finset.mem_univ a)
    linarith
  refine ⟨1 + ∑ a, C a, ?_, fun D a => ?_⟩
  · have : 0 ≤ ∑ a, C a := Finset.sum_nonneg fun i _ => zero_le_one.trans (hC i)
    linarith
  obtain ⟨v, κ', h1, h2, h3, h4, h5⟩ := h a D
  refine ⟨v, κ', h1.trans (hle a), h2.trans (hle a), h3, h4, fun x hx => ?_⟩
  have e : (κ a)⁻¹ * T.Y T.o (rc x) (b a) = ee (x a) * T.Y T.o (rc x) 0 := by
    rw [hs a, mul_assoc, inv_mul_cancel_left₀ (hκ a)]
    rfl
  rw [← e]
  exact (h5 _ hx).trans (mul_le_mul_of_nonneg_right (hle a) (Real.exp_pos _).le)

noncomputable def taylorSumRatio (T : ThetaSystem₂ X g ι) (v : Fin g → ℂ) (κ : ℂ) (D : ℕ) (x : Fin n → ℂ) : ℂ :=
  κ * tay (T.Y T.o) v D x / T.Y T.o x 0

open Classical in
noncomputable def lvF (T : ThetaSystem₂ X g ι) (v : Fin g → ℂ) (κ : ℂ) (D : ℕ) (x : Fin n → ℂ) : ℂ :=
  if taylorSumRatio T v κ D x = 0 then 1 else taylorSumRatio T v κ D x

theorem mem_of_three_pow_mul_eq_gaussianInt (hI : I ∈ K) {D : ℕ} {z : ℂ} (h : ∃ p q : ℤ, (3 : ℂ) ^ D * z = p + q * I) :
    z ∈ K := by
  obtain ⟨p, q, h⟩ := h
  have h3 : (3 : ℂ) ^ D ≠ 0 := pow_ne_zero _ (by norm_num)
  have : z = (p + q * I) / 3 ^ D := by rw [← h]; field_simp
  rw [this]
  exact div_mem (add_mem (intCast_mem K p) (mul_mem (intCast_mem K q) hI))
    (pow_mem (ofNat_mem K 3) D)

theorem algEquiv_apply_eq_of_mem_base (γ : ℂ ≃ₐ[K] ℂ) {z : ℂ} (h : z ∈ K) : γ z = z := γ.commutes ⟨z, h⟩

theorem galois_equivariant_torsionValue (T : ThetaSystem₂ X g ι) {v : Fin g → ℂ} {κ : ℂ} (hv : ∀ k, v k ∈ K) (hκ : κ ∈ K) (D : ℕ)
    {N : ℕ} (hN : N ≠ 0) (P : Fin n → ZMod N) (γ : ℂ ≃ₐ[K] ℂ) :
    γ (lvF T v κ D (rq N (zmodIntegerLift P))) = lvF T v κ D (rq N (zmodIntegerLift ((X.r N γ).mulVec P))) := by
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨U, hU, h⟩ := T.law γ N hN
  have h1 : γ (taylorSumRatio T v κ D (rq N (zmodIntegerLift P))) = taylorSumRatio T v κ D (rq N (U *ᵥ zmodIntegerLift P)) := by
    unfold taylorSumRatio
    by_cases h0 : T.Y T.o (rq N (zmodIntegerLift P)) 0 = 0
    · rw [← h, h0]; simp
    · rw [map_div₀, map_mul, algEquiv_apply_eq_of_mem_base γ hκ, T.tay_equiv γ hN h hv D _ h0, h]
  have h2 : ∀ i, ∃ l : ℤ, (U *ᵥ zmodIntegerLift P) i - zmodIntegerLift ((X.r N γ).mulVec P) i = N * l := fun i => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 ?_
    rw [← hU]
    simp [zmodIntegerLift, Matrix.mulVec, dotProduct]
  choose l hl using h2
  have h3 : rq N (U *ᵥ zmodIntegerLift P) = rq N (zmodIntegerLift ((X.r N γ).mulVec P)) + zc l := by
    funext i
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    have := eq_add_of_sub_eq (hl i)
    simp only [rq, zc, Pi.add_apply]
    rw [this]
    push_cast
    field_simp
    ring
  have h4 : γ (taylorSumRatio T v κ D (rq N (zmodIntegerLift P))) = taylorSumRatio T v κ D (rq N (zmodIntegerLift ((X.r N γ).mulVec P))) := by
    rw [h1, h3]
    obtain ⟨c, hc, k1, k2⟩ := T.tay_per l (rq N (zmodIntegerLift ((X.r N γ).mulVec P)))
    unfold taylorSumRatio
    rw [k1, k2, mul_left_comm, mul_div_mul_left _ _ hc]
  unfold lvF
  rw [← h4]
  by_cases h0 : taylorSumRatio T v κ D (rq N (zmodIntegerLift P)) = 0
  · simp [h0]
  · simp [h0]

theorem isSmallAlgebraicInteger_three_pow_mul {C : ℝ} {D : ℕ} {z : ℂ} (hz : ‖z‖ ≤ C)
    (h : ∃ p q : ℤ, (3 : ℂ) ^ D * z = p + q * I) : IsSmallAlgebraicInteger (C * 3 ^ D) (((3 ^ D : ℕ) : ℂ) * z) := by
  obtain ⟨p, q, h⟩ := h
  have := small_gaussianInt p q
  rw [← h] at this
  push_cast
  refine this.mono ?_
  rw [norm_mul, norm_pow, mul_comm]
  simp only [Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_right hz (by positivity)

theorem exists_bounded_quotient_torsionValue [NumberField K] (hI : I ∈ K) (T : ThetaSystem₂ X g ι) : ∃ C₂ : ℝ, 1 ≤ C₂ ∧
    ∀ (C : ℝ) (N D : ℕ) (v : Fin g → ℂ) (κ : ℂ) (L : IntermediateField K ℂ) [NumberField L]
      (m : Fin n → ℤ), 1 ≤ C → N ≠ 0 → ‖v‖ ≤ C → ‖κ‖ ≤ C →
      (∀ k, ∃ p q : ℤ, (3 : ℂ) ^ D * v k = p + q * I) →
      (∃ p q : ℤ, (3 : ℂ) ^ D * κ = p + q * I) →
      (∀ x : ℂ, (∀ γ : ℂ ≃ₐ[K] ℂ, X.r (8 * N ^ 2) γ = 1 → γ x = x) → x ∈ L) →
      ∃ Q₁ Q₂ : 𝓞 L, Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧
        (∀ σ : L →+* ℂ, ‖σ Q₁‖ ≤ C * 3 ^ D * (C₂ * (C * 3 ^ D) * N * (D + 1)) ^ (5 * (D + 1))) ∧
        (∀ σ : L →+* ℂ, ‖σ Q₂‖ ≤ C * 3 ^ D * (C₂ * (C * 3 ^ D) * N * (D + 1)) ^ (5 * (D + 1))) ∧
        ((Q₁ : L) : ℂ) / ((Q₂ : L) : ℂ) = lvF T v κ D (rq N m) := by
  obtain ⟨C₂, hC₂, h⟩ := T.tay_size
  refine ⟨C₂, hC₂, fun C N D v κ L _ m hC hN hv hκ gv gκ hL => ?_⟩
  have h3 : (1 : ℝ) ≤ 3 ^ D := one_le_pow₀ (by norm_num)
  have hR : (1 : ℝ) ≤ C * 3 ^ D := one_le_mul_of_one_le_of_one_le hC h3
  by_cases h0 : taylorSumRatio T v κ D (rq N m) = 0
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    have hD : (1 : ℝ) ≤ D + 1 := by simp
    have : (1 : ℝ) ≤ C * 3 ^ D * (C₂ * (C * 3 ^ D) * N * (D + 1)) ^ (5 * (D + 1)) :=
      one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₂ hR) hN1) hD))
    refine ⟨1, 1, one_ne_zero, one_ne_zero, fun σ => by simpa using this,
      fun σ => by simpa using this, ?_⟩
    simp [lvF, h0]
  have h0' := h0
  unfold taylorSumRatio at h0'
  obtain ⟨k1, hY⟩ := div_ne_zero_iff.1 h0'
  obtain ⟨k1, k2⟩ := mul_ne_zero_iff.1 k1
  have hμ : ((3 ^ D : ℕ) : ℝ) ≤ C * 3 ^ D := by
    push_cast
    exact le_mul_of_one_le_left (by positivity) hC
  obtain ⟨z, hz, s2, s1⟩ := h N (3 ^ D) D (C * 3 ^ D) v m hN (by positivity) hμ
    (fun k => isSmallAlgebraicInteger_three_pow_mul ((norm_le_pi_norm v k).trans hv) (gv k)) hY
  have t1 := (isSmallAlgebraicInteger_three_pow_mul hκ gκ).mul s1
  have t2 := ((isSmallAlgebraicInteger_natCast (3 ^ D)).mono hμ).mul s2
  have fT : ∀ γ : ℂ ≃ₐ[K] ℂ, X.r (8 * N ^ 2) γ = 1 →
      γ (tay (T.Y T.o) v D (rq N m)) = tay (T.Y T.o) v D (rq N m) := fun γ hγ => by
    have := T.tay_equiv γ hN (U := 1)
      (fun m i => by rw [Matrix.one_mulVec]; exact T.fixed_of_ker γ hN hγ m i)
      (fun k => mem_of_three_pow_mul_eq_gaussianInt hI (gv k)) D m hY
    rwa [Matrix.one_mulVec] at this
  obtain ⟨Q₁, e1, b1⟩ := exists_ringOfIntegers_of_small L (hL _ fun γ hγ => by
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_natCast, map_natCast, fT γ hγ,
      T.fixed_of_ker γ hN hγ, algEquiv_apply_eq_of_mem_base γ (mem_of_three_pow_mul_eq_gaussianInt hI gκ)]) t1
  obtain ⟨Q₂, e2, b2⟩ := exists_ringOfIntegers_of_small L (hL _ fun γ hγ => by
    rw [map_mul, map_mul, map_pow, map_natCast, map_natCast, T.fixed_of_ker γ hN hγ]) t2
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  have h3' : ((3 ^ D : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨Q₁, Q₂, ?_, ?_, b1, b2, ?_⟩
  · rintro rfl
    exact mul_ne_zero (mul_ne_zero h3' k1) (mul_ne_zero (mul_ne_zero hz' (pow_ne_zero _ hY)) k2)
      (by rw [← e1]; simp)
  · rintro rfl
    exact mul_ne_zero h3' (mul_ne_zero hz' (pow_ne_zero _ hY)) (by rw [← e2]; simp)
  · rw [e1, e2, lvF, if_neg h0, taylorSumRatio]
    field_simp
    ring

theorem torsionValue_bound_le_exp_pow_four {C₁ C₂ C t : ℝ} {N D : ℕ} (h₁ : 1 ≤ C₁) (h₂ : 1 ≤ C₂) (hN : (N : ℝ) = Real.exp t)
    (ht : 1 ≤ t) (hD : (D : ℝ) + 1 ≤ 4 * t ^ 2) (hC : 21 * (C₁ + C₂ + 13) ≤ C) :
    C₁ * 3 ^ D * (C₂ * (C₁ * 3 ^ D) * N * (D + 1)) ^ (5 * (D + 1)) ≤ Real.exp (C * t ^ 4) := by
  have le : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have tt : t ≤ t ^ 2 := by nlinarith
  have a3 : (3 : ℝ) ^ D ≤ Real.exp (D * 2) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 2]) D
  have aR : C₁ * 3 ^ D ≤ Real.exp (C₁ + D * 2) := by
    rw [Real.exp_add]
    exact mul_le_mul (le _) a3 (by positivity) (Real.exp_pos _).le
  set S := (C₁ + C₂ + 13) * t ^ 2 with hS
  have c1 : C₁ ≤ C₁ * t ^ 2 := le_mul_of_one_le_right (by linarith) t2
  have c2 : C₂ ≤ C₂ * t ^ 2 := le_mul_of_one_le_right (by linarith) t2
  have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have aB : C₂ * (C₁ * 3 ^ D) * N * (D + 1) ≤ Real.exp S := by
    have : C₂ * (C₁ * 3 ^ D) * N * (D + 1) ≤ Real.exp (C₂ + (C₁ + D * 2) + t + D) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add C₂, hN]
      gcongr
      · exact le _
      · exact Real.add_one_le_exp _
    refine this.trans (Real.exp_le_exp.2 ?_)
    rw [hS]; linarith
  have aR' : C₁ * 3 ^ D ≤ Real.exp S := aR.trans (Real.exp_le_exp.2 (by rw [hS]; linarith))
  have S0 : 0 ≤ S := by positivity
  calc _ ≤ Real.exp S * Real.exp S ^ (5 * (D + 1)) := by gcongr
    _ = Real.exp ((1 + 5 * (D + 1)) * S) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        calc _ ≤ 21 * t ^ 2 * S := mul_le_mul_of_nonneg_right (by linarith) S0
          _ = 21 * (C₁ + C₂ + 13) * t ^ 4 := by rw [hS]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

theorem ThetaSystem₂.torsionData [NumberField K] (hI : I ∈ K) (T : ThetaSystem₂ X g ι) {l l' : ℕ} (hl : l.Prime)
    (hl' : l'.Prime) : TorsionData X l l' := by
  obtain ⟨C₁, h₁, near⟩ := exists_taylor_approximation_exp_bound T
  obtain ⟨C₂, h₂, quot⟩ := exists_bounded_quotient_torsionValue hI T
  obtain ⟨C₃, h₃, field⟩ := T.field hl hl'
  obtain ⟨c, hc, four⟩ := T.four
  obtain ⟨C₄, four⟩ := four C₁
  have tay0 : ∀ x, tay (T.Y T.o) 0 0 x = T.Y T.o x 0 := fun x => by simp [tay]
  have hd : Differentiable ℂ fun x => T.Y T.o x 0 := by
    have := tay_differentiable (T.an T.o) 0 0
    rwa [funext tay0] at this
  have hrc : Continuous (rc : (Fin n → ℝ) → Fin n → ℂ) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  obtain ⟨ν, hν, share⟩ := share_of_null (f := fun x => T.Y T.o (rc x) 0)
    (hd.continuous.comp hrc) (zero_set_null hd T.ne)
  obtain ⟨C, c1, c3, c4, c5⟩ : ∃ C : ℝ, 21 * (C₁ + C₂ + 13) ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C ∧
      Real.exp 2 ≤ C := ⟨max (max (21 * (C₁ + C₂ + 13)) C₃) (max C₄ (Real.exp 2)),
        by simp, by simp, by simp, by simp⟩
  refine ⟨C, c, ν, hc, hν, fun a b => ?_⟩
  have field := field a b _ rfl
  generalize l ^ a * l' ^ b = N at field ⊢
  intro hCN
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hN : N ≠ 0 := by omega
  have hN0 : (0 : ℝ) < N := by linarith
  have hNt : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log hN0).symm
  have ht : 2 ≤ Real.log N := (Real.le_log_iff_exp_le hN0).2 (c5.trans hCN)
  obtain ⟨L, nf, gal, ext, thr, zeta, deg, ⟨ω, ω1, ω2⟩, hL⟩ := field hN2
  obtain ⟨G, hG, low⟩ := share N hN
  obtain ⟨D, D1, D2⟩ : ∃ D : ℕ, 2 * Real.log N ^ 2 ≤ D ∧ (D : ℝ) + 1 ≤ 4 * Real.log N ^ 2 := by
    refine ⟨⌈2 * Real.log N ^ 2⌉₊, Nat.le_ceil _, ?_⟩
    have := Nat.ceil_lt_add_one (a := 2 * Real.log N ^ 2) (by positivity)
    nlinarith
  choose v κ hv hκ gv gκ near using near D
  choose Q₁ Q₂ q1 q2 b1 b2 hQ using fun a (P : Fin n → ZMod N) =>
    quot C₁ N D (v a) (κ a) L (zmodIntegerLift P) h₁ hN (hv a) (hκ a) (gv a) (gκ a) hL
  have num := torsionValue_bound_le_exp_pow_four h₁ h₂ hNt (by linarith) D2 c1
  have m3 : Real.exp (C₃ * Real.log N) ≤ Real.exp (C * Real.log N) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right c3 (by linarith))
  have t3 : Real.log N ≤ Real.log N ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have m4 : C₄ ≤ Real.exp (C * Real.log N ^ 3) := by
    have : C ≤ C * Real.log N ^ 3 := le_mul_of_one_le_right (by linarith) (by linarith)
    linarith [Real.add_one_le_exp (C * Real.log N ^ 3)]
  have inv : 1 / (N : ℝ) = Real.exp (-Real.log N) := by rw [Real.exp_neg, ← hNt, one_div]
  have nr : ∀ a, ∀ P ∈ G, ‖κ a * tay (T.Y T.o) (v a) D (rc (pt N P))
      - ee (pt N P a) * T.Y T.o (rc (pt N P)) 0‖
        ≤ Real.exp (-Real.log N ^ 2) * ‖T.Y T.o (rc (pt N P)) 0‖ := fun a P hP => by
    refine (near a _ (norm_torsionPoint_le_two hN P)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (low P hP) (Real.exp_pos _).le))
    have : C₁ ≤ Real.exp (Real.log N) := by rw [← hNt]; linarith
    refine (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le).trans ?_
    rw [inv, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have pos : ∀ P ∈ G, 0 < ‖T.Y T.o (rc (pt N P)) 0‖ := fun P hP =>
    lt_of_lt_of_le (by positivity) (low P hP)
  refine ⟨{ L := L, nf := nf, gal := gal, ext := ext, through := thr, zeta := zeta
            deg := deg.trans m3, small := ⟨ω, ω1, fun b σ => (ω2 b σ).trans m3⟩
            Q₁ := Q₁, Q₂ := Q₂, Q₁_ne := q1, Q₂_ne := q2
            house₁ := fun a P σ => (b1 a P σ).trans num
            house₂ := fun a P σ => (b2 a P σ).trans num
            equiv := fun a P γ => ?_
            α := fun a x => κ a * tay (T.Y T.o) (v a) D (rc x) * (starRingEnd ℂ) (T.Y T.o (rc x) 0)
            β := fun _ x => T.Y T.o (rc x) 0 * (starRingEnd ℂ) (T.Y T.o (rc x) 0)
            Good := fun _ => G
            share := fun _ => hG
            val := fun a P hP => ?_
            low := fun a P hP => ?_
            near := fun a P hP => ?_
            fourα := fun a => fourierBound_mono (four D _ _ (hv a) (hκ a)) m4
            fourβ := fun a => ?_ }⟩
  · rw [hQ, hQ]
    exact galois_equivariant_torsionValue T (fun k => mem_of_three_pow_mul_eq_gaussianInt hI (gv a k)) (mem_of_three_pow_mul_eq_gaussianInt hI (gκ a)) D hN P γ
  · have hY := norm_pos_iff.1 (pos P hP)
    have hT : κ a * tay (T.Y T.o) (v a) D (rc (pt N P)) ≠ 0 := fun h0 => by
      have := nr a P hP
      have e1 : ‖ee (pt N P a)‖ = 1 := by
        have : 2 * (Real.pi : ℂ) * I * (pt N P a : ℝ) = ((2 * Real.pi * pt N P a : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [ee, this, Complex.norm_exp_ofReal_mul_I]
      rw [h0, zero_sub, norm_neg, norm_mul, e1] at this
      have k : Real.exp (-Real.log N ^ 2) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
      exact absurd (le_of_mul_le_mul_right this (pos P hP)) (not_le.2 k)
    rw [hQ, ← torsionPoint_eq_rationalVector_zmodIntegerLift, lvF, taylorSumRatio, if_neg (div_ne_zero hT hY)]
    field_simp
  · rw [norm_mul, Complex.norm_conj]
    have := low P hP
    refine le_trans ?_ (mul_le_mul this this (by positivity) (norm_nonneg _))
    rw [inv, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 2 * Real.log N ^ 3 ≤ C * Real.log N ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · rw [← mul_assoc, ← sub_mul, norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (nr a P hP) (norm_nonneg _)
  · have := four 0 0 1 (by simpa using zero_le_one.trans h₁) (by simpa using h₁)
    simp only [tay0, one_mul] at this
    exact fourierBound_mono this m4

end MumfordTateTateForms
