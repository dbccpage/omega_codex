import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.LieDerivativeTranslation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothTranslationBounds
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem exB (h2 : St_k2) (N : ℕ) (f : GL (Fin n) 𝕜 → ℂ) (hf : Sm f) : ∃ B, PBk N f B := by
  have hb : ∀ w : List (Fin n × Fin n × Bool), ∃ B : ℝ, ∀ x, IsUnitaryGL x → ‖wordDerivative w f x‖ ≤ B := fun w => by
    obtain ⟨Φ, H⟩ := rep_one (Sm_wdk_of_Sm hf w)
    obtain ⟨B, hB⟩ := (h2 𝕜 n).1.exists_bound_of_continuousOn H.cont.continuousOn
    exact ⟨B, fun x hx => hB x hx⟩
  choose B hB using hb
  have hfin : {w : List (Fin n × Fin n × Bool) | w.length ≤ N}.Finite := List.finite_length_le _ N
  refine ⟨∑ w ∈ hfin.toFinset, |B w|, fun w hw x hx => ?_⟩
  refine ((hB w x hx).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun w => |B w|) (fun _ _ => abs_nonneg _) (hfin.mem_toFinset.2 hw)

theorem entryBound_mul₆ (x g : GL (Fin n) 𝕜) (C : ℝ) (hx : HasEntriesBoundedBy 1 x) (hg : HasEntriesBoundedBy C g) : HasEntriesBoundedBy (n * C) (x * g) := by
  intro a b
  constructor
  · rw [Units.val_mul, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => C) fun c _ => ?_).trans (by simp)
    rw [norm_mul]
    calc ‖x.val a c‖ * ‖g.val c b‖ ≤ 1 * C := mul_le_mul (hx a c).1 (hg c b).1 (norm_nonneg _) zero_le_one
      _ = C := one_mul _
  · have : (x * g).inv = g.inv * x.inv := rfl
    rw [this, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => C) fun c _ => ?_).trans (by simp)
    rw [norm_mul]
    calc ‖g.inv a c‖ * ‖x.inv c b‖ ≤ C * 1 := mul_le_mul (hg a c).2 (hx c b).2 (norm_nonneg _) ((norm_nonneg _).trans (hg a c).2)
      _ = C := mul_one _

theorem rpow_bd (a e M : ℝ) (k : ℕ) (ha : 0 < a) (he : |e| ≤ k) (hM : max a a⁻¹ ≤ M) : a ^ e ≤ M ^ k := by
  have h1 : 1 ≤ max a a⁻¹ := by
    rcases le_total 1 a with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((one_le_inv₀ ha).2 h).trans (le_max_right _ _)
  have hM1 : 1 ≤ M := h1.trans hM
  have key : ∀ b : ℝ, 0 < b → b ≤ M → ∀ u : ℝ, 0 ≤ u → u ≤ k → b ^ u ≤ M ^ k := fun b hb hbM u hu huk => by
    calc b ^ u ≤ M ^ u := Real.rpow_le_rpow hb.le hbM hu
      _ ≤ M ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 huk
      _ = M ^ k := Real.rpow_natCast _ _
  rcases le_total 0 e with h | h
  · exact key a ha ((le_max_left _ _).trans hM) e h ((le_abs_self _).trans he)
  · have : a ^ e = a⁻¹ ^ (-e) := by rw [Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
    rw [this]
    exact key a⁻¹ (inv_pos.2 ha) ((le_max_right _ _).trans hM) (-e) (by linarith) ((neg_le_abs _).trans he)

lemma norm_cc (t : 𝕜) : ‖cc t‖ = ‖t‖ := by
  unfold cc
  rw [Complex.norm_add_mul_I, ← RCLike.sqrt_normSq_eq_norm, RCLike.normSq_apply]
  congr 1; ring

lemma norm_character_mul_modulusPow (x : CharacterEntry) (t : 𝕜ˣ) (s : ℂ) : ‖ArchimedeanWhittaker.ch x t * mp t.val s‖ = ‖t.val‖ ^ ((dd 𝕜 : ℝ) * (x.2.re + s.re)) := by
  have hp : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  unfold ArchimedeanWhittaker.ch mp md
  rw [norm_mul, norm_mul, norm_zpow, norm_div, norm_cc, Complex.norm_real, norm_norm, div_self hp.ne', _root_.one_zpow, one_mul, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_add, Real.rpow_def_of_pos hp, Real.log_pow]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

theorem derivBound_mono_order {N M : ℕ} (h : N ≤ M) {f : GL (Fin n) 𝕜 → ℂ} {B : ℝ} (hp : PBk M f B) : PBk N f B := fun w hw => hp w (hw.trans h)

theorem derivBound_nonneg₂ {N : ℕ} {f : GL (Fin n) 𝕜 → ℂ} {B : ℝ} (hp : PBk N f B) : 0 ≤ B :=
  (norm_nonneg _).trans (hp [] (Nat.zero_le _) 1 (by simp [IsUnitaryGL]))

theorem base (h2 : St_k2) (L : List CharacterEntry) (R : ℝ) : ∃ k : ℕ, ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ B : ℝ, (∀ x, IsUnitaryGL x → ‖f x‖ ≤ B) →
    ∀ (g : GL (Fin n) 𝕜) (C : ℝ), HasEntriesBoundedBy C g → ∀ x, IsUnitaryGL x → ‖f (x * g)‖ ≤ ((n * (n * C)) ^ k) ^ n * B := by
  set ρ : ℝ := (∑ i : Fin n, |(L.getD i 0).2.re|) + |R| with hρ
  refine ⟨⌈(dd 𝕜 : ℝ) * (ρ + n)⌉₊, fun M hM f hf B hB g C hg x hx => ?_⟩
  obtain ⟨y, t, x', hy, hx', e, ht⟩ := (h2 𝕜 n).2.2 (x * g) _ (entryBound_mul₆ x g C ((h2 𝕜 n).2.1 x x hx hx).1 hg)
  rw [e, hf.2 y t x' hy, norm_mul, norm_prod]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x' hx')
  refine mul_le_mul ?_ (hB x' hx') (norm_nonneg _) ?_
  · refine (Finset.prod_le_prod₀ (g := fun _ => ((n : ℝ) * (n * C)) ^ ⌈(dd 𝕜 : ℝ) * (ρ + n)⌉₊) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans (by simp)
    have hp : 0 < ‖(t i).val‖ := norm_pos_iff.2 (t i).ne_zero
    rw [norm_character_mul_modulusPow]
    refine rpow_bd _ _ _ _ hp ?_ (ht i)
    refine le_trans ?_ (Nat.le_ceil _)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ dd 𝕜)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 : |(M.getD i 0).2.re| ≤ ρ := by
      have a1 := (hM i i.2).2
      have a2 : |((M.getD i 0).2 - (L.getD i 0).2).re| ≤ ‖(M.getD i 0).2 - (L.getD i 0).2‖ := Complex.abs_re_le_norm _
      have a3 : |(L.getD i 0).2.re| ≤ ∑ i : Fin n, |(L.getD i 0).2.re| :=
        Finset.single_le_sum (f := fun i : Fin n => |(L.getD i 0).2.re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have a4 : (M.getD i 0).2.re = ((M.getD i 0).2 - (L.getD i 0).2).re + (L.getD i 0).2.re := by simp
      rw [a4]
      refine (abs_add_le _ _).trans ?_
      have := le_abs_self R
      linarith
    have h2' : |(((n : ℂ) - 1) / 2 - (i.val : ℂ)).re| ≤ n := by
      have hi : ((i.val : ℝ)) + 1 ≤ n := by exact_mod_cast i.2
      have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      have e' : (((n : ℂ) - 1) / 2 - (i.val : ℂ)).re = ((n : ℝ) - 1) / 2 - i.val := by
        have : (((n : ℂ) - 1) / 2 - (i.val : ℂ)) = (((((n : ℝ) - 1) / 2 - i.val : ℝ)) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [e', abs_le]; constructor <;> linarith
    exact (abs_add_le _ _).trans (add_le_add h1 h2')
  · by_cases hn : n = 0
    · subst hn; simp
    · obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      have hp : 0 < ‖(t i).val‖ := norm_pos_iff.2 (t i).ne_zero
      exact pow_nonneg (pow_nonneg ((hp.le.trans (le_max_left _ _)).trans (ht i)) _) _

theorem norm_unit (b : Bool) : ‖(if b then (RCLike.I : 𝕜) else 1)‖ ≤ 1 := by
  cases b
  · simp
  · simp only [if_true]
    rcases eq_or_ne (RCLike.I : 𝕜) 0 with h | h
    · rw [h]; simp
    · rw [RCLike.norm_I_of_ne_zero h]

theorem conj_entry (g : GL (Fin n) 𝕜) (C : ℝ) (hC : 0 ≤ C) (hg : HasEntriesBoundedBy C g) (q p : Fin n × Fin n × Bool) :
    |co p (g⁻¹.val * single q.1 q.2.1 (if q.2.2 then (RCLike.I : 𝕜) else 1) * g.val)| ≤ C ^ 2 := by
  refine (co_le _ _).trans ?_
  have e : (g⁻¹.val * single q.1 q.2.1 (if q.2.2 then (RCLike.I : 𝕜) else 1) * g.val) p.1 p.2.1 = g⁻¹.val p.1 q.1 * (if q.2.2 then (RCLike.I : 𝕜) else 1) * g.val q.2.1 p.2.1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single q.2.1]
    · congr 1
      rw [Matrix.mul_apply, Finset.sum_eq_single q.1]
      · simp
      · intro c _ hc; simp [Matrix.single_apply, Ne.symm hc]
      · simp
    · intro c _ hc
      have : (g⁻¹.val * single q.1 q.2.1 (if q.2.2 then (RCLike.I : 𝕜) else 1)) p.1 c = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun d _ => by simp [Matrix.single_apply, Ne.symm hc]
      rw [this, zero_mul]
    · simp
  rw [e, norm_mul, norm_mul, pow_two]
  have h1 : ‖g⁻¹.val p.1 q.1‖ ≤ C := (hg _ _).2
  have h2 : ‖g.val q.2.1 p.2.1‖ ≤ C := (hg _ _).1
  calc ‖g⁻¹.val p.1 q.1‖ * ‖(if q.2.2 then (RCLike.I : 𝕜) else 1)‖ * ‖g.val q.2.1 p.2.1‖ ≤ C * 1 * C :=
        mul_le_mul (mul_le_mul h1 (norm_unit _) (norm_nonneg _) hC) h2 (norm_nonneg _) (by positivity)
    _ = C * C := by ring

theorem step (h2 : St_k2) (hk1d : InducedSpaceStability) (L : List CharacterEntry) (R : ℝ) (N : ℕ) : ∃ (A : ℝ) (r : ℕ), 0 ≤ A ∧
    ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ (B : ℝ) (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → PBk N f B →
      PBk N (fun x : GL (Fin n) 𝕜 => f (x * g)) (A * C ^ r * B) := by
  induction N with
  | zero =>
    obtain ⟨k, hk⟩ := base (𝕜 := 𝕜) (n := n) h2 L R
    refine ⟨((n : ℝ) * n) ^ (k * n), k * n, by positivity, fun M hM f hf B g C _ hg hp w hw x hx => ?_⟩
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    have := hk M hM f hf B (fun x hx => hp [] le_rfl x hx) g C hg x hx
    rw [← pow_mul, ← mul_assoc, mul_pow] at this
    exact this
  | succ N ih =>
    obtain ⟨A, r, hA, ih⟩ := ih
    refine ⟨((Fintype.card (Fin n × Fin n × Bool) : ℝ) + 1) * A, r + 2, by positivity, fun M hM f hf B g C hC hg hp w hw x hx => ?_⟩
    set K : ℝ := (Fintype.card (Fin n × Fin n × Bool) : ℝ) with hK
    have hK0 : 0 ≤ K := Nat.cast_nonneg _
    have hB0 := derivBound_nonneg₂ hp
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    have hT : 0 ≤ A * C ^ r * B := by positivity
    have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
    rcases List.eq_nil_or_concat w with rfl | ⟨w', q, rfl⟩
    · refine (ih M hM f hf B g C hC hg (derivBound_mono_order (Nat.le_succ N) hp) [] (Nat.zero_le _) x hx).trans ?_
      have : (K + 1) * A * C ^ (r + 2) * B = (K + 1) * C ^ 2 * (A * C ^ r * B) := by ring
      rw [this]
      refine le_mul_of_one_le_left hT ?_
      nlinarith
    · have hw' : w'.length ≤ N := by simpa using hw
      have E : fld q (fun x : GL (Fin n) 𝕜 => f (x * g)) =
          ∑ p : Fin n × Fin n × Bool, ((co p (g⁻¹.val * single q.1 q.2.1 (if q.2.2 then (RCLike.I : 𝕜) else 1) * g.val) : ℝ) : ℂ) • (fun x : GL (Fin n) 𝕜 => fld p f (x * g)) := by
        funext z
        show li _ (fun x => f (x * g)) z = _
        rw [lieDeriv_translate_right hf.1, lieDeriv_apply_eq_sum_basisField hf.1, Finset.sum_apply]
        rfl
      have S : ∀ p : Fin n × Fin n × Bool, Sm (fun x : GL (Fin n) 𝕜 => fld p f (x * g)) := fun p => smooth_translate_right (Sm_fld_of_Sm₂ hf.1 p) g
      rw [List.concat_eq_append, wordDeriv_concat₂, E, (Sm_sum_and_wdk_sum_smul _ _ _ S).2 w', Finset.sum_apply]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => C ^ 2 * (A * C ^ r * B)) fun p _ => ?_).trans ?_
      · rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul (conj_entry g C hC0 hg q p) ?_ (norm_nonneg _) (by positivity)
        refine ih M hM (fld p f) ((hk1d 𝕜 n M f f hf hf).2.1 _) B g C hC hg ?_ w' hw' x hx
        intro u hu z hz
        rw [← wordDeriv_concat₂]
        exact hp _ (by simpa using hu) z hz
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (K + 1) * A * C ^ (r + 2) * B = K * (C ^ 2 * (A * C ^ r * B)) + C ^ 2 * (A * C ^ r * B) := by ring
        rw [this]
        have : 0 ≤ C ^ 2 * (A * C ^ r * B) := by positivity
        linarith

theorem main : St_k1 → LieDerivativeRules → InducedSpaceStability → St_k2 → SmoothNormPolynomialGrowth := by
  intro _ _ hk1d h2 𝕜 _ n L R N
  obtain ⟨A, r, _, h⟩ := step (𝕜 := 𝕜) (n := n) h2 hk1d L R N
  exact ⟨A, r, fun M hM f hf => ⟨exB h2 N f hf.1, fun B g C hC hg hp => h M hM f hf B g C hC hg hp⟩⟩

end GeneralLinearForms.Proofs₂.SmoothTranslationBounds
