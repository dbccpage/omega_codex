import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.PolynomialFlag
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Main
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Main
import Gln.GaussianModel.Foundations.Motives.Averages.Main

noncomputable section
namespace FiniteCoverTheory.Converse.Global
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] {Z : Flow} {w : ℕ} {φ : Z → ℝ} {X X' : L.Sub Unit} {ρ ρ' η : ℝ}

theorem _root_.FiniteCoverTheory.Converse.Thin.mono {K : (Z → ℝ) → L.Sub Unit} (h : Thin K w ρ X) (l : X' ≤ X) (k : ρ ≤ ρ') : Thin K w ρ' X' := fun φ o m => by
  have := Rules.mass_nonneg o.profile
  grw [← k, ← h o m, excess_mono₃ l le_rfl]

theorem isOpenProfile_slab_preimage_Ioo {h : ℝ} (p : 0 ≤ h) (a b : ℝ) : IsOpenProfile (constIndicatorProfile h (Z.pos ⁻¹' Ioo a b)) :=
  Local.isOpenProfile_constIndicatorProfile_Icc p (isOpen_Ioo.preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)

def far : Filter (ℝ × ℝ) := (𝓝[>] 0).curry atTop

theorem eventually_far {P : ℝ × ℝ → Prop} : (∀ᶠ p in far, P p) ↔ ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ t in atTop, P (ε, t) := Iff.rfl

instance : far.NeBot := ⟨fun h => ((eventually_far.1 (eventually_false_iff_eq_bot.2 h)).exists.elim fun _ k => k.exists.choose_spec)⟩

def place (p : ℝ × ℝ) : ℝ := -p.1 / 2 + p.2

theorem far_small (p : 0 < η) : ∀ᶠ p in far, p.1 ∈ Ioc 0 η := eventually_far.2 <| eventually_of_mem (Ioc_mem_nhdsGT p) fun _ h => .of_forall fun _ => h

theorem tendsto_place : Tendsto place far atTop := tendsto_atTop.2 fun b => eventually_far.2 <| .of_forall fun ε =>
  (tendsto_atTop_add_const_left _ (-ε / 2) tendsto_id).eventually_ge_atTop b

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (C : Motives.Curve D Z)

def point (ε : ℝ) : Z → ℝ := Classical.epsilon (C.IsPoint ε)

def probe (p : ℝ × ℝ) : Z → ℝ := Z.shift (Z.real p.2) (point C p.1)

theorem isPoint : ∀ᶠ ε in 𝓝[>] 0, C.IsPoint ε (point C ε) := eventually_of_mem (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) fun _ h =>
  Classical.epsilon_spec ((C.exists_points h).imp fun _ k => k.choose_spec.1)

theorem eventually_isTestProfile_of_far : ∀ᶠ p in far, C.IsLocalizedTestProfile (place p) p.1 fun _ : Unit => probe C p :=
  (isPoint C).mono fun _ h => Eventually.of_forall fun t => by simpa [Z.pos_real, place, probe] using h.1.shift (Z.real t)

theorem eventually_dist_le_of_testProfile_pos : ∀ᶠ p in far, ∀ z, 0 < probe C p z → dist z (Z.real p.2) ≤ p.1 :=
  (isPoint C).mono fun _ h => Eventually.of_forall fun t z k => by rw [← dist_mul_right _ _ (Z.real t)⁻¹, mul_inv_cancel]; exact h.near k

theorem eventually_le_mass_testProfile_pow_mul_exp (k : ℕ) (p : 0 < η) (H : ℝ) : ∀ᶠ p in far, H ≤ η * mass (probe C p) ^ k * exp (place p) := (isPoint C).mono fun ε h => by
  have : 0 < mass (point C ε) := by simpa using h.1.mass_pos
  refine (((tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ (-ε / 2) tendsto_id)).const_mul_atTop
    (mul_pos p (pow_pos this k))).eventually_ge_atTop H).mono fun t l => ?_
  simpa [probe, place] using l

variable {C} in
theorem _root_.GaussianFoundations.Motives.Curve.IsLocalizedTestProfile.widen {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ ε} (h : C.IsLocalizedTestProfile ξ ε α) (l : ε ≤ η) (k : η ≤ 1 / 4) :
    C.IsLocalizedTestProfile ξ η α :=
  ⟨h.1, k, h.mass_pos, fun p => ⟨(h.pos_mem p).1, by grw [(h.pos_mem p).2, l]⟩, fun g z => (h.thin g z).trans l, by
    have := h.mass_pos; grw [h.energy_le, l]⟩

theorem far_vanishes (o : IsOpenProfile φ) (e : C.energy φ ≠ ⊤) (m : mass φ < w) (p : 0 < η) : ∀ᶠ p in far,
    Vanishes D {q | ∃ z, 0 < φ z ∧ log q = p.2 - Z.pos z} ((mass φ - η) * exp (place p)) (C.K w φ) (C.K w (probe C p)) :=
  ((C.eventually_vanishes o e m p).and (isPoint C)).mono fun _ h => (h.1 _ h.2).mono fun t k => by simpa [place, probe] using k 1 (by simp)

theorem eventually_excess_le_of_energy_ne_top (b : Bdl X) (o : IsOpenProfile φ) (e : C.energy φ ≠ ⊤) (m : mass φ < w) (p : 0 < η) :
    ∀ᶠ p in far, w * exc X (C.K w φ) ≤ sh (C.K w (probe C p)) X * mass φ + 8 * η := by
  have m0 := Rules.mass_nonneg o.profile
  have w0 := m0.trans_lt m
  filter_upwards [far_vanishes C o e m p, eventually_isTestProfile_of_far C, far_small (div_pos p w0), far_small (div_pos (sub_pos.2 m) (mul_pos three_pos w0)),
    eventually_le_mass_testProfile_pow_mul_exp C 1 (div_pos p w0) (ht X + ht (C.K w φ))] with q z P s s' large
  have n : 0 < w := mod_cast w0
  have a0 : 0 < mass (probe C q) := by simpa using P.mass_pos
  have e : w * exc X (C.K w φ) = mass φ - w * (1 - rk (X ⊔ C.K w φ)) := by rw [exc, C.rk_K o m]; field_simp; ring
  have s0 := sh_nonneg (C.K w (probe C q)) X
  rcases le_or_gt (mass φ) η with l | l
  · nlinarith [rk_le_one (X ⊔ C.K w φ)]
  have k := (P.jets n).count_sup (d := 0) (Q := ⊤) (fun _ => .zero b z.2 le_rfl) (fun _ => z) (fun _ => .zero (Class.top _) z.2 le_rfl) le_top le_top
    (mul_nonneg (by linarith) (exp_pos _).le) (by rw [← mul_assoc]; gcongr ?_ * _; linarith [(le_div_iff₀ (by positivity)).1 s'.2])
  simp only [Finset.univ_unique, Finset.sum_singleton, sub_zero] at k
  rw [← corank_mul_share, show cork (C.K w (probe C q)) = mass (probe C q) / w by simpa [cork] using P.one_sub_rank_eq_mass_div (P.mass_lt n) ()] at k
  have : (mass φ - η) * (1 - sh (C.K w (probe C q)) X) ≤ w * (1 - rk (X ⊔ C.K w φ) + 6 * q.1) + η := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < mass (probe C q) / w * exp (place q))
    simp only [div_eq_mul_inv] at *; linarith
  nlinarith [(le_div_iff₀ w0).1 s.2]

theorem eventually_excess_le_proportion_mul_mass (b : Bdl X) (o : IsOpenProfile φ) (m : mass φ < w) (p : 0 < η) :
    ∀ᶠ p in far, w * exc X (C.K w φ) ≤ sh (C.K w (probe C p)) X * mass φ + η := by
  obtain ⟨ψ, a, e, k⟩ := C.exists_within o (by positivity : 0 < η / 9)
  have l := Rules.mass_mono a.1 o.profile (a.le o)
  have w0 := (Rules.mass_nonneg o.profile).trans_lt m
  refine (eventually_excess_le_of_energy_ne_top C b a.isOpen e (l.trans_lt m) (by positivity : 0 < η / 9)).mono fun q h => ?_
  have : w * exc (C.K w ψ) (C.K w φ) = mass φ - mass ψ := by
    rw [excess_of_ge₂ (C.K_anti a.isOpen o m (a.le o)), C.rk_K o m, C.rk_K a.isOpen (l.trans_lt m)]; field_simp; ring
  grw [excess_triangle₄ _ (C.K w ψ)]; nlinarith [sh_nonneg (C.K w (probe C q)) X]

theorem thin_of_far (b : Bdl X) (h : ∀ η > 0, ∀ᶠ p in far, sh (C.K w (probe C p)) X ≤ ρ + η) : Thin (C.K w) w ρ X := fun φ o m => by
  have m0 := Rules.mass_nonneg o.profile
  have k : ∀ η > 0, w * exc X (C.K w φ) ≤ (ρ + η) * mass φ + η := fun η p =>
    ((eventually_excess_le_proportion_mul_mass C b o m p).and (h η p)).exists.elim fun _ k => by grw [k.1, k.2]
  simpa using ge_of_tendsto (x := 𝓝[>] 0) (ContinuousAt.continuousWithinAt (by fun_prop)) (eventually_nhdsWithin_of_forall k)

theorem rk_le_far (n : 0 < w) (b : Bdl X) (p : 0 < η) : ∀ᶠ p in far, rk X ≤ sh (C.K w (probe C p)) X + η := by
  have w1 : (1 : ℝ) ≤ w := mod_cast n
  obtain ⟨δ, δ0, l⟩ := exists_between (lt_min one_pos (half_pos p))
  rw [lt_min_iff] at l
  have o := isOpenProfile_slab_preimage_Ioo (Z := Z) (h := w - δ) (by linarith) 0 1
  have e : mass (constIndicatorProfile (w - δ) (Z.pos ⁻¹' Ioo 0 1)) = w - δ := by simp [Values.mass_constIndicatorProfile_preimage]
  have m := e.trans_lt (sub_lt_self _ δ0)
  refine (eventually_excess_le_proportion_mul_mass C b o m δ0).mono fun q h => le_of_mul_le_mul_left ?_ (one_pos.trans_le w1)
  grw [rk_le_rk_add_excess X (C.K w (constIndicatorProfile (w - δ) (Z.pos ⁻¹' Ioo 0 1))), mul_add, h, C.rk_K o m, e, mul_sub, mul_div_cancel₀ _ (by positivity)]
  nlinarith [sh_nonneg (C.K w (probe C q)) X]

theorem far_share (n : 0 < w) : ∀ᶠ p in far, 0 < mass (probe C p) ∧ ∀ X, w * exc X (C.K w (probe C p)) = sh (C.K w (probe C p)) X * mass (probe C p) :=
  (eventually_isTestProfile_of_far C).mono fun q P => ⟨by simpa using P.mass_pos, fun X => by
    rw [← corank_mul_share, show cork (C.K w (probe C q)) = mass (probe C q) / w by simpa [cork] using P.one_sub_rank_eq_mass_div (P.mass_lt n) ()]; field_simp⟩

variable {C}

theorem far_le (n : 0 < w) (h : Thin (C.K w) w ρ X) : ∀ᶠ p in far, sh (C.K w (probe C p)) X ≤ ρ := by
  filter_upwards [eventually_isTestProfile_of_far C, far_share C n] with q P k
  exact le_of_mul_le_mul_right (k.2 X ▸ h (P.isOpen ()) (by simpa using P.mass_lt n)) k.1

theorem thin_sup_inf (n : 0 < w) (b : Bdl X) (b' : Bdl X') (h : Thin (C.K w) w ρ X) (h' : Thin (C.K w) w ρ' X') :
    Thin (C.K w) w (ρ + ρ' - rk (X ⊓ X')) (X ⊔ X') ∧ Thin (C.K w) w (ρ + ρ' - rk (X ⊔ X')) (X ⊓ X') := by
  have sub K : sh K (X ⊔ X') + sh K (X ⊓ X') ≤ sh K X + sh K X' := by
    simp only [← rk_jet]; grw [jet_sup, (jet K).inf_le, rk_sup_add_inf]
  refine ⟨thin_of_far C (Bdl.sup b b') fun η p => ?_, thin_of_far C (Bdl.inf b b') fun η p => ?_⟩ <;>
    filter_upwards [far_le n h, far_le n h', rk_le_far C n (Bdl.sup b b') p, rk_le_far C n (Bdl.inf b b') p] with q _ _ _ _ <;>
    linarith [sub (C.K w (probe C q))]

end FiniteCoverTheory.Converse.Global
