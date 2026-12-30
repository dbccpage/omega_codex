import Gln.GaussianModel.AllRanks.Limit.TameDivisors

namespace Grand.Limit
open RCLike
variable {P 𝕜 : Type} [Divisors P] [RCLike 𝕜] {ι : Type*} {R M M' : ι → ℝ}

omit [Divisors P] in
theorem isOperation_sq_div {u E : P → ℝ} {M : ℝ} (h0 : ∀ p, 0 ≤ E p) (h : ∀ p, |u p| ≤ M * E p) :
    IsOperation ((|M| + 1) ^ 2) ![u, E] fun p => u p ^ 2 / E p := fun p => by
  have z (p) (e : E p = 0) : u p = 0 := by simpa [e] using h p
  have b : |u p / E p| ≤ |M| := by
    rw [abs_div, abs_of_nonneg (h0 p)]
    exact div_le_of_le_mul₀ (h0 p) (abs_nonneg _) ((h p).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (h0 p)))
  refine ⟨![2 * (u p / E p), -(u p / E p) ^ 2], Fin.forall_fin_two.2 ?_, ?_, fun q => ?_⟩ <;>
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [abs_mul, abs_two, abs_neg, abs_pow]; constructor <;> nlinarith [abs_nonneg (u p / E p)]
  · by_cases e : E p = 0; · simp [e]
    field_simp; ring
  · obtain e | e := (h0 q).eq_or_lt; · simp [← e, z q e.symm]
    rw [le_div_iff₀ e]; linarith [sq_nonneg (u q - u p / E p * E q)]

theorem BoundedTame.sq_div {u E : ι → P → ℝ} (hu : BoundedTame R u) (hE : BoundedTame R E) (h0 : ∀ i p, 0 ≤ E i p) (hM : Bounded R M)
    (b : ∀ i p, |u i p| ≤ M i * E i p) : BoundedTame R fun i p => u i p ^ 2 / E i p :=
  .operation (u := ![u, E]) (fun i => by convert isOperation_sq_div (h0 i) (b i) using 1; ext a : 1; fin_cases a <;> rfl)
    ((hM.abs.add (.const 1)).pow 2) (Fin.forall_fin_two.2 ⟨hu, hE⟩)

theorem BoundedTame.coe {u : ι → P → ℝ} (h : BoundedTame R u) : BoundedTame R fun i p => (u i p : 𝕜) := h.map (ofRealLI (K := 𝕜)).toLinearMap

theorem BoundedTame.mul_div {u v : ι → P → 𝕜} {E : ι → P → ℝ} (hu : BoundedTame R u) (hv : BoundedTame R v) (hE : BoundedTame R E)
    (h0 : ∀ i p, 0 ≤ E i p) (hM : Bounded R M) (hM' : Bounded R M') (bu : ∀ i p, ‖u i p‖ ≤ M i * E i p) (bv : ∀ i p, ‖v i p‖ ≤ M' i * E i p) :
    BoundedTame R fun i p => u i p * v i p / E i p := by
  have key (l l' : 𝕜 →ₗ[ℝ] ℝ) (h : ∀ x, |l x| ≤ ‖x‖) (h' : ∀ x, |l' x| ≤ ‖x‖) : BoundedTame R fun i p => ((l (u i p) * l' (v i p) / E i p : ℝ) : 𝕜) := by
    have b (i p) : |l (u i p)| + |l' (v i p)| ≤ (M i + M' i) * E i p := by linarith [h (u i p), h' (v i p), bu i p, bv i p]
    have a₁ := ((hu.map l).add (hv.map l')).sq_div hE h0 (hM.add hM') fun i p => (abs_add_le _ _).trans (b i p)
    have a₂ := ((hu.map l).sub (hv.map l')).sq_div hE h0 (hM.add hM') fun i p => (abs_sub _ _).trans (b i p)
    exact .coe (((a₁.sub a₂).mul (.const 4⁻¹)).congr fun i p => by ring)
  refine (((key reLm reLm abs_re_le_norm abs_re_le_norm).add (((key reLm imLm abs_re_le_norm abs_im_le_norm).add
    (key imLm reLm abs_im_le_norm abs_re_le_norm)).mul (.const I))).add ((key imLm imLm abs_im_le_norm abs_im_le_norm).mul (.const (I ^ 2)))).congr fun i p => ?_
  conv_rhs => rw [← re_add_im (u i p), ← re_add_im (v i p)]
  simp only [reLm_coe, imLm_coe]; push_cast; ring

theorem Tame.mul_div {u v : P → 𝕜} {E : P → ℝ} {M M' : ℝ} (hu : Tame u) (hv : Tame v) (hE : Tame E) (h0 : ∀ p, 0 ≤ E p)
    (bu : ∀ p, ‖u p‖ ≤ M * E p) (bv : ∀ p, ‖v p‖ ≤ M' * E p) : Tame fun p => u p * v p / E p :=
  ((hu.bounded (R := fun _ : Unit => 0)).mul_div hv.bounded hE.bounded (fun _ => h0) (.const M) (.const M') (fun _ => bu) fun _ => bv).tame ()

end Grand.Limit

namespace Grand.Label
open Limit
variable {P 𝕜 : Type} [Divisors P] [RCLike 𝕜] {ι : Type*} {R : ι → ℝ}

structure Supported (E : P → ℝ) (D : P → 𝕜) : Prop where
  tame : Tame D
  le : ∃ M, ∀ p, ‖D p‖ ≤ M * E p

structure BoundedSupported (R : ι → ℝ) (E : ι → P → ℝ) (D : ι → P → 𝕜) : Prop where
  tame : BoundedTame R D
  le : ∃ M, Bounded R M ∧ ∀ i p, ‖D i p‖ ≤ M i * E i p

namespace BoundedSupported
variable {E : ι → P → ℝ} {D w : ι → P → 𝕜}

theorem supported (h : BoundedSupported R E D) (i : ι) : Supported (E i) (D i) := ⟨h.tame.tame i, let ⟨M, _, l⟩ := h.le; ⟨M i, l i⟩⟩

theorem label (h : BoundedSupported R E D) (hE : BoundedTame R E) (h0 : ∀ i p, 0 ≤ E i p) (hw : BoundedSupported R E fun i p => w i p * E i p) :
    BoundedSupported R E fun i p => w i p * D i p := by
  obtain ⟨M, hM, l⟩ := h.le
  obtain ⟨M', hM', l'⟩ := hw.le
  have z (i p) (e : E i p = 0) : D i p = 0 := by simpa [e] using l i p
  refine ⟨(hw.tame.mul_div h.tame hE h0 hM' hM l' l).congr fun i p => ?_, _, hM'.mul hM, fun i p => ?_⟩ <;> obtain e | e := (h0 i p).eq_or_lt
  · simp [z i p e.symm]
  · have : (E i p : 𝕜) ≠ 0 := by simpa using e.ne'
    field_simp
  · simp [← e, z i p e.symm]
  have : ‖w i p‖ ≤ M' i := le_of_mul_le_mul_right (by simpa [abs_of_pos e] using l' i p) e
  rw [norm_mul, mul_assoc]; exact mul_le_mul this (l i p) (norm_nonneg _) ((norm_nonneg _).trans this)

theorem of_majorant (h : BoundedTame R D) : BoundedSupported R (fun _ => majorant) D := ⟨h, h.size⟩

end BoundedSupported

theorem bounded_mul {D w : ι → P → ℝ} (hw : BoundedTame R fun i p => w i p * majorant p) (h : BoundedTame R D) : BoundedTame R fun i p => w i p * D i p :=
  ((BoundedSupported.of_majorant h).label tame_majorant.bounded (fun _ p => (majorant_pos p).le) (.of_majorant hw)).tame

theorem tame_mul {D w : P → ℝ} (hw : Tame fun p => w p * majorant p) (h : Tame D) : Tame fun p => w p * D p :=
  (bounded_mul (R := fun _ : Unit => 0) (w := fun _ => w) hw.bounded h.bounded).tame ()

namespace Supported
variable {E : P → ℝ} {D D' w : P → 𝕜}

theorem bounded (h : Supported E D) : BoundedSupported R (fun _ => E) fun _ => D := ⟨h.tame.bounded, let ⟨M, l⟩ := h.le; ⟨_, .const M, fun _ => l⟩⟩

theorem eq_zero (h : Supported E D) {p : P} (e : E p = 0) : D p = 0 := let ⟨_, l⟩ := h.le; by simpa [e] using l p

theorem self (hE : Tame E) (h0 : ∀ p, 0 ≤ E p) : Supported E E := ⟨hE, 1, fun p => by simp [abs_of_nonneg (h0 p)]⟩

theorem of_le {𝕜' : Type} [RCLike 𝕜'] {D' : P → 𝕜'} (h : Supported E D) (t : Tame D') (l : ∀ p, ‖D' p‖ ≤ ‖D p‖) : Supported E D' :=
  ⟨t, h.le.imp fun _ b p => (l p).trans (b p)⟩

protected theorem congr (h : Supported E D) (e : ∀ p, D p = D' p) : Supported E D' := funext e ▸ h

protected theorem add (h : Supported E D) (h' : Supported E D') : Supported E fun p => D p + D' p :=
  let ⟨M, l⟩ := h.le; let ⟨M', l'⟩ := h'.le; ⟨h.tame.add h'.tame, M + M', fun p => by linarith [norm_add_le (D p) (D' p), l p, l' p]⟩

protected theorem mul (h : Supported E D) (c : 𝕜) : Supported E fun p => c * D p :=
  let ⟨M, l⟩ := h.le; ⟨h.tame.mul c, ‖c‖ * M, fun p => by rw [norm_mul, mul_assoc]; gcongr; exact l p⟩

protected theorem neg (h : Supported E D) : Supported E fun p => -D p := h.of_le h.tame.neg fun _ => (norm_neg _).le

protected theorem sub (h : Supported E D) (h' : Supported E D') : Supported E fun p => D p - D' p := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

protected theorem ofReal {D : P → ℝ} (h : Supported E D) : Supported E fun p => (D p : ℂ) := h.of_le h.tame.ofReal (by simp)

protected theorem re {D : P → ℂ} (h : Supported E D) : Supported E fun p => (D p).re := h.of_le h.tame.re fun _ => Complex.abs_re_le_norm _

protected theorem im {D : P → ℂ} (h : Supported E D) : Supported E fun p => (D p).im := h.of_le h.tame.im fun _ => Complex.abs_im_le_norm _

theorem label (h : Supported E D) (hE : Tame E) (h0 : ∀ p, 0 ≤ E p) (hw : Supported E fun p => w p * E p) : Supported E fun p => w p * D p :=
  ((h.bounded (R := fun _ : Unit => 0)).label (w := fun _ => w) hE.bounded (fun _ => h0) hw.bounded).supported ()

end Supported
end Grand.Label
