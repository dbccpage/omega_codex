import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Subobjects.SumIntersectionRanks
import Gln.GaussianModel.Ramanujan.Stability.Straightening.Main
import Gln.GaussianModel.Ramanujan.Stability.Rigidity

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Straightening

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ τ : Stability D} {Z : D → ℂ} {κ B φ : ℝ}

def Ahead (σ : Stability D) (Z : D → ℂ) (κ : ℝ) : Prop := ∃ w > 0, ∀ θ E, σ.Between (θ - w) θ E → κ * σ.mass E ≤ re θ (Z E)

def sectorAngle (κ B : ℝ) : ℝ := (arccos (κ / (2 * B)) + π / 2) / 2

theorem sectorAngle_mem (p : 0 < κ) (l : κ ≤ B) : sectorAngle κ B ∈ Ico 0 (π / 2) := by
  have := arccos_lt_pi_div_two.2 (div_pos p (show 0 < 2 * B by linarith)); have := arccos_nonneg (κ / (2 * B))
  unfold sectorAngle; constructor <;> angles

theorem Ahead.exists (h : Ahead σ Z κ) (c : σ.Complete σ.mass) (add : TriAdditive Z) (p : 0 < κ) (l : κ ≤ B) (bd : ∀ E, ‖Z E‖ ≤ B * σ.mass E) :
    ∃ τ : Stability D, τ.Z = Z ∧ σ.Turns τ.toSlicing id (sectorAngle κ B) := by
  obtain ⟨w₀, pos, h⟩ := h
  have B0 : 0 < 2 * B := by linarith
  have lt := arccos_lt_pi_div_two.2 (div_pos p B0); have nn := arccos_nonneg (κ / (2 * B))
  have hc : 2 * B * cos (arccos (κ / (2 * B))) = κ := by
    rw [cos_arccos (by linarith [div_pos p B0]) ((div_le_one B0).2 (by linarith)), mul_div_cancel₀ _ B0.ne']
  unfold sectorAngle
  generalize arccos (κ / (2 * B)) = φ at *
  have hs : 1 / 2 ≤ sin φ := by
    have : cos φ ≤ 1 / 2 := by nlinarith
    nlinarith [sin_sq_add_cos_sq φ, sin_nonneg_of_nonneg_of_le_pi nn (by angles), cos_nonneg_of_mem_Icc (x := φ) ⟨by angles, by angles⟩]
  have small (E) : σ.mass ((𝟭 D).obj E) ≤ (2 * B)⁻¹ * (2 * B * σ.mass E) := (inv_mul_cancel_left₀ B0.ne' _).ge
  let S : Sketch D :=
  { ρ := σ, μ := fun E => 2 * B * σ.mass E, Z := Z, φ := φ
    complete := c.of_le ⟨fun t => by grw [σ.isNorm.1 t, mul_add], by simp, by simp [B0.ne', σ.mass_eq_zero, -mul_eq_zero, mul_eq_zero_iff_left]⟩ small fun _ => le_rfl
    additive := add
    nonneg := nn
    lt := lt
    norm_le E := by nlinarith [bd E, σ.mass_nonneg E]
    le_re {θ w E} b k := by
      rcases le_total w 0 with o | o
      · simp [σ.mass_zero (b.isZero), add.zero b.isZero]
      refine Between.induction (P := fun E => 2 * B * σ.mass E * cos (w + φ) ≤ re θ (Z E)) pos (by angles) (fun s t E _ _ _ _ b => ?_)
        (fun _ A E Q t x y => by rw [σ.mass_cuts t, add t.1, re_add]; linarith) b
      have u : |θ - t| ≤ w := abs_le.2 ⟨by angles, by angles⟩
      have c₁ : cos w ≤ cos (θ - t) := cos_abs (θ - t) ▸ cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by angles) u
      have s₁ : |sin (θ - t)| ≤ sin w := abs_le.2 ⟨sin_neg w ▸ sin_le_sin_of_le_of_le_pi_div_two (by angles) (by angles) (by angles),
        sin_le_sin_of_le_of_le_pi_div_two (by angles) (by angles) (by angles)⟩
      have c₀ := cos_nonneg_of_mem_Icc (x := w) ⟨by angles, by angles⟩
      have s₀ := (abs_nonneg _).trans s₁
      have x := mul_le_mul c₁ (h t E b.mono) (mul_nonneg p.le (σ.mass_nonneg E)) (c₀.trans c₁)
      have y := neg_le_of_abs_le ((abs_mul ..).trans_le (mul_le_mul s₁ ((abs_re_le (θ := t + π / 2)).trans (bd E)) (abs_nonneg _) s₀))
      have z := mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg B0.le (σ.mass_nonneg E)) s₀)
      rw [← add_sub_cancel t θ, re_angle, cos_add]; rw [← hc] at x; linarith }
  have cp : 0 < cos ((φ + 3 * (π / 2)) / 4) := cos_pos_of_mem_Ioo ⟨by angles, by angles⟩
  have W θ : S.Window θ :=
  { P := _, Q := _, β := (φ + π / 2) / 2, γ := (φ + 3 * (π / 2)) / 4, r := fun E => 2 * B / cos ((φ + 3 * (π / 2)) / 4) * σ.proj θ E
    lt := show φ < _ by angles
    nonneg := by angles
    le := by angles
    closedP := (σ.closed_below (θ + (φ + π / 2) / 2)).comap (U := 𝟭 D) (inv_pos.2 B0) small
    closedQ := (σ.closed_above (θ - (φ + π / 2) / 2)).comap (U := 𝟭 D) (inv_pos.2 B0) small
    of_below h := h
    of_above h _ _ := h.mono
    below h := h.mono
    above h := h _ (by angles)
    additive := (σ.proj_additive θ).const_mul _
    le_r {E} h := show 2 * B * σ.mass E ≤ _ by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left ((le_div_iff₀ cp).2 (σ.mass_mul_cos_le h (by angles))) B0.le }
  exact ⟨S.stability W, rfl, S.turns W (show φ < _ by angles)⟩

theorem Ahead.le_mass (h : Ahead σ τ.Z κ) (p : 0 ≤ κ) (turns : σ.Turns τ.toSlicing id φ) (m : φ ∈ Ico 0 (π / 2)) (E : D) : κ * σ.mass E ≤ 2 * τ.mass E := by
  obtain ⟨⟨w, pos, h⟩, _, _⟩ := And.intro h m
  obtain ⟨ψ, _, _⟩ := exists_between ‹φ < π / 2›
  have tp : 0 < tan ψ := tan_pos_of_pos_of_lt_pi_div_two (by angles) ‹_›
  obtain ⟨v, v0, _, v1⟩ : ∃ v > 0, v ≤ ψ - φ ∧ v ≤ 1 / tan ψ := ⟨_, lt_min (by angles) (by positivity), min_le_left .., min_le_right ..⟩
  refine τ.le_mass_of_thin (φ := fun E => κ * σ.mass E) v0 (fun _ _ _ _ t => by grw [σ.isNorm.le_add t.1, mul_add]) (fun θ E b => ?_) E
  have b' : σ.Between _ _ E := turns.symm.between b
  have nn (t) : 0 ≤ τ.proj (θ + π / 2) (σ.lo t E) :=
    τ.proj_nonneg ⟨(σ.isExt t E).above₁ b.1.mono (turns.above (b'.1.hi t)), (turns.below (b'.2.lo t)).mono⟩
  have key (k : ℕ) (t) (l : t < π / 2) (le : t ≤ -φ + k * w) :
      κ * σ.mass (σ.lo (θ + t) E) ≤ τ.proj θ (σ.lo (θ + t) E) + tan t * τ.proj (θ + π / 2) (σ.lo (θ + t) E) := by
    have low {t} (l : t ≤ -φ) : κ * σ.mass (σ.lo (θ + t) E) ≤ τ.proj θ (σ.lo (θ + t) E) + tan t * τ.proj (θ + π / 2) (σ.lo (θ + t) E) := by
      have z : IsZero (σ.lo (θ + t) E) := isZero_lo.2 b'.1.mono
      simp [σ.mass_zero z, (τ.proj_additive _).zero z]
    induction k generalizing t with
    | zero => exact low (by simpa using le)
    | succ k ih =>
      obtain c | c := le_total t (-φ); exact low c
      obtain ⟨s, _, _, st, _⟩ : ∃ s, t - w ≤ s ∧ -φ ≤ s ∧ s ≤ t ∧ s ≤ -φ + k * w :=
        ⟨_, le_max_left .., le_max_right .., max_le (by angles) c, max_le (by push_cast at le; angles) (le_add_of_nonneg_right (by positivity))⟩
      have T := σ.cuts_lo (show θ + s ≤ θ + t by angles) E
      have x := (h (θ + t) _ (σ.between_slice (θ + s) (θ + t) E).mono).trans_eq (re_angle t)
      have cp : 0 < cos t := cos_pos_of_mem_Ioo ⟨by angles, l⟩
      have y : κ * σ.mass (σ.slice (θ + s) (θ + t) E) ≤ τ.proj θ (σ.slice (θ + s) (θ + t) E) + tan t * τ.proj (θ + π / 2) (σ.slice (θ + s) (θ + t) E) := by
        refine le_of_mul_le_mul_left (((mul_le_of_le_one_left (mul_nonneg p (by simp)) (cos_le_one t)).trans x).trans_eq ?_) cp
        rw [← tan_mul_cos cp.ne']; simp only [re, Stability.proj]; ring
      rw [σ.mass_cuts T, τ.proj_additive _ T.1, τ.proj_additive _ T.1]
      linarith [ih s (by angles) ‹_›, mul_le_mul_of_nonneg_right (strictMonoOn_tan.monotoneOn ⟨by angles, by angles⟩ ⟨by angles, l⟩ st) (nn (θ + s))]
  obtain ⟨k, big⟩ := exists_nat_ge ((ψ + φ) / w)
  have e := (b'.2.mono (θ := θ + ψ)).loIso
  have := key k ψ ‹_› (by linarith [(div_le_iff₀ pos).1 big])
  rw [σ.mass_iso e, (τ.proj_additive _).iso e, (τ.proj_additive _).iso e, ← τ.rk_eq_proj (θ := θ + π / 2) b.mono] at this
  grw [this, τ.proj_le, τ.norm_Z_le, rk_le_of_below τ (θ := θ + π / 2) b.2 (v0.le.trans v1)]
  exact le_of_eq (by field_simp; ring)

end FormsAsCovers.Hall.Angles.Regular
