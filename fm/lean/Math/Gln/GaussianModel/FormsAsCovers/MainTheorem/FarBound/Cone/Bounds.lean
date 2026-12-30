import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.ThinRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.BezoutCones

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Tiles Submodule
open scoped ENNReal

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r T n m k t b : ℕ} {D₀ : S.Excess} {f s D E G : P → ℝ} {Γ : Grid K F} {X : Cross S f} {M o : ℝ}

variable (X) in
def Cross.Under (t : ℕ) (D : P → ℝ) : Prop := D ∈ S.cone ∧ t • X.A - D ∈ S.cone

namespace Cross.Under

theorem add (h : X.Under t D) (k : X.Under n E) : X.Under (t + n) (D + E) := ⟨add_mem h.1 k.1, S.congr (add_mem h.2 k.2)⟩

theorem smul (h : X.Under 1 D) (n : ℕ) : X.Under n (n • D) := ⟨nsmul_mem h.1 n, S.congr (nsmul_mem h.2 n)⟩

theorem mono (h : X.Under t D) (l : t ≤ n) : X.Under n D := by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l; exact ⟨h.1, S.congr (add_mem h.2 (nsmul_mem X.mem k))⟩

theorem chart (n : ℕ) : X.Under n (n • X.A) := ⟨nsmul_mem X.mem n, by simp⟩

theorem dot_le (h : X.Under t D) (k : X.Under n E) (l : S.dot X.A X.A ≤ M) : S.dot D E ≤ t * n * M := by
  have a := S.nonneg h.2 k.1; have b := S.nonneg (nsmul_mem X.mem t) k.2
  simp only [← Nat.cast_smul_eq_nsmul ℝ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at a b
  grw [← l]; linarith

theorem square_le (h : X.Under t D) (l : D₀.lower (t • X.A) ≤ o) : D₀.square D ≤ S.dot D D + 2 * o := by grw [D₀.le, D₀.mono h.1 h.2, l]

end Cross.Under

theorem Cross.lower_mono (X : Cross S f) (l : t ≤ n) : D₀.lower (t • X.A) ≤ D₀.lower (n • X.A) := have h := (Cross.Under.chart (X := X) t).mono l; D₀.mono h.1 h.2

variable (B : Bundle S r D₀) (off : D₀.lower (b • X.A) ≤ o)
include off

theorem Cross.Under.size_le (h : X.Under b E) : B.G (B.row E) ⊥ ≤ .ofReal ((S.dot E E / 2 + o) * B.u) :=
  (B.small h.1).trans (ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_left (h.square_le off) B.pos.le]))

theorem Cross.Under.gap_le (h : X.Under b E) (m : D ∈ S.cone) (l : D ≤ E) : B.G (B.row E) (B.row D) ≤ .ofReal (((S.dot E E - S.dot D D) / 2 + o) * B.u) :=
  (B.gauge_rows m h.1 l).trans (ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_left (h.square_le off) B.pos.le]))

theorem Cross.Carries.cone_le [Serves K F] (h : X.Carries Γ s) (flat : G ∈ X.flat) {c μ x} (cheap : HasBoundedFibreZeros Γ T n c μ) (eq : X.poles r k + T • s + m • f = E) (a : X.Under b E)
    (a' : X.Under b (E + n • f)) (first : S.dot s E ≤ x) (second : S.dot E E / 2 ≤ T * x) :
    cone B.G (B.φ c) (X.hi B G) (X.lo B k m G) ≤ .ofReal ((μ * x + n * S.dot E f + 3 * o) * B.u) := by
  have mf := X.fast.1; have u0 := B.pos; have x0 := (S.nonneg h.mem a.1).trans first; have f0 := S.nonneg a.1 mf
  have o0 : 0 ≤ o := (D₀.nonneg (nsmul_mem X.mem b)).trans off
  have more := le_add_of_nonneg_right (a := E) (nsmul_nonneg X.fast.2.2.1 n)
  refine (Cross.twist_le B (((B.natural_loc _).map c).sup (X.natural_lo B)) (fun _ n => sup_le_sup (map_mono (B.loc_le _ n)) (X.lo_le_lo B n)) (fun _ => le_sup_right) flat).trans ?_
  obtain ⟨κ, ν, cols, one, le⟩ := cheap
  have raises : B.G (B.row E) ((B.row (E + n • f)).comap (B.φ c)) ≤ .ofReal ((κ * x + ν * o) * B.u) := by
    clear one le
    induction cols with
    | zero => simp [Gauge.eq_zero]
    | @add c κ ν y t e cols l i ih =>
    obtain ⟨-, κ0, ν0⟩ := cols.mem
    have up := sub_le_self E (nsmul_nonneg h.nonneg t)
    have step : B.G (B.row E) (B.row (E - t • s)) ≤ .ofReal ((t * x + o) * B.u) := by
      refine (a.gap_le B off (S.congr (add_mem (add_mem (X.poles_mem (r := r) (n := k)) (nsmul_mem h.mem (T - t))) (nsmul_mem mf m)) (by rw [sub_nsmul s l, ← eq]; module)) up).trans ?_
      gcongr; grw [← first]
      simp only [← Nat.cast_smul_eq_nsmul ℝ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, S.comm E s]
      linarith [mul_nonneg (sq_nonneg (t : ℝ)) (S.nonneg h.mem h.mem)]
    have := (B.corner a.1 up e).trans (mul_le_mul' le_rfl step)
    rw [B.G.map_left] at this
    refine (B.G.anti_right fun v o => ?_).trans ((B.G.inf_le_add ..).trans ((add_le_add ih this).trans_eq ?_))
    · rw [mem_comap, map_add, map_mul]
      exact add_mem o.1 (B.congr (by module) (B.keeps _ (add_mem (nsmul_mem h.mem t) (nsmul_mem mf n)) (h.sec _ _ i) ⟨_, o.2, rfl⟩))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have rest := sub_nonneg.2 (rank_le_one c)
  have ker : B.G (B.row E ⊓ (B.φ c).ker) ⊥ ≤ .ofReal ((T * x + o) * B.u * (1 - ‖c‖)) :=
    (ENNReal.le_ofReal_iff_toReal_le (B.ne_top a.1 inf_le_left _) (by positivity)).2 (((B.full _).ker_le (B.ne_top a.1 le_rfl _) c).trans
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity) ((a.size_le B off).trans (by gcongr))) rest))
  refine (B.G.mono_left (Cross.layer_spans B k m)).trans ((gauge_sup_le le_sup_right).trans ((B.G.mono
    (B.mono (((add_le_add (le_add_of_nonneg_right (nsmul_nonneg h.nonneg T)) le_rfl).trans_eq eq).trans more))
    (le_sup_of_le_left (map_mono (B.row_le_loc _ ((r + 1) ^ 2 * (k + 1 + 1) + T + m) ?_)))).trans ((coker_le B.G (B.φ c) (B.mono more) (B.ne_top a'.1 le_rfl _)).trans ?_)))
  · grw [← eq, nsmul_le_nsmul_right h.le T, nsmul_le_nsmul_right X.fast.2.2.2 m, Cross.poles]; exact le_of_eq (by module)
  obtain ⟨-, κ0, ν0⟩ := cols.mem
  grw [a'.gap_le B off a.1 more, raises, ker, X.dot_long, add_sub_cancel_left, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), one, ← le]
  exact ENNReal.ofReal_le_ofReal (by linarith [(by positivity : 0 ≤ o * B.u * ‖c‖)])

end FormsAsCovers.Summit.Far.Boxes
