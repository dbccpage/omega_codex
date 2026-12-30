import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.Statement
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaComparison
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {χ : Fv F v → ℂ} {ψ : AddChar (Fv F v) Circle} {ρ τ : Rp (GLv (Fin 1) v)}
def Ch (ρ : Rp (GLv (Fin 1) v)) (χ : Fv F v → ℂ) : Prop := (∃ y : ρ.Y, y ≠ 0) ∧ ∀ g y, ρ.π g y = χ g.val.det • y
theorem exists_quasiCharacter_isCharacterIsotypic (g : ρ.Good) : ∃ χ, IsQuasiCharacter₃ χ ∧ Ch ρ χ := by
  obtain ⟨ω, -, e, he⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one g
  let χ : Fv F v → ℂ := fun x => if h : x = 0 then 0 else ω (Units.mk0 x h)
  have u : ∀ a : (Fv F v)ˣ, χ a = ω a := fun a => by simp [χ]
  obtain ⟨y, y0⟩ := @exists_ne _ g.2.1 0
  have c : ∀ k y, ρ.π k y = χ k.val.det • y := fun k y => by
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [← he, ← map_smul, ← GeneralLinearGroup.val_det_apply, u]; rfl
  refine ⟨χ, ⟨fun x y => ?_, by simpa using u 1, by simp [χ], ?_⟩, ⟨y, y0⟩, c⟩
  · by_cases hx : x = 0
    · simp [χ, hx]
    by_cases hy : y = 0
    · simp [χ, hy]
    simpa using (u (Units.mk0 x hx * Units.mk0 y hy)).trans (by rw [map_mul, Units.val_mul, ← u, ← u]; rfl)
  have ct : Continuous (GeneralLinearGroup.scalar (Fin 1) : (Fv F v)ˣ → GLv (Fin 1) v) :=
    Continuous.units_map _ (continuous_matrix fun i j => by
      simpa [Subsingleton.elim i 0, Subsingleton.elim j 0] using continuous_id')
  have := (ct.tendsto' 1 1 (map_one _)).eventually (LocalHarmonicAnalysis.Jac.smooth_iff.1 g.1 y)
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, eventually_comap] at this
  obtain ⟨ε, e0, H⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨min (ε / 2) 2⁻¹, by positivity, (min_le_right _ _).trans_lt (by norm_num), fun x hx => ?_⟩
  have x1 := norm_one_of (hx.trans_lt ((min_le_right _ _).trans_lt (by norm_num)))
  have := H (y := x) (by rw [dist_eq_norm]; exact (hx.trans (min_le_left _ _)).trans_lt (by linarith))
    (Units.mk0 x (by rintro rfl; simp at x1)) rfl
  rw [c] at this
  exact smul_left_injective ℂ y0 (by simpa [GeneralLinearGroup.scalar] using this)
theorem Ch.wh (h : Ch ρ χ) {W} : W ∈ Wh ρ ψ ↔ ∃ c : ℂ, W = fun g => c * χ g.val.det := by
  refine ⟨fun ⟨Λ, _, y, e⟩ => ⟨Λ y, by simp [e, h.2, mul_comm]⟩, fun ⟨c, e⟩ => ?_⟩
  obtain ⟨y, y0⟩ := h.1
  obtain ⟨Λ, l⟩ := Module.Projective.exists_dual_eq_one ℂ y0
  exact ⟨c • Λ, fun u hu y => by simp [eq_one_of_unitriangular_fin_one hu, supA], y, by simp [e, h.2, l, mul_comm]⟩
theorem Ch.dual (h : Ch ρ χ) {χ'} (h' : Ch τ χ') (d : IsDual τ ρ) : Ch τ fun x => (χ x)⁻¹ := by
  obtain ⟨B, b0, b⟩ := d
  refine ⟨h'.1, fun g y => (h'.2 g y).trans (congrArg (· • y) (eq_inv_of_mul_eq_one_left (by_contra fun n => b0 ?_)))⟩
  ext y y'
  have := b g y y'
  simp only [h.2, h'.2, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.1 (show (χ' g.val.det * χ g.val.det - 1) * B y y' = 0 by linear_combination this)).resolve_left
    (sub_ne_zero.2 n)
theorem lev_iff {a : GLv (Fin 1) v} {h : Sp 0 (Fv F v)} {l : G2 v} : Lev a h l ↔ l = mm a.val.det a.det_ne_zero := by
  refine ⟨fun ⟨x, y, _⟩ => ?_, fun e => ⟨mem_levi_iff_offDiagonal_eq_zero.2 (by simp [e, mm]), fun i j => ?_, fun x => by rcases x with x | x <;> exact x.elim0⟩⟩
  · have a1 : ga l = a.val.det := (y 0 0).trans (det_fin_one _).symm
    have := gdet l
    rw [(mem_levi_iff_offDiagonal_eq_zero.1 x).1, a1, zero_mul, sub_zero] at this
    exact ext_of_four_entries_eq a1 (mem_levi_iff_offDiagonal_eq_zero.1 x).1 (mem_levi_iff_offDiagonal_eq_zero.1 x).2 (eq_inv_of_mul_eq_one_right this)
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, e]; exact det_fin_one _
theorem sec_iff (q : IsQuasiCharacter₃ χ) (h : Ch ρ χ) {w : G2 v} {z : ℂ} {f : G2 v → ℂ} : f ∈ Sec (n := 0) ψ ρ ⊤ w z ↔
    FSmooth f ∧ (∀ x g, f (nn x * g) = f g) ∧ ∀ t h g, f (w * mm t h * w⁻¹ * g) = χ t * (‖t‖ : ℂ) ^ z * f g := by
  refine and_congr Iff.rfl (and_congr ⟨fun H x => H _ (upperUnipotent_mem_unipotent x), fun H u hu g => by rw [mem_unipotent_iff_eq_upperUnipotent.1 hu]; exact H _ _⟩
    ⟨fun H t t0 g => ?_, fun H g => ⟨fun p => f g * χ p.1.val.det,
      Submodule.subset_span ⟨_, h.wh.2 ⟨f g, rfl⟩, 1, trivial, by funext p; simp⟩, fun a h l L => ?_⟩⟩)
  · obtain ⟨W, hW, e⟩ := H g
    obtain ⟨c, rfl⟩ : ∃ c : ℂ, W = fun p => c * χ p.1.val.det := by
      clear e
      induction hW using Submodule.span_induction with
      | mem W hW =>
        obtain ⟨_, a, W₂, -, rfl⟩ := hW
        obtain ⟨c, rfl⟩ := h.wh.1 a
        refine ⟨c * W₂ 1, funext fun p => ?_⟩
        rw [show p.2 = 1 from Subtype.ext (Matrix.ext fun x => by rcases x with x | x <;> exact x.elim0)]; ring
      | zero => exact ⟨0, by funext; simp⟩
      | add _ _ _ _ a b => obtain ⟨c, rfl⟩ := a; obtain ⟨d, rfl⟩ := b; exact ⟨c + d, by funext; simp [add_mul]⟩
      | smul r _ _ a => obtain ⟨c, rfl⟩ := a; exact ⟨r * c, by funext; simp [mul_assoc]⟩
    have e1 : f (w * 1 * w⁻¹ * g) = _ := e 1 1 1 (lev_iff.2 (by apply ext_of_four_entries_eq <;> simp [mm]))
    have e2 : f (w * mm t t0 * w⁻¹ * g) = _ := e (dg fun _ => Units.mk0 t t0) 1 _ (lev_iff.2 (by simp [dg]))
    rw [mul_one, mul_inv_cancel, one_mul] at e1
    rw [e2, e1]; simp [dg, q.one]; ring
  · rw [lev_iff.1 L]; exact (H _ _ g).trans (by ring)
theorem ps_iff {κ} (q : IsQuasiCharacter₃ κ) {f : G2 v → ℂ} : f ∈ PS κ ↔
    FSmooth f ∧ (∀ x g, f (nn x * g) = f g) ∧ ∀ t h g, f (mm t h * g) = κ t * f g :=
  ⟨fun h => ⟨h.1, fun x g => by rw [h.2 (nn x * g) g 1 one_ne_zero (by simp [nn]) (by simp [nn]), q.one, one_mul],
    fun t t0 g => h.2 _ _ t t0 (by simp [mm, t0]) (by simp [mm, t0])⟩, fun h => ps_of h.1 h.2.1 h.2.2⟩
abbrev ks (χ : Fv F v → ℂ) (s : ℂ) (x : Fv F v) : ℂ := χ x * (‖x‖ : ℂ) ^ (s - 1)
theorem sections_eq_principalSeries_of_isotypic (q : IsQuasiCharacter₃ χ) (h : Ch ρ χ) (s : ℂ) :
    Sec (n := 0) ψ ρ ⊤ 1 (s + ((0 : ℕ) + ((1 : ℕ) + 1) / 2)) = PS (up (ks χ s)) := Set.ext fun f => by
  refine (sec_iff q h).trans (Iff.trans (and_congr Iff.rfl (and_congr Iff.rfl
    (forall₃_congr fun t t0 g => ?_))) (ps_iff (q.tw _).up).symm)
  rw [one_mul, inv_one, mul_one, up, mul_assoc (χ t) _ (_ ^ 2), ← Complex.cpow_two, ← Complex.cpow_add _ _ (by simpa using t0)]
  congr! 4; push_cast; ring
theorem sec2 (q : IsQuasiCharacter₃ χ) (h : Ch ρ χ) (s : ℂ) :
    Sec (n := 0) ψ ρ ⊤ (w0 v 1 0) (s - ((0 : ℕ) + ((1 : ℕ) + 1) / 2)) = PS fun x => (ks χ s x)⁻¹ := Set.ext fun f => by
  have K : ∀ t t0, (ww v)⁻¹ * mm t t0 * (ww v)⁻¹⁻¹ = mm t⁻¹ (inv_ne_zero t0) := fun t t0 => by
    have := gb_ww_mul_gc_ww (v := v)
    apply ext_of_four_entries_eq <;> simp [mm, ww_antidiagonal] <;> grind
  have e : (s - ((0 : ℕ) + ((1 : ℕ) + 1) / 2)) = s - 1 := by push_cast; ring
  have : f ∈ Sec (n := 0) ψ ρ ⊤ (w0 v 1 0) (s - 1) ↔ f ∈ Sec (n := 0) ψ ρ ⊤ (ww v)⁻¹ (s - 1) :=
    Iff.of_eq (congrArg (fun w => f ∈ Sec (n := 0) ψ ρ ⊤ w (s - 1)) (inv_inv (w0 v 1 0)).symm)
  rw [e]
  refine this.trans ((sec_iff q h).trans (Iff.trans (and_congr Iff.rfl (and_congr Iff.rfl ?_)) (ps_iff (q.tw _).inv').symm))
  simp only [K]
  refine ⟨fun H t t0 g => ?_, fun H t t0 g => ?_⟩
  · simpa only [inv_inv, (q.tw (s - 1)).inv t] using H t⁻¹ (inv_ne_zero t0) g
  · simpa only [inv_inv, (q.tw (s - 1)).inv t] using H t⁻¹ (inv_ne_zero t0) g
theorem lcoef_eq (hc : Continuous ψ) (h1 : ψ ≠ 1) (q : IsQuasiCharacter₃ χ) (h : Ch ρ χ) {s : ℂ} (b : BoundedOnBalls (ks χ s))
    (n : LL ψ (ks χ s) ≠ 0) : lcoef (n := 0) ψ ρ ⊤ s = (ks χ s (gc (ww v)) * LL ψ (ks χ s))⁻¹ := by
  rw [lcoef, sections_eq_principalSeries_of_isotypic q h, sec2 q h]; exact coef hc h1 (q.tw _) b n
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {χ : Fv F v → ℂ} {ψ : AddChar (Fv F v) Circle} {ρ τ : Rp (GLv (Fin 1) v)}
open LocalHarmonicAnalysis.MirabolicRankinSelberg
def bl (ε : ℝ) (x : Fv F v) : ℂ := if ‖x - 2⁻¹‖ ≤ ε then 1 else 0
theorem lc_ite {X : Type} [TopologicalSpace X] {f : X → Fv F v} (c : Continuous f) {ε : ℝ} (e : ε ≠ 0) :
    IsLocallyConstant fun x => if ‖f x‖ ≤ ε then (1 : ℂ) else 0 :=
  (LocallyConstant.charFn ℂ ((isClopen_ball v ε e).preimage c)).isLocallyConstant
theorem integral_ball_indicator_mul {ε : ℝ} (f : Fv F v → ℂ) :
    ∫ x, bl ε x * f x ∂localFieldHaar v = ∫ z in {z | ‖z‖ ≤ ε}, f (z + 2⁻¹) ∂localFieldHaar v := by
  rw [← integral_add_right_eq_self _ (2⁻¹ : Fv F v), ← integral_indicator (meas_ball ε)]
  congr 1; funext x; simp [bl, Set.indicator]
theorem fourier_ball_indicator_eq {c : ℤ} (a : ∀ x, ‖x‖ ≤ qv v ^ c → ψ x = 1) (b : ∃ x, ‖x‖ ≤ qv v ^ (c + 1) ∧ ψ x ≠ 1) (j : ℤ) (y) :
    hat ψ (fun x : Fin 1 → Fv F v => bl (qv v ^ (-j)) (x 0)) y =
      (selfDualVolume₂ ψ * qv v ^ (-j) : ℝ) * ((if ‖y 0‖ ≤ qv v ^ (c + j) then 1 else 0) * ee ψ (y 0)) := by
  have q := residueCard_pos₃ v
  have := (measurePreserving_funUnique (localFieldHaar v) (Fin 1)).integral_comp' fun x => bl (qv v ^ (-j)) x * ψ (x * y 0)
  rw [hat, vectorVolume_eq_pi, pow_one, Complex.ofReal_mul, mul_assoc]
  refine congrArg _ (Eq.trans (by simp [dotProduct]; rfl) (this.trans ?_))
  rw [integral_ball_indicator_mul]
  simp only [add_mul, AddChar.map_add_eq_mul, Circle.coe_mul, integral_mul_const, ← mul_assoc]
  congr 1
  · split_ifs with h
    · rw [setIntegral_congr_fun (g := fun _ => 1) (meas_ball _) fun z hz => by
        rw [a _ (by rw [norm_mul]; exact (mul_le_mul hz h (norm_nonneg _) (by positivity)).trans (by
          rw [← zpow_add₀ q.ne']; simp))]; rfl]
      rw [setIntegral_const, measureReal_def, localVolume_ball, ENNReal.toReal_ofReal (zpow_pos q _).le, Complex.real_smul]
    · obtain ⟨x, x1, x2⟩ := b
      have y1 : qv v ^ (c + j + 1) ≤ ‖y 0‖ := not_lt.1 fun e => h ((norm_lt_zpow_iff _ _).1 e)
      have y0 := (zpow_pos q _).trans_le y1
      rw [mul_zero]
      simpa [mul_comm] using integral_char_ball (localFieldHaar v) (ψ.mulShift (y 0)) (y := x / y 0) (r := qv v ^ (-j)) (by
        rw [norm_div, div_le_iff₀ y0]
        refine x1.trans (le_trans (by rw [← zpow_add₀ q.ne']; ring_nf; rfl) (mul_le_mul_of_nonneg_left y1 (by positivity))))
        (by simpa [mul_div_cancel₀ _ (norm_pos_iff.1 y0)] using x2)
  · rw [ee, mul_comm]
theorem mem_whittaker_trivial_iff_const : ∀ W, W ∈ Wh (triv (GLv (Fin 1) v)) ψ ↔ ∃ c : ℂ, W = fun _ => c * 1 := fun _ =>
  Ch.wh (χ := fun _ => 1) ⟨⟨(1 : ℂ), one_ne_zero (α := ℂ)⟩, fun _ y => (one_smul ℂ y).symm⟩
theorem tilde_comp_det_rank_one (f : Fv F v → ℂ) : tilde (fun g : GLv (Fin 1) v => f g.val.det) = fun g => f g.val.det⁻¹ := funext fun g => by
  rw [LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.tilde_eq_antidiagonal_mul_inverseTranspose]; simp [invTranspose, Jn_val]
theorem eA1 (g : GLv (Fin 1) v) : (eA 1 _ ᵥ* g.val) 0 = g.val.det := by simp [eA, vecMul, dotProduct]
theorem qc_det {κ} (q : IsQuasiCharacter₃ κ) : Continuous fun g : GLv (Fin 1) v => κ g.val.det :=
  continuous_iff_continuousAt.2 fun g => (q.cont g.det_ne_zero).comp (f := fun g : GLv (Fin 1) v => g.val.det)
    det_cont.continuousAt
theorem cpow_q (a : ℤ) (s : ℂ) : ((qv v ^ a : ℝ) : ℂ) ^ s = Xs v s ^ (-a) := by
  rw [Xs, ← Complex.cpow_int_mul, ← Real.rpow_intCast, Complex.ofReal_cpow (residueCard_pos₃ v).le,
    ← Complex.cpow_mul _ (by simp [← Complex.ofReal_log (residueCard_pos₃ v).le, Real.pi_pos])
      (by simp [← Complex.ofReal_log (residueCard_pos₃ v).le, Real.pi_pos.le])]
  congr 1; push_cast; ring
theorem generic_of_isCharacterIsotypic (h : Ch ρ χ) (q : IsQuasiCharacter₃ χ) : AutomorphicRepresentationsGL.Generic ρ ψ := ⟨_, h.wh.2 ⟨1, rfl⟩, fun e => by
  simpa [q.one] using congrFun e 1⟩
theorem tate (hc : Continuous ψ) (h1 : ψ ≠ 1) (q : IsQuasiCharacter₃ χ) (g : τ.Good) (h : Ch τ fun x => (χ x)⁻¹) {Q Qd η}
    (L : HasPairLAndEpsilonFactors (triv (GLv (Fin 1) v)) τ ψ Q Qd η) : ∃ (c d : ℂ) (k : ℤ), d ≠ 0 ∧ ∀ᶠ s in lR,
      c * LL ψ (ks χ s) * Qd.eval (Xs v s) = d * Xs v s ^ k * Q.eval (Xs v (1 - s)) := by
  have tg : (triv (GLv (Fin 1) v)).Good := ⟨fun _ => by convert isOpen_univ; exact Set.eq_univ_of_forall fun _ => rfl, inferInstanceAs (Nontrivial ℂ),
    fun W _ => eq_bot_or_eq_top (α := Submodule ℂ ℂ) W⟩
  obtain ⟨c0, f, c1, hη⟩ := LocalHarmonicAnalysis.Ja.mono_LE tg g hc h1 ⟨_, (mem_whittaker_trivial_iff_const _).2 ⟨1, rfl⟩, fun e => by simpa using congrFun e 1⟩
    (generic_of_isCharacterIsotypic h q.inv') L
  rcases L with ⟨l, -⟩ | ⟨l, -⟩ | ⟨_, L⟩
  · exact absurd l (lt_irrefl _)
  · exact absurd l (lt_irrefl _)
  change LEpsilonFactorsOfEq _ τ ψ Q Qd η at L
  obtain ⟨c, a, b⟩ := exists_conductor ψ hc h1
  obtain ⟨δ, d0, N⟩ := q.near
  obtain ⟨R, r1, r2⟩ := q.far (u0 ψ)
  have t0 : (2⁻¹ : Fv F v) ≠ 0 := inv_ne_zero two_ne_zero
  have t1 := norm_pos_iff.2 t0
  obtain ⟨m, hm⟩ := exists_norm_zpow t0
  obtain ⟨j, j1, j2, j3⟩ : ∃ j : ℤ, R ≤ qv v ^ (c + j) ∧ qv v ^ (-j) ≤ δ * ‖(2⁻¹ : Fv F v)‖ ∧
      qv v ^ (-j) < ‖(2⁻¹ : Fv F v)‖ := by
    have t : Tendsto (fun j : ℤ => qv v ^ j) atTop atTop := by
      simpa [Function.comp_def] using (tendsto_rpow_atTop_of_base_gt_one _ (one_lt_residueCard₇ v)).comp (tendsto_intCast_atTop_atTop (R := ℝ))
    have t' := t.inv_tendsto_atTop
    simp only [_root_.zpow_neg]
    exact (((t.comp (tendsto_atTop_add_const_left _ c tendsto_id)).eventually_ge_atTop R).and
      ((t'.eventually (ge_mem_nhds (mul_pos d0 t1))).and (t'.eventually (gt_mem_nhds t1)))).exists
  have e0 : qv v ^ (-j) ≠ 0 := (zpow_pos (residueCard_pos₃ v) _).ne'
  let Φ : (Fin 1 → Fv F v) → ℂ := fun x => bl (qv v ^ (-j)) (x 0)
  have hΦ : Φ ∈ SchwartzBruhatSpace 1 v := ⟨lc_ite (by fun_prop) e0, .intro (isCompact_closedBall (fun _ => 2⁻¹) (qv v ^ (-j))) fun x hx =>
    if_neg fun e => hx ((dist_pi_le_iff (zpow_pos (residueCard_pos₃ v) _).le).2 fun i => by rwa [Subsingleton.elim i 0, dist_eq_norm])⟩
  have w := (mem_whittaker_trivial_iff_const (ψ := ψ) _).2 ⟨1, rfl⟩
  have w' := (h.wh (ψ := ψ⁻¹)).2 ⟨1, rfl⟩
  obtain ⟨e', q'⟩ := L.2.1.2.1 _ ⟨_, w, _, w', hat ψ Φ,
    (((selfDualVolume₂ ψ ^ 1 : ℝ) : ℂ) • LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond.W (n := 1) (c := c) ⟨a, b⟩ ⟨Φ, hΦ⟩).2, rfl⟩
  have P1 : ∀ s, PsiE (fun _ => 1 * 1) (fun g => 1 * (χ g.val.det)⁻¹) Φ s = (((1 - (qv v)⁻¹ : ℝ) : ℂ)⁻¹ *
      ((qv v ^ (-j) : ℝ) * ((‖(2⁻¹ : Fv F v)‖ : ℂ)⁻¹ * (χ 2⁻¹)⁻¹))) * Xs v s ^ (-m) := fun s => by
    have E : ∀ x : Fv F v, (‖x‖ : ℂ)⁻¹ * (bl (qv v ^ (-j)) x * ((χ x)⁻¹ * (‖x‖ : ℂ) ^ s)) = bl (qv v ^ (-j)) x *
        ((‖(2⁻¹ : Fv F v)‖ : ℂ)⁻¹ * (χ 2⁻¹)⁻¹ * Xs v s ^ (-m)) := fun x => by
      unfold bl; split_ifs with e
      · have n : ‖x‖ = ‖(2⁻¹ : Fv F v)‖ := by
          have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (e.trans_lt j3).ne
          rwa [sub_add_cancel, max_eq_right (e.trans j3.le)] at this
        rw [← cpow_q, ← hm, n, ← N _ _ t0 (e.trans j2), add_sub_cancel]; ring
      · simp
    have bc : Continuous (bl (v := v) (qv v ^ (-j))) := (lc_ite (by fun_prop) e0).continuous
    have := integral_det_eq_integral_inv_norm_mul (f := fun x => bl (qv v ^ (-j)) x * ((χ x)⁻¹ * (‖x‖ : ℂ) ^ s)) (bc.measurable.mul (q.inv'.tw s).meas)
      ((bc.comp det_cont).mul (qc_det (q.inv'.tw s))) (by
        simp only [E]
        exact (bc.integrable_of_hasCompactSupport (.intro (isCompact_closedBall 2⁻¹ (qv v ^ (-j))) fun x hx =>
          if_neg fun e => hx (by simpa [dist_eq_norm] using e))).mul_const _)
    simp only [E, integral_ball_indicator_mul] at this
    rw [setIntegral_const, measureReal_def, localVolume_ball, ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) _).le,
      Complex.real_smul] at this
    refine Eq.trans (congrArg intN (funext fun g => ?_)) (this.trans (by ring))
    simp only [Φ, eA1]; ring
  have FE := L.2.2 _ w _ w' _ hΦ _ e' (quot_iff.2 ⟨((isLaurentPolynomialIn_const _).mul (LocalHarmonicAnalysis.WhittakerTypeLFactors.laurent_residuePower_zpow (-m))).mul (isLaurentPolynomialIn_eval Q),
    .of_forall fun s => by rw [P1]; rfl⟩) q'
  refine ⟨((1 - (qv v)⁻¹ : ℝ) : ℂ)⁻¹ * (selfDualVolume₂ ψ * qv v ^ (-j) : ℝ), c0 * (((1 - (qv v)⁻¹ : ℝ) : ℂ)⁻¹ *
      ((qv v ^ (-j) : ℝ) * ((‖(2⁻¹ : Fv F v)‖ : ℂ)⁻¹ * (χ 2⁻¹)⁻¹))) * Xs v 1 ^ (f - m), m - f, ?_, ?_⟩
  · have := q.ne t0
    have := zpow_ne_zero (f - m) (residueCardNegPow_ne_zero (v := v) 1)
    have := (c0_pos (v := v)).ne'
    have := t1.ne'
    clear hm
    simp only [Ne, mul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero, *, or_self, not_false_eq_true]
  filter_upwards [(quot_iff.1 q').2, q.eventually_boundedOnBalls_mul_norm_cpow] with s hs hb
  have X : Xs v (1 - s) = Xs v 1 * (Xs v s)⁻¹ := by
    rw [Xs, Xs, Xs, ← Complex.cpow_neg, ← Complex.cpow_add _ _ qc0]; congr 1; ring
  have F1 := FE (1 - s)
  rw [sub_sub_cancel, hs, hη, show -((f : ℂ) * (1 - s)) = f * (-(1 - s)) by ring, Complex.cpow_int_mul] at F1
  have E : ∀ᵐ x ∂localFieldHaar v, (‖x‖ : ℂ)⁻¹ * (((if ‖x‖ ≤ qv v ^ (c + j) then 1 else 0) * ee ψ x) * (χ x * (‖x‖ : ℂ) ^ s)) =
      (if ‖x‖ ≤ qv v ^ (c + j) then ks χ s x else 0) * ee ψ x := ae0.mono fun x hx => by
    split_ifs
    · rw [ks, Complex.cpow_sub _ _ (by simpa using hx), Complex.cpow_one]; ring
    · simp
  have bc : Continuous fun x : Fv F v => (if ‖x‖ ≤ qv v ^ (c + j) then (1 : ℂ) else 0) * ee ψ x :=
    (lc_ite continuous_id (zpow_pos (residueCard_pos₃ v) _).ne').continuous.mul (continuous_addCharValue hc)
  have := integral_det_eq_integral_inv_norm_mul (f := fun x => ((if ‖x‖ ≤ qv v ^ (c + j) then 1 else 0) * ee ψ x) * (χ x * (‖x‖ : ℂ) ^ s))
    (bc.measurable.mul (q.tw s).meas) ((bc.comp det_cont).mul (qc_det (q.tw s))) (by
      rw [integrable_congr E]
      refine integrable_mul_ee hc (integrable_of_bounded_of_bounded_support (R := qv v ^ (c + j)) (Measurable.ite (meas_ball _) (q.tw _).meas measurable_const)
        (fun R' => (hb R').imp fun C hC x hx => ?_) fun x hx => if_neg hx.not_ge)
      split_ifs
      · exact hC x hx
      · simpa using (norm_nonneg _).trans (hC x hx))
  rw [integral_congr_ae E, ← LL_eq_integral_ball hc h1 (q.tw _) hb r1 (fun x hx => by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (r1.trans_lt hx).ne'
    rw [r2 x hx, this, max_eq_left (r1.trans hx.le)]) _ j1] at this
  have P2 : PsiE (tilde fun _ => 1 * 1) (tilde fun g => 1 * (χ g.val.det)⁻¹) (hat ψ Φ) s =
      (selfDualVolume₂ ψ * qv v ^ (-j) : ℝ) * (((1 - (qv v)⁻¹ : ℝ) : ℂ)⁻¹ * LL ψ (ks χ s)) := by
    rw [← this, tilde_comp_det_rank_one fun x => 1 * (χ x)⁻¹]
    simp only [PsiE, intN, Φ, fourier_ball_indicator_eq a b, eA1, tilde, q.inv, ← tsum_mul_left, ← integral_const_mul]
    congr! 4; simp; ring
  rw [P2] at F1
  simp only [Nat.sub_self, pow_zero, Pi.mul_apply, ← Xs.eq_1] at F1
  have := residueCardNegPow_ne_zero (v := v) s
  have := residueCardNegPow_ne_zero (v := v) 1
  rw [mul_comm _ ((_ * _ : ℝ) : ℂ), mul_assoc _ _ (LL _ _), F1]
  generalize Polynomial.eval _ Q = A
  generalize _ * (_ * ((_ : ℂ)⁻¹ * (χ _)⁻¹)) = B
  simp only [X, mul_zpow, zpow_sub₀ (residueCardNegPow_ne_zero _), _root_.zpow_neg, _root_.inv_zpow]
  field_simp
theorem localCoefficientEqGammaSLTwo_of_tateIntegral : LocalCoefficientEqGammaSLTwo := fun F _ _ v ψ τ ρ Q Qd η hc h1 t r d L => by
  obtain ⟨χ, q, h⟩ := exists_quasiCharacter_isCharacterIsotypic r.2.1
  obtain ⟨χ', -, h'⟩ := exists_quasiCharacter_isCharacterIsotypic t.2.1
  obtain ⟨c, d, k, d0, H⟩ := tate hc h1 q t.2.1 (h.dual h' d) L
  obtain ⟨m, hm⟩ := exists_norm_zpow (gc_ww_ne_zero (v := v))
  have n := LocalHarmonicAnalysis.WhittakerTypeLFactors.ev_refl (v := v) (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one L).1
  have nd := poly_ev (v := v) (P := Qd) (by have := (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one L).2; rintro rfl; simp at this)
  have c0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨s, a, b⟩ := (H.and n).exists
    simp [d0, b, zpow_ne_zero _ (residueCardNegPow_ne_zero s)] at a
  have x0 := q.ne (gc_ww_ne_zero (v := v))
  refine ⟨c * (d * χ (gc (ww v)) * Xs v 1 ^ m)⁻¹, k - m, (ev_lR.1 ?_).imp fun x hx => ⟨by
    simp [c0, d0, x0, zpow_ne_zero _ (residueCardNegPow_ne_zero 1)], hx⟩⟩
  filter_upwards [H, n, nd, q.eventually_boundedOnBalls_mul_norm_cpow] with s a b e f
  have l : LL ψ (ks χ s) = d * Xs v s ^ k * Q.eval (Xs v (1 - s)) / (c * Qd.eval (Xs v s)) := by
    rw [← a]; field_simp
  have := residueCardNegPow_ne_zero (v := v) s
  have := residueCardNegPow_ne_zero (v := v) 1
  have X : Xs v (s - 1) = Xs v s * (Xs v 1)⁻¹ := by
    rw [Xs, Xs, Xs, ← Complex.cpow_neg, ← Complex.cpow_add _ _ qc0]; congr 1; ring
  rw [lcoef_eq hc h1 q h f (by rw [l]; simp [zpow_ne_zero, *]), l, ks, hm, cpow_q, X, gammaFactorRatio,
    show ((k - m : ℤ) : ℂ) * s = (m - k : ℤ) * (-s) by push_cast; ring, Complex.cpow_int_mul]
  simp only [← Xs.eq_1, mul_zpow, zpow_sub₀ (residueCardNegPow_ne_zero s), _root_.zpow_neg, _root_.inv_zpow]
  field_simp
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
