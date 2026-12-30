import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteQuotients
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.DifferentSign
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisInduction
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon FourierIndexRatio UnitaryTraceFormula.OrbitalIntegralFormula

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F}

abbrev nu (F : Type) [NontriviallyNormedField F] {A : Type} [Field A] [Algebra F A] (x : A) : ℝ := spectralNorm F A x

lemma nu_int {x : A} : IsIntegral (oF F) x ↔ nu F x ≤ 1 := ⟨int_spec, spec_int⟩

lemma nu_nonneg (x : A) : 0 ≤ nu F x := spectralNorm_nonneg x

lemma nu_mul (x y : A) : nu F (x * y) = nu F x * nu F y := UnitaryTraceFormula.Fl.QuadraticNormArithmetic.spectralNorm_map_mul x y

lemma nu_add (x y : A) : nu F (x + y) ≤ max (nu F x) (nu F y) := isNonarchimedean_spectralNorm x y

lemma nu_unit (u : Aˣ) : nu F ((u⁻¹ : Aˣ) : A) = (nu F (u : A))⁻¹ := by
  have h1 : nu F (u : A) * nu F ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← nu_mul, Units.mul_inv]; exact spectralNorm_one
  exact eq_inv_of_mul_eq_one_right h1

lemma nu_pos (u : Aˣ) : 0 < nu F (u : A) := by
  have h1 : nu F (u : A) * nu F ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← nu_mul, Units.mul_inv]; exact spectralNorm_one
  rcases (nu_nonneg (F := F) (u : A)).lt_or_eq with h | h
  · exact h
  · rw [← h, zero_mul] at h1; exact absurd h1 (by norm_num)

theorem nu_norm_eq_max_sq (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r)
    (w : QuadraticBaseChange₂ a b A) : nu F (QuadraticAlgebra.norm w) = max (nu F w.re) (nu F w.im) ^ 2 := by
  have hint : ∀ r : A, nu F r ≤ 1 → ∃ u : A, nu F u ≤ 1 ∧ u * (r ^ 2 - algebraMap F A b * r - algebraMap F A a) = 1 := by
    intro r hr
    obtain ⟨u, hu, e⟩ := UnitaryTraceFormula.Fl.QuadraticNormArithmetic.quadratic_value_isUnit hl h hn (nu_int.2 hr)
    exact ⟨u, nu_int.1 hu, e⟩
  letI nf : NormedField A := spectralNorm.normedField F A
  haveI um : IsUltrametricDist A :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  have ext : ∀ y : F, ‖algebraMap F A y‖ = ‖y‖ := fun y => spectralNorm_extends y
  change ‖QuadraticAlgebra.norm w‖ = max ‖w.re‖ ‖w.im‖ ^ 2
  change ∀ r : A, ‖r‖ ≤ 1 → ∃ u : A, ‖u‖ ≤ 1 ∧ u * (r ^ 2 - algebraMap F A b * r - algebraMap F A a) = 1 at hint
  have hb : ‖algebraMap F A b‖ ≤ 1 := by rw [ext]; exact h.2.1
  have ha : ‖algebraMap F A a‖ ≤ 1 := by rw [ext]; exact h.1
  rw [QuadraticAlgebra.norm_def]
  set x := w.re
  set y := w.im
  set B' := algebraMap F A b
  set A' := algebraMap F A a
  rcases le_or_gt ‖x‖ ‖y‖ with hxy | hxy
  · rw [max_eq_right hxy]
    by_cases hy : y = 0
    · have hx : x = 0 := by
        rw [hy, norm_zero] at hxy
        exact norm_le_zero_iff.1 hxy
      simp [hx, hy]
    · have hr : ‖-x / y‖ ≤ 1 := by
        rw [norm_div, norm_neg]
        exact (div_le_one (norm_pos_iff.2 hy)).2 hxy
      obtain ⟨u, hu, e⟩ := hint _ hr
      set P := (-x / y) ^ 2 - B' * (-x / y) - A' with hP
      have hP1 : ‖P‖ ≤ 1 := UnitaryTraceFormula.Fl.QuadraticNormArithmetic.norm_sub_le_one₂ (UnitaryTraceFormula.Fl.QuadraticNormArithmetic.norm_sub_le_one₂ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr)
        (UnitaryTraceFormula.Fl.QuadraticNormArithmetic.nmul hb hr)) ha
      have hP2 : ‖P‖ = 1 := by
        have h1 : ‖u‖ * ‖P‖ = 1 := by rw [← norm_mul, e, norm_one]
        nlinarith [norm_nonneg u, norm_nonneg P]
      have e2 : x * x + B' * x * y - A' * y * y = y ^ 2 * P := by
        rw [hP]; field_simp; ring
      rw [e2, norm_mul, hP2, mul_one, norm_pow]
  · rw [max_eq_left hxy.le]
    have hx : x ≠ 0 := by
      intro e; rw [e, norm_zero] at hxy; exact absurd hxy (not_lt.2 (norm_nonneg _))
    have hs : ‖y / x‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one (norm_pos_iff.2 hx)).2 hxy
    have h1 : ‖B' * (y / x) - A' * (y / x) ^ 2‖ < 1 := by
      refine UnitaryTraceFormula.Fl.QuadraticNormArithmetic.lsub (UnitaryTraceFormula.Fl.QuadraticNormArithmetic.lmul hb hs) (UnitaryTraceFormula.Fl.QuadraticNormArithmetic.lmul ha ?_)
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs (by norm_num)
    have h2 := UnitaryTraceFormula.Fl.QuadraticNormArithmetic.hadd (u := (1 : A)) norm_one h1
    have e2 : x * x + B' * x * y - A' * y * y = x ^ 2 * (1 + (B' * (y / x) - A' * (y / x) ^ 2)) := by
      field_simp; ring
    rw [e2, norm_mul, h2, mul_one, norm_pow]

def nB (w : QuadraticBaseChange₂ a b A) : ℝ := max (nu F w.re) (nu F w.im)

variable (F) in
lemma nB_eq_def (w : QuadraticBaseChange₂ a b A) : nB (F := F) w = max (nu F w.re) (nu F w.im) := rfl

lemma zero_le_nB (w : QuadraticBaseChange₂ a b A) : 0 ≤ nB (F := F) w := le_max_of_le_left (nu_nonneg _)

lemma nu_norm_eq_nB_sq (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r)
    (w : QuadraticBaseChange₂ a b A) : nu F (QuadraticAlgebra.norm w) = nB (F := F) w ^ 2 := nu_norm_eq_max_sq hl h hn w

lemma quadraticMaxNorm_mul (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r)
    (v w : QuadraticBaseChange₂ a b A) : nB (F := F) (v * w) = nB (F := F) v * nB (F := F) w := by
  have e := nu_norm_eq_nB_sq hl h hn (v * w)
  rw [map_mul, nu_mul, nu_norm_eq_nB_sq hl h hn, nu_norm_eq_nB_sq hl h hn, ← mul_pow] at e
  exact ((sq_eq_sq₀ (mul_nonneg (zero_le_nB _) (zero_le_nB _)) (zero_le_nB _)).1 e).symm

lemma nB_apply_add (v w : QuadraticBaseChange₂ a b A) : nB (F := F) (v + w) ≤ max (nB (F := F) v) (nB (F := F) w) := by
  unfold nB
  rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  refine max_le ((nu_add _ _).trans ?_) ((nu_add _ _).trans ?_)
  · exact max_le_max (le_max_left _ _) (le_max_left _ _)
  · exact max_le_max (le_max_right _ _) (le_max_right _ _)

lemma nB_mk_zero_im (c : A) : nB (F := F) (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) = nu F c := by
  unfold nB
  show max (nu F c) (nu F (0 : A)) = _
  have : nu F (0 : A) = 0 := spectralNorm_zero
  rw [this]
  exact max_eq_left (nu_nonneg _)

lemma isIntegral_iff_quadraticMaxNorm (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (w : QuadraticBaseChange₂ a b A) : IsIntegral (oF F) w ↔ nB (F := F) w ≤ 1 := by
  rw [isIntegral_iff_isIntegral_re_and_im hl h, nu_int, nu_int]
  exact max_le_iff.symm

lemma mem_iff_isIntegral_quadraticBaseChange {w : QuadraticBaseChange₂ a b A} : w ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A) ↔ IsIntegral (oF F) w := Iff.rfl

def ScaledIntegerLattice (r : Aˣ) : Submodule (oF F) (QuadraticBaseChange₂ a b A) := sc (uB r) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))

lemma val_inv_uB (r : Aˣ) : (((uB (a := a) (b := b) r)⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = ⟨((r⁻¹ : Aˣ) : A), 0⟩ := rfl

lemma mem_Ob' {r : Aˣ} {w : QuadraticBaseChange₂ a b A} :
    w ∈ ScaledIntegerLattice (F := F) r ↔ IsIntegral (oF F) (algebraMap A (QuadraticBaseChange₂ a b A) ((r⁻¹ : Aˣ) : A) * w) := by
  unfold ScaledIntegerLattice
  rw [mem_sc, mem_iff_isIntegral_quadraticBaseChange]
  rfl

lemma mem_scaledIntegerLattice (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r)
    {r : Aˣ} {w : QuadraticBaseChange₂ a b A} : w ∈ ScaledIntegerLattice (F := F) r ↔ nB (F := F) w ≤ nu F (r : A) := by
  unfold ScaledIntegerLattice
  rw [mem_sc, mem_iff_isIntegral_quadraticBaseChange, val_inv_uB, isIntegral_iff_quadraticMaxNorm hl h, quadraticMaxNorm_mul hl h hn, nB_mk_zero_im, nu_unit, inv_mul_le_iff₀ (nu_pos r), mul_one]

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon FourierIndexRatio

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F}

lemma Ub_of_LF (hl : LF F q ϖ) : UnitaryTraceFormula.OrbitalIntegralFormula.IsNormUniformizer ϖ := ⟨hl.ne, hl.lt, hl.disc⟩

lemma nu_le_nu_iff_normValuation_le (hl : LF F q ϖ) (s t : Aˣ) : nu F (s : A) ≤ nu F (t : A) ↔ algebraNormValuation ϖ t ≤ algebraNormValuation ϖ s := by
  have hu := Ub_of_LF hl
  have hn : Module.finrank F A ≠ 0 := Module.finrank_pos.ne'
  rw [← pow_le_pow_iff_left₀ (nu_nonneg _) (nu_nonneg _) hn]
  show spectralNorm F A (s : A) ^ _ ≤ spectralNorm F A (t : A) ^ _ ↔ _
  rw [UnitaryTraceFormula.OrbitalIntegralFormula.spec_eq hu, UnitaryTraceFormula.OrbitalIntegralFormula.spec_eq hu]
  exact zpow_le_zpow_iff_right_of_lt_one₀ (norm_pos_iff.2 hl.ne) hl.lt

lemma nu_eq_of_normValuation_eq (hl : LF F q ϖ) {s t : Aˣ} (e : algebraNormValuation ϖ s = algebraNormValuation ϖ t) : nu F (s : A) = nu F (t : A) :=
  le_antisymm ((nu_le_nu_iff_normValuation_le hl s t).2 e.ge) ((nu_le_nu_iff_normValuation_le hl t s).2 e.le)

lemma nu_eq_one_of_normValuation_eq_zero (hl : LF F q ϖ) {s : Aˣ} (e : algebraNormValuation ϖ s = 0) : nu F (s : A) = 1 := by
  have := nu_eq_of_normValuation_eq hl (s := s) (t := 1) (by rw [e, UnitaryTraceFormula.OrbitalIntegralFormula.vN_one_of_Ub (Ub_of_LF hl)])
  rw [this]; exact spectralNorm_one

lemma Ob_le_of_vN_le (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r)
    {r r' : Aˣ} (hv : algebraNormValuation ϖ r' ≤ algebraNormValuation ϖ r) : ScaledIntegerLattice (a := a) (b := b) (F := F) r ≤ ScaledIntegerLattice r' := by
  intro w hw
  rw [mem_scaledIntegerLattice hl h hn] at hw ⊢
  exact hw.trans ((nu_le_nu_iff_normValuation_le hl r r').2 hv)

lemma Ob_congr_of_vN_eq (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r)
    {r r' : Aˣ} (hv : algebraNormValuation ϖ r = algebraNormValuation ϖ r') : ScaledIntegerLattice (a := a) (b := b) (F := F) r = ScaledIntegerLattice r' :=
  le_antisymm (Ob_le_of_vN_le hl h hn hv.ge) (Ob_le_of_vN_le hl h hn hv.le)

lemma uB_map_mul (s t : Aˣ) : uB (a := a) (b := b) (s * t) = uB s * uB t := by
  apply Units.ext
  show (⟨(s : A) * t, 0⟩ : QuadraticBaseChange₂ a b A) = ⟨(s : A), 0⟩ * ⟨(t : A), 0⟩
  ext <;> simp

lemma baseChangeUnit_inv (s : Aˣ) : uB (a := a) (b := b) s⁻¹ = (uB s)⁻¹ := by
  apply Units.ext
  rfl

lemma isLattice_scaledIntegerLattice (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (r : Aˣ) : Lat (F := F) (ScaledIntegerLattice (a := a) (b := b) (F := F) r) := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) (a := a) (b := b) hl h
  exact lat_sc hl _ (isLattice_integralClosureLattice (E := QuadraticBaseChange₂ a b A) hl)

lemma perp_one_unit_scale (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (r : Aˣ)
    (M : Submodule (oF F) (QuadraticBaseChange₂ a b A)) :
    perp (bU lam 1) (sc (uB r) M) = sc (uB r)⁻¹ (perp (bU (a := a) (b := b) lam 1) M) := by
  have g1 := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hl h hnd 1
  rw [Units.val_one] at g1
  have key : ∀ x y : QuadraticBaseChange₂ a b A, bU lam 1 (((uB r : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * x) y =
      bU lam 1 x (((uB r : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * y) := by
    intro x y
    rw [bU1, bU1]
    congr 2
    show star ((⟨(r : A), 0⟩ : QuadraticBaseChange₂ a b A) * x) * y = star x * ((⟨(r : A), 0⟩ : QuadraticBaseChange₂ a b A) * y)
    rw [star_mul, star_mk0]
    ring
  ext y
  rw [LatticeVolumeRatio.mem_perp g1, mem_sc, inv_inv, LatticeVolumeRatio.mem_perp g1]
  constructor
  · intro H x hx
    rw [← key]
    apply H
    rw [mem_sc]
    simpa using hx
  · intro H x hx
    have := H _ ((mem_sc).1 hx)
    rw [← key] at this
    simpa using this

theorem perp_scaledIntegerLattice (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) {δ : Aˣ}
    (hδ : Dlt lam δ) (hh r : Aˣ) :
    perp (bU (a := a) (b := b) lam (hh : A)) (ScaledIntegerLattice (F := F) r) = ScaledIntegerLattice (δ * (hh * r)⁻¹) := by
  unfold ScaledIntegerLattice
  rw [perp_h hl h hnd, perp_one_unit_scale hl h hnd, perp_integralClosure_one hl h hnd hδ, ← sc_mul, ← sc_mul]
  congr 1
  rw [← baseChangeUnit_inv, ← baseChangeUnit_inv, ← uB_map_mul, ← uB_map_mul]
  congr 1
  rw [mul_inv]
  exact mul_comm _ _ |>.trans (by rw [mul_comm])

lemma vN_apply_uB (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (τ : Aˣ) : algebraNormValuation ϖ (uB (a := a) (b := b) τ) = 2 * algebraNormValuation ϖ τ := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) (a := a) (b := b) hl h
  apply UnitaryTraceFormula.IntegralClosureIndex.normValuation_eq_of_norm_eq₂ hl
  show ‖Algebra.norm F (⟨(τ : A), 0⟩ : QuadraticBaseChange₂ a b A)‖ = _
  rw [norm_B, norm_pow, LatticeQuotientRepresentatives.normValuation_spec hl τ, ← zpow_natCast, ← zpow_mul, mul_comm]
  rfl

lemma unit_scale_scaledIntegerLattice (s r : Aˣ) : sc (uB s) (ScaledIntegerLattice (a := a) (b := b) (F := F) r) = ScaledIntegerLattice (s * r) := by
  unfold ScaledIntegerLattice
  rw [← sc_mul, uB_map_mul]

theorem index_ratio_scaledIntegerLattice (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (s r : Aˣ) :
    (ix (ScaledIntegerLattice (a := a) (b := b) (F := F) r) (ScaledIntegerLattice (s * r)) : ℝ) / ix (ScaledIntegerLattice (a := a) (b := b) (F := F) (s * r)) (ScaledIntegerLattice r) =
      (q : ℝ) ^ (2 * algebraNormValuation ϖ s) := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) (a := a) (b := b) hl h
  have := ratio_sc hl (uB (a := a) (b := b) s) (isLattice_scaledIntegerLattice (a := a) (b := b) (F := F) hl h r)
  rwa [unit_scale_scaledIntegerLattice, vN_apply_uB hl h] at this

theorem vol_scaledIntegerLattice (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) {δ : Aˣ}
    (hδ : Dlt lam δ) (hh r : Aˣ) :
    vol (bU (a := a) (b := b) lam (hh : A)) (ScaledIntegerLattice (F := F) r) = (q : ℝ) ^ algebraNormValuation ϖ (δ * (hh * r * r)⁻¹) := by
  have q1 := one_lt_q hl
  have e : δ * (hh * r)⁻¹ = (δ * (hh * r * r)⁻¹) * r := by
    rw [mul_assoc, mul_inv (hh * r) r, inv_mul_cancel_right]
  unfold vol
  rw [perp_scaledIntegerLattice hl h hnd hδ, e, index_ratio_scaledIntegerLattice hl h, two_mul, zpow_add₀ (by positivity)]
  exact Real.sqrt_mul_self (by positivity)

theorem rep_mul {L' L L₂' L₂ : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (v : (QuadraticBaseChange₂ a b A)ˣ)
    (h1 : ∀ x, x ∈ L' ↔ (v : QuadraticBaseChange₂ a b A) * x ∈ L₂') (h2 : ∀ x, x ∈ L ↔ (v : QuadraticBaseChange₂ a b A) * x ∈ L₂) {T : Finset (QuadraticBaseChange₂ a b A)}
    (hT : LatticeQuotientRepresentatives.Rep L' L T) : LatticeQuotientRepresentatives.Rep L₂' L₂ (T.image fun x => (v : QuadraticBaseChange₂ a b A) * x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    exact (h1 x).1 (hT.1 x hx)
  · intro x hx
    have e : (v : QuadraticBaseChange₂ a b A) * (((v⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * x) = x := by simp
    obtain ⟨t, ht, hxt⟩ := hT.2.1 (((v⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * x) ((h1 _).2 (by rwa [e]))
    refine ⟨_, Finset.mem_image.2 ⟨t, ht, rfl⟩, ?_⟩
    have := (h2 _).1 hxt
    rwa [mul_sub, e] at this
  · intro t ht t' ht' hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 ht'
    rw [← mul_sub] at hd
    rw [hT.2.2 x hx x' hx' ((h2 _).2 hd)]

theorem rep_zero {V : Type} [AddCommGroup V] [Module F V] {L' L : Submodule (oF F) V} {T : Finset V}
    (hT : LatticeQuotientRepresentatives.Rep L' L T) : ∃ t₀ ∈ T, t₀ ∈ L ∧ ∀ t ∈ T, t ∈ L → t = t₀ := by
  obtain ⟨t₀, h0, h1⟩ := hT.2.1 0 (Submodule.zero_mem _)
  have h2 : t₀ ∈ L := by simpa using h1
  exact ⟨t₀, h0, h2, fun t ht hL => hT.2.2 t ht t₀ h0 (L.sub_mem hL h2)⟩

lemma ix_eq_one_of_le {V : Type} [AddCommGroup V] [Module F V] {M N : Submodule (oF F) V} (h : M ≤ N) : ix M N = 1 := by
  rw [← latticeIndex_inf₂, inf_eq_left.2 h, latticeIndex_self₂]

theorem card_B (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r)
    {p : Aˣ} (hp0 : 0 < algebraNormValuation ϖ p) {T : Finset (QuadraticBaseChange₂ a b A)} (hT : LatticeQuotientRepresentatives.Rep (ScaledIntegerLattice (F := F) 1) (ScaledIntegerLattice p) T) :
    (T.card : ℝ) = (q : ℝ) ^ (2 * algebraNormValuation ϖ p) := by
  have hle : ScaledIntegerLattice (a := a) (b := b) (F := F) p ≤ ScaledIntegerLattice 1 := Ob_le_of_vN_le hl h hn (by rw [UnitaryTraceFormula.OrbitalIntegralFormula.vN_one_of_Ub (Ub_of_LF hl)]; exact hp0.le)
  have e1 : ix (ScaledIntegerLattice (a := a) (b := b) (F := F) 1) (ScaledIntegerLattice p) = T.card :=
    LatticeQuotientRepresentatives.latticeIndex_eq_card (by rwa [inf_eq_right.2 hle])
  have := index_ratio_scaledIntegerLattice (a := a) (b := b) (q := q) (F := F) hl h p 1
  rw [mul_one, ix_eq_one_of_le hle, e1] at this
  simpa using this

theorem card_A (hl : LF F q ϖ) (p : Aˣ) (hp : sc p (IntegralClosureLattice F A) ≤ IntegralClosureLattice F A) {T : Finset A}
    (hT : LatticeQuotientRepresentatives.Rep (IntegralClosureLattice F A) (sc p (IntegralClosureLattice F A)) T) : (T.card : ℝ) = (q : ℝ) ^ algebraNormValuation ϖ p := by
  have e1 : ix (IntegralClosureLattice F A) (sc p (IntegralClosureLattice F A)) = T.card := LatticeQuotientRepresentatives.latticeIndex_eq_card (by rwa [inf_eq_right.2 hp])
  have := ratio_sc hl p (isLattice_integralClosureLattice (E := A) hl)
  rw [ix_eq_one_of_le hp, e1] at this
  simpa using this

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon FourierIndexRatio

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F} {ψ : AddChar F ℂ}

lemma N_add (x m : QuadraticBaseChange₂ a b A) : QuadraticAlgebra.norm (x + m) =
    QuadraticAlgebra.norm x + QuadraticAlgebra.norm m + trB (star x * m) := by
  rw [QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def, quadraticTrace_eq_two_mul_re_add]
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

lemma nu_alg (x : F) : nu F (algebraMap F A x) = ‖x‖ := spectralNorm_extends x

lemma nu_two : nu F (2 : A) ≤ 1 := by
  have : (2 : A) = 1 + 1 := by norm_num
  rw [this]
  have e : nu F (1 : A) = 1 := spectralNorm_one
  exact (nu_add _ _).trans (by rw [e, max_self])

lemma nu_quadraticTrace_le (h : IsUnramifiedQuadratic F a b) (z : QuadraticBaseChange₂ a b A) : nu F (trB z) ≤ nB (F := F) z := by
  rw [quadraticTrace_eq_two_mul_re_add]
  refine (nu_add _ _).trans (max_le ?_ ?_)
  · rw [nu_mul]
    calc nu F (2 : A) * nu F z.re ≤ 1 * nu F z.re := mul_le_mul_of_nonneg_right nu_two (nu_nonneg _)
      _ ≤ nB (F := F) z := by rw [one_mul]; exact le_max_left _ _
  · rw [nu_mul, nu_alg]
    calc ‖b‖ * nu F z.im ≤ 1 * nu F z.im := mul_le_mul_of_nonneg_right h.2.1 (nu_nonneg _)
      _ ≤ nB (F := F) z := by rw [one_mul]; exact le_max_right _ _

structure Ctx (q : ℕ) (ϖ a b : F) (lam : A →ₗ[F] F) (ψ : AddChar F ℂ) (δ p : Aˣ) : Prop where
  hl : LF F q ϖ
  h : IsUnramifiedQuadratic F a b
  hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r
  hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0
  hψ : HasUnitConductor₂ ϖ ψ
  hδ : Dlt lam δ
  hp0 : 0 < algebraNormValuation ϖ p
  hp : ∀ t : Aˣ, ∃ j : ℤ, algebraNormValuation ϖ t = j * algebraNormValuation ϖ p

variable {δ p : Aˣ} (C : Ctx q ϖ a b lam ψ δ p)
include C

lemma nB_apply_star (x : QuadraticBaseChange₂ a b A) : nB (F := F) (star x) = nB (F := F) x := by
  have e := nu_norm_eq_nB_sq C.hl C.h C.hn (star x)
  rw [QuadraticAlgebra.norm_star, nu_norm_eq_nB_sq C.hl C.h C.hn] at e
  exact ((sq_eq_sq₀ (zero_le_nB _) (zero_le_nB _)).1 e).symm

lemma nu_p1 : nu F (p : A) < 1 := by
  have := (nu_le_nu_iff_normValuation_le C.hl (1 : Aˣ) p).not.2 (by rw [UnitaryTraceFormula.OrbitalIntegralFormula.vN_one_of_Ub (Ub_of_LF C.hl)]; exact not_le.2 C.hp0)
  have e : nu F (((1 : Aˣ)) : A) = 1 := spectralNorm_one
  rw [e] at this
  exact not_le.1 this

lemma disc {x : A} (hx : nu F x < 1) : nu F x ≤ nu F (p : A) := by
  by_cases h0 : x = 0
  · rw [h0]
    have : nu F (0 : A) = 0 := spectralNorm_zero
    rw [this]; exact nu_nonneg _
  · have hu := Ub_of_LF C.hl
    obtain ⟨j, hj⟩ := C.hp (Units.mk0 x h0)
    have h1 : ¬ (nu F (((1 : Aˣ)) : A) ≤ nu F (((Units.mk0 x h0 : Aˣ)) : A)) := by
      have e : nu F (((1 : Aˣ)) : A) = 1 := spectralNorm_one
      rw [e]; exact not_le.2 hx
    rw [nu_le_nu_iff_normValuation_le C.hl, UnitaryTraceFormula.OrbitalIntegralFormula.vN_one_of_Ub hu, not_le, hj] at h1
    have hj1 : 1 ≤ j := by
      by_contra c
      have : j ≤ 0 := by omega
      nlinarith [C.hp0]
    have := (nu_le_nu_iff_normValuation_le C.hl (Units.mk0 x h0) p).2 (by rw [hj]; nlinarith [C.hp0])
    exact this

lemma nB_discriminant {w : QuadraticBaseChange₂ a b A} (hw : nB (F := F) w < 1) : nB (F := F) w ≤ nu F (p : A) := by
  have h1 := max_lt_iff.1 hw
  exact max_le (disc C h1.1) (disc C h1.2)

lemma dl1 {y : A} (hy : nu F y ≤ nu F (δ : A)) : ‖lam y‖ ≤ 1 := by
  have hi : IsIntegral (oF F) (((δ⁻¹ : Aˣ) : A) * y) := by
    rw [nu_int, nu_mul, nu_unit, inv_mul_le_iff₀ (nu_pos δ), mul_one]
    exact hy
  have := (C.hδ y).2 hi 1 isIntegral_one
  rwa [one_mul] at this

lemma dl2 {y : A} (hy : ¬ nu F y ≤ nu F (δ : A)) : y ∉ perp (IntegralClosureIndex.b0 lam) (IntegralClosureLattice F A) := by
  intro hm
  apply hy
  have g := good_b0 C.hnd
  have := (C.hδ y).1 (fun x hx => (LatticeVolumeRatio.mem_perp g).1 hm x (mem_integralClosureLattice.2 hx))
  rwa [nu_int, nu_mul, nu_unit, inv_mul_le_iff₀ (nu_pos δ), mul_one] at this

lemma mem1 {w : QuadraticBaseChange₂ a b A} : w ∈ ScaledIntegerLattice (F := F) 1 ↔ nB (F := F) w ≤ 1 := by
  rw [mem_scaledIntegerLattice C.hl C.h C.hn]
  have e : nu F (((1 : Aˣ)) : A) = 1 := spectralNorm_one
  rw [e]

lemma mem_scaledIntegerLattice₂ {w : QuadraticBaseChange₂ a b A} : w ∈ ScaledIntegerLattice (F := F) p ↔ nB (F := F) w ≤ nu F (p : A) := mem_scaledIntegerLattice C.hl C.h C.hn

lemma mem_iff_nu_le_one {x : A} : x ∈ IntegralClosureLattice F A ↔ nu F x ≤ 1 := by rw [mem_integralClosureLattice, nu_int]

lemma mem_scaled_integers_iff {x : A} : x ∈ sc p (IntegralClosureLattice F A) ↔ nu F x ≤ nu F (p : A) := by
  rw [mem_sc, mem_integralClosureLattice, nu_int, nu_mul, nu_unit, inv_mul_le_iff₀ (nu_pos p), mul_one]

lemma nuN {w : QuadraticBaseChange₂ a b A} (hw : w ∈ ScaledIntegerLattice (F := F) 1) : nu F (QuadraticAlgebra.norm w) ≤ 1 := by
  rw [nu_norm_eq_nB_sq C.hl C.h C.hn]
  exact pow_le_one₀ (zero_le_nB _) ((mem1 C).1 hw)

omit C in
def NormFormCharacter (lam : A →ₗ[F] F) (ψ : AddChar F ℂ) (c : A) (w : QuadraticBaseChange₂ a b A) : ℂ := ψ (lam (c * QuadraticAlgebra.norm w))

omit C in
def fe (lam : A →ₗ[F] F) (ψ : AddChar F ℂ) (c : A) (w : QuadraticBaseChange₂ a b A) : ℂ := if w ∈ ScaledIntegerLattice (F := F) 1 then NormFormCharacter lam ψ c w else 0

lemma periodic_scaledIntegerLattice_of_nu_le {c : A} (hc : nu F c * nu F (p : A) ≤ nu F (δ : A)) :
    LatticeQuotientRepresentatives.Per (ScaledIntegerLattice (F := F) p) (fe (a := a) (b := b) lam ψ c) := by
  intro x m hm
  have hm1 := (mem_scaledIntegerLattice₂ C).1 hm
  have hp1 := (nu_p1 C).le
  have hm2 : m ∈ ScaledIntegerLattice (F := F) 1 := (mem1 C).2 (hm1.trans hp1)
  unfold fe
  by_cases hx : x ∈ ScaledIntegerLattice (F := F) 1
  · rw [if_pos ((ScaledIntegerLattice 1).add_mem hx hm2), if_pos hx]
    unfold NormFormCharacter
    rw [N_add, add_assoc, mul_add, map_add, AddChar.map_add_eq_mul]
    have hb : nu F (QuadraticAlgebra.norm m + trB (star x * m)) ≤ nu F (p : A) := by
      refine (nu_add _ _).trans (max_le ?_ ?_)
      · rw [nu_norm_eq_nB_sq C.hl C.h C.hn, sq]
        calc nB (F := F) m * nB (F := F) m ≤ 1 * nu F (p : A) :=
              mul_le_mul ((mem1 C).1 hm2) hm1 (zero_le_nB _) zero_le_one
          _ = nu F (p : A) := one_mul _
      · refine (nu_quadraticTrace_le C.h _).trans ?_
        rw [quadraticMaxNorm_mul C.hl C.h C.hn, nB_apply_star C]
        calc nB (F := F) x * nB (F := F) m ≤ 1 * nu F (p : A) :=
              mul_le_mul ((mem1 C).1 hx) hm1 (zero_le_nB _) zero_le_one
          _ = nu F (p : A) := one_mul _
    have hz : ψ (lam (c * (QuadraticAlgebra.norm m + trB (star x * m)))) = 1 := by
      apply C.hψ.1 _ (dl1 C _)
      rw [nu_mul]
      exact (mul_le_mul_of_nonneg_left hb (nu_nonneg _)).trans hc
    rw [hz, mul_one]
  · rw [if_neg hx, if_neg (show ¬ x + m ∈ ScaledIntegerLattice (F := F) 1 from fun c => hx ((Submodule.add_mem_iff_left _ hm2).1 c))]

lemma normForm_sum_representatives {T : Finset (QuadraticBaseChange₂ a b A)} (hT : LatticeQuotientRepresentatives.Rep (ScaledIntegerLattice (F := F) 1) (ScaledIntegerLattice p) T) (c : A) :
    ∑ w ∈ T, fe lam ψ c w = ∑ w ∈ T, NormFormCharacter lam ψ c w :=
  Finset.sum_congr rfl fun w hw => by unfold fe; rw [if_pos (hT.1 w hw)]

omit C in
def c0 (δ p : Aˣ) : A := (δ : A) * ((p⁻¹ : Aˣ) : A)

lemma nu_c0 : nu F (c0 δ p) * nu F (p : A) = nu F (δ : A) := by
  unfold c0
  rw [nu_mul, nu_unit, mul_assoc, inv_mul_cancel₀ (nu_pos p).ne', mul_one]

lemma nu_pos_of_dual_generator : 0 < nu F (c0 δ p) := by
  unfold c0
  rw [nu_mul, nu_unit]
  exact mul_pos (nu_pos δ) (inv_pos.2 (nu_pos p))

theorem normForm_character_zero {T : Finset (QuadraticBaseChange₂ a b A)} (hT : LatticeQuotientRepresentatives.Rep (ScaledIntegerLattice (F := F) 1) (ScaledIntegerLattice p) T) {x : A} (hx : nu F x ≤ nu F (p : A)) :
    ∑ w ∈ T, NormFormCharacter lam ψ (c0 δ p * x) w = T.card := by
  have : ∀ w ∈ T, NormFormCharacter lam ψ (c0 δ p * x) w = 1 := by
    intro w hw
    unfold NormFormCharacter
    apply C.hψ.1 _ (dl1 C _)
    rw [nu_mul, nu_mul, ← nu_c0 C, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (nu_nonneg _)
    calc nu F x * nu F (QuadraticAlgebra.norm w) ≤ nu F (p : A) * 1 :=
          mul_le_mul hx (nuN C (hT.1 w hw)) (nu_nonneg _) (nu_nonneg _)
      _ = nu F (p : A) := mul_one _
  rw [Finset.sum_congr rfl this]
  simp

theorem normForm_character_unit {T : Finset (QuadraticBaseChange₂ a b A)} (hT : LatticeQuotientRepresentatives.Rep (ScaledIntegerLattice (F := F) 1) (ScaledIntegerLattice p) T) {x : A} (hx : nu F x = 1) :
    ∑ w ∈ T, NormFormCharacter lam ψ (c0 δ p * x) w = ∑ w ∈ T, NormFormCharacter lam ψ (c0 δ p) w := by
  haveI := C.hl.proper
  obtain ⟨v, hv⟩ := UnitaryTraceFormula.Fl.QuadraticNormArithmetic.exists_norm_eq_of_spectralNorm (a := a) (b := b) C.hl C.h hx
  have hv1 : nB (F := F) v = 1 := by
    have e := nu_norm_eq_nB_sq C.hl C.h C.hn v
    rw [hv, hx] at e
    have : nB (F := F) v ^ 2 = 1 ^ 2 := by rw [← e, one_pow]
    exact (sq_eq_sq₀ (zero_le_nB _) zero_le_one).1 this
  have hx0 : x ≠ 0 := by
    intro e
    rw [e] at hx
    have : nu F (0 : A) = 0 := spectralNorm_zero
    rw [this] at hx
    exact absurd hx (by norm_num)
  have hu : IsUnit v := QuadraticAlgebra.isUnit_iff_norm_isUnit.2 (by rw [hv]; exact isUnit_iff_ne_zero.2 hx0)
  obtain ⟨v', rfl⟩ := hu
  have m1 : ∀ z, z ∈ ScaledIntegerLattice (a := a) (b := b) (F := F) 1 ↔ (v' : QuadraticBaseChange₂ a b A) * z ∈ ScaledIntegerLattice (F := F) 1 := by
    intro z
    rw [mem1 C, mem1 C, quadraticMaxNorm_mul C.hl C.h C.hn, hv1, one_mul]
  have m2 : ∀ z, z ∈ ScaledIntegerLattice (a := a) (b := b) (F := F) p ↔ (v' : QuadraticBaseChange₂ a b A) * z ∈ ScaledIntegerLattice (F := F) p := by
    intro z
    rw [mem_scaledIntegerLattice₂ C, mem_scaledIntegerLattice₂ C, quadraticMaxNorm_mul C.hl C.h C.hn, hv1, one_mul]
  have hT' := rep_mul v' m1 m2 hT
  have hper := periodic_scaledIntegerLattice_of_nu_le (lam := lam) (ψ := ψ) C (c := c0 δ p) (nu_c0 C).le
  rw [← normForm_sum_representatives C hT (c0 δ p), ← LatticeQuotientRepresentatives.rep_sum_eq hT' hT hper,
    Finset.sum_image (fun s _ t _ e => (Units.mul_right_inj v').1 e)]
  refine Finset.sum_congr rfl fun w hw => ?_
  unfold fe
  rw [if_pos ((m1 w).1 (hT.1 w hw))]
  unfold NormFormCharacter
  have e : QuadraticAlgebra.norm ((v' : QuadraticBaseChange₂ a b A) * w) = x * QuadraticAlgebra.norm w := by rw [map_mul, hv]
  rw [e, mul_assoc]

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon FourierIndexRatio

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F} {ψ : AddChar F ℂ}
variable {δ p : Aˣ} (C : Ctx q ϖ a b lam ψ δ p)
include C

theorem normForm_character_sum {T : Finset (QuadraticBaseChange₂ a b A)} (hT : LatticeQuotientRepresentatives.Rep (ScaledIntegerLattice (F := F) 1) (ScaledIntegerLattice p) T) {TA : Finset A}
    (hA : LatticeQuotientRepresentatives.Rep (IntegralClosureLattice F A) (sc p (IntegralClosureLattice F A)) TA) :
    ∑ x ∈ TA, ∑ w ∈ T, NormFormCharacter lam ψ (c0 δ p * x) w = TA.card := by
  rw [Finset.sum_comm]
  have hin : ∀ w ∈ T, ∑ x ∈ TA, NormFormCharacter lam ψ (c0 δ p * x) w = if w ∈ ScaledIntegerLattice (F := F) p then (TA.card : ℂ) else 0 := by
    intro w hw
    have hw1 := hT.1 w hw
    have hy1 := nuN C hw1
    by_cases hwp : w ∈ ScaledIntegerLattice (F := F) p
    · rw [if_pos hwp]
      have hb := (mem_scaledIntegerLattice₂ C).1 hwp
      have hy : nu F (QuadraticAlgebra.norm w) ≤ nu F (p : A) := by
        rw [nu_norm_eq_nB_sq C.hl C.h C.hn, sq]
        calc nB (F := F) w * nB (F := F) w ≤ 1 * nu F (p : A) :=
              mul_le_mul ((mem1 C).1 hw1) hb (zero_le_nB _) zero_le_one
          _ = nu F (p : A) := one_mul _
      have : ∀ x ∈ TA, NormFormCharacter lam ψ (c0 δ p * x) w = 1 := by
        intro x hx
        have hx1 := (mem_iff_nu_le_one C).1 (hA.1 x hx)
        unfold NormFormCharacter
        apply C.hψ.1 _ (dl1 C _)
        rw [nu_mul, nu_mul, ← nu_c0 C, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (nu_nonneg _)
        calc nu F x * nu F (QuadraticAlgebra.norm w) ≤ 1 * nu F (p : A) :=
              mul_le_mul hx1 hy (nu_nonneg _) zero_le_one
          _ = nu F (p : A) := one_mul _
      rw [Finset.sum_congr rfl this]
      simp
    · rw [if_neg hwp]
      set y := QuadraticAlgebra.norm w with hy
      have hny : ¬ nu F y ≤ nu F (p : A) := by
        intro c
        apply hwp
        rw [mem_scaledIntegerLattice₂ C]
        apply nB_discriminant C
        have h1 : nB (F := F) w ^ 2 < 1 := by
          rw [← nu_norm_eq_nB_sq C.hl C.h C.hn]
          exact lt_of_le_of_lt c (nu_p1 C)
        by_contra h2
        have h3 : 1 ≤ nB (F := F) w := not_lt.1 h2
        have := one_le_pow₀ (n := 2) h3
        linarith
      have hc : ¬ nu F (c0 δ p * y) ≤ nu F (δ : A) := by
        intro c
        apply hny
        rw [nu_mul, ← nu_c0 C] at c
        exact le_of_mul_le_mul_left c (nu_pos_of_dual_generator C)
      obtain ⟨m, hm, hne⟩ := LatticeVolumeRatio.exists_char_ne C.hl (good_b0 C.hnd) C.hψ (dl2 C hc)
      have hm1 := (mem_iff_nu_le_one C).1 hm
      refine LatticeQuotientRepresentatives.sum_twist hA (a := m) (w := ψ (IntegralClosureIndex.b0 lam m (c0 δ p * y))) ?_ hm hne ?_
      · intro x m' hm'
        have hm2 := (mem_scaled_integers_iff C).1 hm'
        show ψ (lam (c0 δ p * (x + m') * y)) = ψ (lam (c0 δ p * x * y))
        have e : c0 δ p * (x + m') * y = c0 δ p * x * y + c0 δ p * m' * y := by ring
        rw [e, map_add, AddChar.map_add_eq_mul]
        have hz : ψ (lam (c0 δ p * m' * y)) = 1 := by
          apply C.hψ.1 _ (dl1 C _)
          rw [nu_mul, nu_mul, ← nu_c0 C, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (nu_nonneg _)
          calc nu F m' * nu F y ≤ nu F (p : A) * 1 := mul_le_mul hm2 hy1 (nu_nonneg _) (nu_nonneg _)
            _ = nu F (p : A) := mul_one _
        rw [hz, mul_one]
      · intro x
        show ψ (lam (c0 δ p * (x + m) * y)) = ψ (lam (m * (c0 δ p * y))) * ψ (lam (c0 δ p * x * y))
        have e : c0 δ p * (x + m) * y = m * (c0 δ p * y) + c0 δ p * x * y := by ring
        rw [e, map_add, AddChar.map_add_eq_mul]
  rw [Finset.sum_congr rfl hin]
  obtain ⟨t₀, h0, h1, h2⟩ := rep_zero hT
  rw [Finset.sum_eq_single t₀, if_pos h1]
  · intro t ht hne
    rw [if_neg (fun c => hne (h2 t ht c))]
  · intro c; exact absurd h0 c

theorem gauss {T : Finset (QuadraticBaseChange₂ a b A)} (hT : LatticeQuotientRepresentatives.Rep (ScaledIntegerLattice (F := F) 1) (ScaledIntegerLattice p) T) {ε : Aˣ} (hε : algebraNormValuation ϖ ε = 0) :
    ∑ w ∈ T, NormFormCharacter lam ψ (c0 δ p * (ε : A)) w = -((q : ℂ) ^ algebraNormValuation ϖ p) := by
  have hl := C.hl
  have hO := isLattice_integralClosureLattice (E := A) hl
  have hPle : sc p (IntegralClosureLattice F A) ≤ IntegralClosureLattice F A := fun x hx => (mem_iff_nu_le_one C).2 (((mem_scaled_integers_iff C).1 hx).trans (nu_p1 C).le)
  obtain ⟨TA, hA⟩ := rep_ex hl hO (lat_sc hl p hO)
  obtain ⟨x₀, h0, h1, h2⟩ := rep_zero hA
  have hs := normForm_character_sum (lam := lam) (ψ := ψ) C hT hA
  rw [← Finset.add_sum_erase TA _ h0, normForm_character_zero C hT ((mem_scaled_integers_iff C).1 h1)] at hs
  set c₁ := ∑ w ∈ T, NormFormCharacter lam ψ (c0 δ p) w with hc₁
  have hr : ∀ x ∈ TA.erase x₀, ∑ w ∈ T, NormFormCharacter lam ψ (c0 δ p * x) w = c₁ := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
    have h3 : ¬ nu F x ≤ nu F (p : A) := fun c => hx1 (h2 x hx2 ((mem_scaled_integers_iff C).2 c))
    have h4 : nu F x ≤ 1 := (mem_iff_nu_le_one C).1 (hA.1 x hx2)
    have h5 : nu F x = 1 := by
      rcases h4.lt_or_eq with h6 | h6
      · exact absurd (disc C h6) h3
      · exact h6
    exact normForm_character_unit C hT h5
  rw [Finset.sum_congr rfl hr, Finset.sum_const, nsmul_eq_mul] at hs
  have hcA := card_A hl p hPle hA
  have hcB := card_B hl C.h C.hn C.hp0 hT
  have q1 : (1 : ℝ) < q := by exact_mod_cast one_lt_q hl
  have hQ : (1 : ℝ) < (q : ℝ) ^ algebraNormValuation ϖ p := one_lt_zpow₀ q1 C.hp0
  have cA : (TA.card : ℂ) = (q : ℂ) ^ algebraNormValuation ϖ p := by
    have : ((TA.card : ℝ) : ℂ) = (((q : ℝ) ^ algebraNormValuation ϖ p : ℝ) : ℂ) := by rw [hcA]
    simpa using this
  have cB : (T.card : ℂ) = (q : ℂ) ^ algebraNormValuation ϖ p * (q : ℂ) ^ algebraNormValuation ϖ p := by
    have : ((T.card : ℝ) : ℂ) = (((q : ℝ) ^ (2 * algebraNormValuation ϖ p) : ℝ) : ℂ) := by rw [hcB]
    have q0 : (q : ℂ) ≠ 0 := by
      have : 1 < q := one_lt_q hl
      exact_mod_cast (by omega : q ≠ 0)
    rw [two_mul] at this
    simpa [zpow_add₀ q0] using this
  have hce : ((TA.erase x₀).card : ℂ) = (TA.card : ℂ) - 1 := by
    have := Finset.card_erase_add_one h0
    have e : (((TA.erase x₀).card + 1 : ℕ) : ℂ) = (TA.card : ℂ) := by rw [this]
    push_cast at e
    rw [← e]; ring
  rw [hce, cA, cB] at hs
  set Q := (q : ℂ) ^ algebraNormValuation ϖ p with hQd
  have hQ1 : Q - 1 ≠ 0 := by
    intro e
    have e1 : Q = 1 := sub_eq_zero.1 e
    have e2 : (((q : ℝ) ^ algebraNormValuation ϖ p : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_one, ← e1, hQd]
      simp
    have e3 := Complex.ofReal_injective e2
    linarith
  have hC : c₁ = -Q := by
    have : (Q - 1) * (c₁ + Q) = 0 := by linear_combination hs
    rcases mul_eq_zero.1 this with h6 | h6
    · exact absurd h6 hQ1
    · exact eq_neg_of_add_eq_zero_left h6
  rw [normForm_character_unit C hT (nu_eq_one_of_normValuation_eq_zero hl hε)]
  exact hC

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon FourierIndexRatio

section gen
variable {F : Type} [NormedField F] [IsUltrametricDist F] {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ}
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {β β' : V → V → F}

def dS (M₀ N : Submodule (oF F) V) (x : V) : Prop := x ∈ M₀ ∧ x ∉ N

theorem latticeIntegral_eq_integral_perp (h : LF F q ϖ) (hb : LatticeVolumeRatio.Good β) (hb' : LatticeVolumeRatio.Good β') (hψ : HasUnitConductor₂ ϖ ψ)
    {M N M₀ : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) (hM₀ : Lat (F := F) M₀)
    (hp : perp β' M = N) (hMN : M ≤ N) (hNM : N ≤ M₀) {e : V → ℂ} (he : Coc β' ψ M e) :
    sint β (fun x => if x ∈ M₀ then e x else 0) = sint β (fun x => if x ∈ N then e x else 0) := by
  have hS1 : IsTranslationStable M (fun x => x ∈ N) := fun x m hm => N.add_mem_iff_left (hMN hm)
  have hS0 : IsTranslationStable M (fun x => x ∈ M₀) := fun x m hm => M₀.add_mem_iff_left (hNM (hMN hm))
  have hS2 : IsTranslationStable M (dS M₀ N) := fun x m hm => by
    show (x + m ∈ M₀ ∧ x + m ∉ N) ↔ (x ∈ M₀ ∧ x ∉ N)
    rw [M₀.add_mem_iff_left (hNM (hMN hm)), N.add_mem_iff_left (hMN hm)]
  have s1 := schwartzBruhat_twist h hb' hψ hM hN he hS1 (fun x hx => hx)
  have s2 := schwartzBruhat_twist h hb' hψ hM hM₀ he hS2 (fun x hx => hx.1)
  have v2 : sint β (fun x => if dS M₀ N x then e x else 0) = 0 :=
    tw_van h hb hb' hψ hM hM₀ (by rw [hp]; exact hMN) he hS2 (fun x hx => hx.1) (fun x hx => by rw [hp]; exact hx.2)
  have e0 : (fun x => if x ∈ M₀ then e x else 0) =
      fun x => (if x ∈ N then e x else 0) + (if dS M₀ N x then e x else 0) := by
    funext x
    by_cases h1 : x ∈ N
    · rw [if_pos (hNM h1), if_pos h1, if_neg (show ¬ dS M₀ N x from fun c => c.2 h1), add_zero]
    · by_cases h2 : x ∈ M₀
      · rw [if_pos h2, if_neg h1, if_pos (show dS M₀ N x from ⟨h2, h1⟩), zero_add]
      · rw [if_neg h2, if_neg h1, if_neg (show ¬ dS M₀ N x from fun c => h2 c.1), add_zero]
  rw [e0, LatticeVolumeRatio.schwartzIntegral_add h hb hψ s1 s2, v2, add_zero]

theorem four_sq (h : LF F q ϖ) (hb : LatticeVolumeRatio.Good β) (hb' : LatticeVolumeRatio.Good β') (hψ : HasUnitConductor₂ ϖ ψ)
    {M N M₀ : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) (hM₀ : Lat (F := F) M₀)
    (hp : perp β' M = N) (hMN : M ≤ N) (hNM : N ≤ M₀) {e : V → ℂ} (he : Coc β' ψ M e) {y s : V} {c : ℂ}
    (hc : ∀ x, e x * ψ (β x y) = c * e (x + s)) :
    four β ψ (fun x => if x ∈ M₀ then e x else 0) y =
      c * (if s ∈ M₀ then sint β (fun x => if x ∈ N then e x else 0) else 0) := by
  have hS : IsTranslationStable M (fun z => z - s ∈ M₀) := fun x m hm => by
    show x + m - s ∈ M₀ ↔ x - s ∈ M₀
    rw [show x + m - s = (x - s) + m by abel, M₀.add_mem_iff_left (hNM (hMN hm))]
  have hW := LatticeVolumeRatio.lat_add_vec hM₀ s
  have hSW : ∀ z, z - s ∈ M₀ → z ∈ M₀ ⊔ Submodule.span (oF F) {s} := fun z hz => by
    have : z = (z - s) + s := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hz) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self s))
  have sg := schwartzBruhat_twist h hb' hψ hM hW he hS hSW
  have e1 : (fun x => (if x ∈ M₀ then e x else 0) * ψ (β x y)) =
      fun x => c * (fun z => if z - s ∈ M₀ then e z else 0) (x + s) := by
    funext x
    beta_reduce
    rw [add_sub_cancel_right]
    by_cases hx : x ∈ M₀
    · rw [if_pos hx, if_pos hx, hc]
    · rw [if_neg hx, if_neg hx, zero_mul, mul_zero]
  unfold four
  rw [e1, LatticeVolumeRatio.schwartzIntegral_smul h hb hψ c (LatticeVolumeRatio.isSchwartzBruhat_translate h sg s), LatticeVolumeRatio.schwartzIntegral_translate h hb hψ sg s]
  congr 1
  by_cases hs : s ∈ M₀
  · rw [if_pos hs, ← latticeIntegral_eq_integral_perp h hb hb' hψ hM hN hM₀ hp hMN hNM he]
    congr 1
    funext z
    have : z - s ∈ M₀ ↔ z ∈ M₀ := by
      rw [sub_eq_add_neg]; exact M₀.add_mem_iff_left (M₀.neg_mem hs)
    simp only [this]
  · rw [if_neg hs]
    refine tw_van h hb hb' hψ hM hW (by rw [hp]; exact hMN) he hS hSW ?_
    intro z hz hzN
    rw [hp] at hzN
    apply hs
    have : s = z - (z - s) := by abel
    rw [this]
    exact M₀.sub_mem (hNM hzN) hz

end gen

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F} {ψ : AddChar F ℂ}

lemma bU_eq_lam_trB_star_mul (h : A) (x y : QuadraticBaseChange₂ a b A) : bU lam h x y = lam (h * trB (star x * y)) := by
  unfold bU
  rw [mul_assoc, quadraticTrace_scalar_mul]

lemma eq_ite_mem_scaledIntegerLattice (u : Aˣ) (t : A) : ub a b lam ψ u t = fun w => if w ∈ ScaledIntegerLattice (F := F) u then NormFormCharacter lam ψ t w else 0 := by
  funext w
  unfold ub NormFormCharacter
  simp only [mem_Ob']

variable {δ p : Aˣ} (C : Ctx q ϖ a b lam ψ δ p)
include C

lemma nu_units_mul (s t : Aˣ) : nu F ((s * t : Aˣ) : A) = nu F (s : A) * nu F (t : A) := by
  rw [Units.val_mul, nu_mul]

lemma cocycle_Ee_of_vN_le (t r : Aˣ) (hv : algebraNormValuation ϖ δ ≤ algebraNormValuation ϖ (t * r * r)) :
    Coc (bU (a := a) (b := b) lam (t : A)) ψ (ScaledIntegerLattice (F := F) r) (NormFormCharacter lam ψ (t : A)) := by
  intro x m hm
  have hm1 := (mem_scaledIntegerLattice C.hl C.h C.hn).1 hm
  have hz : ψ (lam ((t : A) * QuadraticAlgebra.norm m)) = 1 := by
    apply C.hψ.1 _ (dl1 C _)
    have h1 := (nu_le_nu_iff_normValuation_le C.hl (t * r * r) δ).2 hv
    rw [nu_units_mul C, nu_units_mul C] at h1
    rw [nu_mul, nu_norm_eq_nB_sq C.hl C.h C.hn, sq]
    refine le_trans ?_ h1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hm1 hm1 (zero_le_nB _) (nu_nonneg _)) (nu_nonneg _)
  unfold NormFormCharacter
  rw [bU_eq_lam_trB_star_mul, N_add]
  have e : (t : A) * (QuadraticAlgebra.norm x + QuadraticAlgebra.norm m + trB (star x * m)) =
      (t : A) * QuadraticAlgebra.norm m + ((t : A) * QuadraticAlgebra.norm x + (t : A) * trB (star x * m)) := by ring
  rw [e, map_add, AddChar.map_add_eq_mul, hz, one_mul, map_add, AddChar.map_add_eq_mul]

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon FourierIndexRatio

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F} {ψ : AddChar F ℂ}

lemma N_mk0 (c : A) (y : QuadraticBaseChange₂ a b A) : QuadraticAlgebra.norm ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * y) = c ^ 2 * QuadraticAlgebra.norm y := by
  rw [map_mul]
  congr 1
  rw [QuadraticAlgebra.norm_def]
  simp [sq]

variable {δ p : Aˣ} (C : Ctx q ϖ a b lam ψ δ p)
include C

lemma q0 : (q : ℂ) ≠ 0 := by
  have : 1 < q := one_lt_q C.hl
  exact_mod_cast (by omega : q ≠ 0)

lemma mem_scale (r s : Aˣ) (x : QuadraticBaseChange₂ a b A) :
    x ∈ ScaledIntegerLattice (F := F) s ↔ ((uB r : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * x ∈ ScaledIntegerLattice (F := F) (r * s) := by
  rw [mem_scaledIntegerLattice C.hl C.h C.hn, mem_scaledIntegerLattice C.hl C.h C.hn]
  show _ ↔ nB (F := F) ((⟨(r : A), 0⟩ : QuadraticBaseChange₂ a b A) * x) ≤ _
  rw [quadraticMaxNorm_mul C.hl C.h C.hn, nB_mk_zero_im, nu_units_mul C]
  exact (mul_le_mul_iff_right₀ (nu_pos r)).symm

theorem int_even (t hh : Aˣ) (k : ℤ) (hD : algebraNormValuation ϖ (δ * t⁻¹) = (2 * k) * algebraNormValuation ϖ p) :
    sint (bU (a := a) (b := b) lam (hh : A)) (fun x => if x ∈ ScaledIntegerLattice (F := F) (p ^ k) then NormFormCharacter lam ψ (t : A) x else 0) =
      (q : ℂ) ^ algebraNormValuation ϖ (t * hh⁻¹) := by
  have hl := C.hl
  have hu := Ub_of_LF hl
  haveI := hl.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  have gb := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hl C.h C.hnd hh
  have gt := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hl C.h C.hnd t
  simp only [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub hu] at hD
  have he := cocycle_Ee_of_vN_le (a := a) (b := b) C t (p ^ k) (by
    simp only [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_zpow_of_Ub hu]
    exact le_of_eq (by linear_combination hD))
  have hE : ∀ x ∈ ScaledIntegerLattice (a := a) (b := b) (F := F) (p ^ k), NormFormCharacter lam ψ (t : A) x = 1 := by
    intro x hx
    have := he 0 x hx
    rw [zero_add, gt.zero_l] at this
    rw [this]
    simp [NormFormCharacter]
  have e0 : (fun x => if x ∈ ScaledIntegerLattice (a := a) (b := b) (F := F) (p ^ k) then NormFormCharacter lam ψ (t : A) x else 0) =
      fun x => if x ∈ ScaledIntegerLattice (a := a) (b := b) (F := F) (p ^ k) then (1 : ℂ) else 0 := by
    funext x
    by_cases hx : x ∈ ScaledIntegerLattice (a := a) (b := b) (F := F) (p ^ k)
    · rw [if_pos hx, if_pos hx, hE x hx]
    · rw [if_neg hx, if_neg hx]
  rw [e0, latticeIntegral_indicator hl gb C.hψ (isLattice_scaledIntegerLattice hl C.h _), vol_scaledIntegerLattice hl C.h C.hnd C.hδ]
  have ev : algebraNormValuation ϖ (δ * (hh * p ^ k * p ^ k)⁻¹) = algebraNormValuation ϖ (t * hh⁻¹) := by
    simp only [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_zpow_of_Ub hu]
    linear_combination hD
  rw [ev]
  push_cast
  rfl

theorem int_odd (t hh : Aˣ) (k : ℤ) (hD : algebraNormValuation ϖ (δ * t⁻¹) = (2 * k + 1) * algebraNormValuation ϖ p) :
    sint (bU (a := a) (b := b) lam (hh : A)) (fun x => if x ∈ ScaledIntegerLattice (F := F) (p ^ k) then NormFormCharacter lam ψ (t : A) x else 0) =
      -((q : ℂ) ^ algebraNormValuation ϖ (t * hh⁻¹)) := by
  have hl := C.hl
  have hu := Ub_of_LF hl
  haveI := hl.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  have gb := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hl C.h C.hnd hh
  have gt := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hl C.h C.hnd t
  simp only [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub hu] at hD
  set r := p ^ k with hr
  have hvr : algebraNormValuation ϖ r = k * algebraNormValuation ϖ p := UnitaryTraceFormula.OrbitalIntegralFormula.vN_zpow_of_Ub hu p k
  have hM := isLattice_scaledIntegerLattice (a := a) (b := b) (F := F) hl C.h (r * p)
  have hN := isLattice_scaledIntegerLattice (a := a) (b := b) (F := F) hl C.h r
  have hperp : perp (bU (a := a) (b := b) lam (t : A)) (ScaledIntegerLattice (F := F) (r * p)) = ScaledIntegerLattice r := by
    rw [perp_scaledIntegerLattice hl C.h C.hnd C.hδ]
    apply Ob_congr_of_vN_eq hl C.h C.hn
    simp only [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub hu, hvr]
    linear_combination hD
  have hMN : ScaledIntegerLattice (a := a) (b := b) (F := F) (r * p) ≤ ScaledIntegerLattice r := Ob_le_of_vN_le hl C.h C.hn (by
    rw [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu]; linarith [C.hp0])
  have he := cocycle_Ee_of_vN_le (a := a) (b := b) C t (r * p) (by
    simp only [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, hvr]
    linarith [C.hp0, hD])
  have hS : IsTranslationStable (ScaledIntegerLattice (a := a) (b := b) (F := F) (r * p)) (fun x => x ∈ ScaledIntegerLattice (a := a) (b := b) (F := F) r) :=
    fun x m hm => Submodule.add_mem_iff_left _ (hMN hm)
  have hsch := schwartzBruhat_twist hl gt C.hψ hM hN he hS (fun x hx => hx)
  have hper : LatticeVolumeRatio.Per (ScaledIntegerLattice (a := a) (b := b) (F := F) (r * p))
      (fun x => if x ∈ ScaledIntegerLattice (a := a) (b := b) (F := F) r then NormFormCharacter lam ψ (t : A) x else 0) := by
    intro x m hm
    beta_reduce
    by_cases hx : x ∈ ScaledIntegerLattice (a := a) (b := b) (F := F) r
    · rw [if_pos hx, if_pos ((hS x m hm).2 hx), he x m hm]
      have hx' : x ∈ perp (bU (a := a) (b := b) lam (t : A)) (ScaledIntegerLattice (F := F) (r * p)) := by rw [hperp]; exact hx
      have := (LatticeVolumeRatio.mem_perp gt).1 hx' m hm
      rw [gt.symm] at this
      rw [C.hψ.1 _ this, mul_one]
    · rw [if_neg hx, if_neg (fun c => hx ((hS x m hm).1 c))]
  obtain ⟨T₀, hT₀⟩ := rep_ex hl (isLattice_scaledIntegerLattice (a := a) (b := b) (F := F) hl C.h 1) (isLattice_scaledIntegerLattice (a := a) (b := b) (F := F) hl C.h p)
  have hT := rep_mul (L₂' := ScaledIntegerLattice (F := F) r) (L₂ := ScaledIntegerLattice (F := F) (r * p)) (uB r)
    (fun x => by have := mem_scale C r 1 x; rwa [mul_one] at this) (mem_scale C r p) hT₀
  rw [latticeIntegral_representatives hl gb C.hψ hM hT hper hsch (fun x hx => if_neg hx), vol_scaledIntegerLattice hl C.h C.hnd C.hδ,
    Finset.sum_image (fun s _ t _ e => (Units.mul_right_inj _).1 e)]
  let ε : Aˣ := t * r * r * p * δ⁻¹
  have hε : algebraNormValuation ϖ ε = 0 := by
    simp only [ε, UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub hu, hvr]
    linear_combination -hD
  have hc : c0 δ p * (ε : A) = (t : A) * (r : A) ^ 2 := by
    simp only [ε, c0, Units.val_mul, Units.val_inv_eq_inv_val]
    have d0 : (δ : A) ≠ 0 := δ.ne_zero
    have p0 : (p : A) ≠ 0 := p.ne_zero
    field_simp
  have hs : ∀ w ∈ T₀, (if ((uB r : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * w ∈ ScaledIntegerLattice (a := a) (b := b) (F := F) r then
      NormFormCharacter lam ψ (t : A) (((uB r : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * w) else 0) = NormFormCharacter lam ψ (c0 δ p * (ε : A)) w := by
    intro w hw
    have h1 : ((uB r : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * w ∈ ScaledIntegerLattice (a := a) (b := b) (F := F) r := by
      have := (mem_scale C r 1 w).1 (hT₀.1 w hw)
      rwa [mul_one] at this
    rw [if_pos h1, hc]
    unfold NormFormCharacter
    show ψ (lam ((t : A) * QuadraticAlgebra.norm ((⟨(r : A), 0⟩ : QuadraticBaseChange₂ a b A) * w))) = _
    rw [N_mk0, mul_assoc]
  rw [Finset.sum_congr rfl hs, gauss C hT₀ hε]
  have ev : algebraNormValuation ϖ (δ * (hh * (r * p) * (r * p))⁻¹) + algebraNormValuation ϖ p = algebraNormValuation ϖ (t * hh⁻¹) := by
    simp only [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub hu, hvr]
    linear_combination hD
  rw [← ev, zpow_add₀ (q0 C)]
  push_cast
  ring

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
namespace NormFormValuation
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.LatticeSignEpsilon FourierIndexRatio

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F} {lam : A →ₗ[F] F} {ψ : AddChar F ℂ}
variable {δ p : Aˣ} (C : Ctx q ϖ a b lam ψ δ p)
include C

theorem int_val (hodd : Odd (algebraNormValuation ϖ p)) (hh t : Aˣ) (k D : ℤ) (hD : algebraNormValuation ϖ (δ * t⁻¹) = D * algebraNormValuation ϖ p) (hk : k = D / 2) :
    sint (bU (a := a) (b := b) lam (hh : A)) (fun x => if x ∈ ScaledIntegerLattice (F := F) (p ^ k) then NormFormCharacter lam ψ (t : A) x else 0) =
      (-1 : ℂ) ^ algebraNormValuation ϖ (δ * t⁻¹) * (q : ℂ) ^ algebraNormValuation ϖ (t * hh⁻¹) := by
  rcases Int.even_or_odd' D with ⟨c, hc | hc⟩
  · have hck : c = k := by omega
    subst hck
    rw [int_even C t hh c (by rw [hD, hc])]
    have : Even (algebraNormValuation ϖ (δ * t⁻¹)) := by
      rw [hD, hc]; exact Even.mul_right (even_two_mul c) _
    rw [this.neg_one_zpow, one_mul]
  · have hck : c = k := by omega
    subst hck
    rw [int_odd C t hh c (by rw [hD, hc])]
    have : Odd (algebraNormValuation ϖ (δ * t⁻¹)) := by
      rw [hD, hc]; exact Odd.mul (odd_two_mul_add_one c) hodd
    rw [this.neg_one_zpow, neg_one_mul]

theorem core (hodd : Odd (algebraNormValuation ϖ p)) (hh u t : Aˣ)
    (hreg : IsIntegral (oF F) ((((t * u * u)⁻¹ : Aˣ) : A) * δ)) :
    four (bU lam (hh : A)) ψ (ub a b lam ψ u t) = fun y =>
      ((-1 : ℂ) ^ algebraNormValuation ϖ (δ * t⁻¹) * (q : ℂ) ^ algebraNormValuation ϖ (t * hh⁻¹)) *
        ub a b lam ψ (t * u * hh⁻¹) (-((hh : A) ^ 2) * ((t⁻¹ : Aˣ) : A)) y := by
  have hl := C.hl
  have hu := Ub_of_LF hl
  haveI := hl.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  have gb := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hl C.h C.hnd hh
  have gt := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hl C.h C.hnd t
  obtain ⟨D, hD⟩ := C.hp (δ * t⁻¹)
  obtain ⟨j, hj⟩ := C.hp u
  have hvp := C.hp0
  have hD' := hD
  simp only [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub hu] at hD'
  have h2j : 2 * j ≤ D := by
    have h1 : nu F ((((t * u * u)⁻¹ * δ : Aˣ)) : A) ≤ nu F (((1 : Aˣ)) : A) := by
      have e : nu F (((1 : Aˣ)) : A) = 1 := spectralNorm_one
      rw [e, Units.val_mul]
      exact nu_int.1 hreg
    rw [nu_le_nu_iff_normValuation_le hl] at h1
    simp only [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_one_of_Ub hu, hj] at h1
    have : 0 ≤ (D - 2 * j) * algebraNormValuation ϖ p := by linarith
    have := nonneg_of_mul_nonneg_left this hvp
    omega
  set k := D / 2 with hk
  set ρ := D - k with hρ
  have hvk : algebraNormValuation ϖ (p ^ k) = k * algebraNormValuation ϖ p := UnitaryTraceFormula.OrbitalIntegralFormula.vN_zpow_of_Ub hu p k
  have hvρ : algebraNormValuation ϖ (p ^ ρ) = ρ * algebraNormValuation ϖ p := UnitaryTraceFormula.OrbitalIntegralFormula.vN_zpow_of_Ub hu p ρ
  have hM := isLattice_scaledIntegerLattice (a := a) (b := b) (F := F) hl C.h (p ^ ρ)
  have hN := isLattice_scaledIntegerLattice (a := a) (b := b) (F := F) hl C.h (p ^ k)
  have hM₀ := isLattice_scaledIntegerLattice (a := a) (b := b) (F := F) hl C.h u
  have hperp : perp (bU (a := a) (b := b) lam (t : A)) (ScaledIntegerLattice (F := F) (p ^ ρ)) = ScaledIntegerLattice (p ^ k) := by
    rw [perp_scaledIntegerLattice hl C.h C.hnd C.hδ]
    apply Ob_congr_of_vN_eq hl C.h C.hn
    simp only [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, UnitaryTraceFormula.OrbitalIntegralFormula.vN_inv_of_Ub hu, hvk, hvρ]
    rw [hρ]
    linear_combination hD'
  have hkρ : k ≤ ρ := by omega
  have hMN : ScaledIntegerLattice (a := a) (b := b) (F := F) (p ^ ρ) ≤ ScaledIntegerLattice (p ^ k) := Ob_le_of_vN_le hl C.h C.hn (by
    rw [hvk, hvρ]; exact mul_le_mul_of_nonneg_right hkρ hvp.le)
  have hNM : ScaledIntegerLattice (a := a) (b := b) (F := F) (p ^ k) ≤ ScaledIntegerLattice u := Ob_le_of_vN_le hl C.h C.hn (by
    rw [hvk, hj]; exact mul_le_mul_of_nonneg_right (by omega) hvp.le)
  have he := cocycle_Ee_of_vN_le (a := a) (b := b) C t (p ^ ρ) (by
    simp only [UnitaryTraceFormula.OrbitalIntegralFormula.normValuation_mul₂ hu, hvρ]
    have : D * algebraNormValuation ϖ p ≤ (2 * ρ) * algebraNormValuation ϖ p := mul_le_mul_of_nonneg_right (by omega) hvp.le
    linarith)
  funext y
  have hTT : (t : A) * ((t⁻¹ : Aˣ) : A) = 1 := by rw [Units.mul_inv]
  set c : A := (hh : A) * ((t⁻¹ : Aˣ) : A) with hc
  set s : QuadraticBaseChange₂ a b A := (⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * y with hs
  have hcross : ∀ x, NormFormCharacter lam ψ (t : A) x * ψ (bU lam (hh : A) x y) =
      NormFormCharacter lam ψ (-((hh : A) ^ 2) * ((t⁻¹ : Aˣ) : A)) y * NormFormCharacter lam ψ (t : A) (x + s) := by
    intro x
    unfold NormFormCharacter
    rw [bU_eq_lam_trB_star_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← map_add, ← map_add, N_add]
    have e1 : QuadraticAlgebra.norm s = c ^ 2 * QuadraticAlgebra.norm y := N_mk0 c y
    have e2 : trB (star x * s) = c * trB (star x * y) := by
      rw [← quadraticTrace_scalar_mul, hs]; congr 1; ring
    rw [e1, e2, hc]
    congr 2
    linear_combination (-((hh : A) ^ 2 * ((t⁻¹ : Aˣ) : A) * QuadraticAlgebra.norm y) - (hh : A) * trB (star x * y)) * hTT
  rw [eq_ite_mem_scaledIntegerLattice, eq_ite_mem_scaledIntegerLattice, four_sq hl gb gt C.hψ hM hN hM₀ hperp hMN hNM he hcross, int_val C hodd hh t k D hD hk]
  have hiff : s ∈ ScaledIntegerLattice (F := F) u ↔ y ∈ ScaledIntegerLattice (F := F) (t * u * hh⁻¹) := by
    rw [mem_Ob', mem_Ob']
    have e : algebraMap A (QuadraticBaseChange₂ a b A) ((u⁻¹ : Aˣ) : A) * s =
        algebraMap A (QuadraticBaseChange₂ a b A) (((t * u * hh⁻¹)⁻¹ : Aˣ) : A) * y := by
      rw [hs, ← mul_assoc]
      congr 1
      show algebraMap A (QuadraticBaseChange₂ a b A) ((u⁻¹ : Aˣ) : A) * algebraMap A (QuadraticBaseChange₂ a b A) c = _
      rw [← map_mul]
      congr 1
      simp only [hc, Units.val_mul, Units.val_inv_eq_inv_val]
      have u0 : (u : A) ≠ 0 := u.ne_zero
      have t0 : (t : A) ≠ 0 := t.ne_zero
      have h0 : (hh : A) ≠ 0 := hh.ne_zero
      field_simp
    rw [e]
  beta_reduce
  by_cases hsu : s ∈ ScaledIntegerLattice (F := F) u
  · rw [if_pos hsu, if_pos (hiff.1 hsu)]
    ring
  · rw [if_neg hsu, if_neg (fun c' => hsu (hiff.2 c'))]
    ring

end NormFormValuation

theorem pg2 : UnitaryBallFourierTransform := by
  unfold UnitaryBallFourierTransform AllF
  intro F _ q ϖ a b A _ _ lam ψ hWG hfield hn hh u δ t hδ hreg
  have hodd0 := existsNormOddValuation_holds F q ϖ a b A lam ψ hWG hfield hn
  obtain ⟨hF, hq, hfd, hred, hnd, hψ⟩ := hWG
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field A := hfield.toField
  obtain ⟨p, hp0, hp⟩ := UnitaryTraceFormula.OrbitalIntegralFormula.unif (A := A) (NormFormValuation.Ub_of_LF hF)
  obtain ⟨t₁, ht₁⟩ := hodd0
  have hodd : Odd (algebraNormValuation ϖ p) := by
    obtain ⟨j, hj⟩ := hp t₁
    rw [hj] at ht₁
    exact (Int.odd_mul.1 ht₁).2
  have C : NormFormValuation.Ctx q ϖ a b lam ψ δ p := ⟨hF, hq, fun r e => hn ⟨r, e⟩, hnd, hψ, hδ, hp0, hp⟩
  exact NormFormValuation.core C hodd hh u t hreg

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
