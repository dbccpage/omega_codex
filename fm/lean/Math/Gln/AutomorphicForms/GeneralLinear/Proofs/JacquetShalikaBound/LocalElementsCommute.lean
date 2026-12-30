import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.Units
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.SameField.CharactersOfDeterminant
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.InvariantSpace
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.MaximalCompact

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem mkV (hb : AdeleComponentProperties k) (v : Pl k) (z : (v.adicCompletion k)ˣ) :
    ∃ M : (Ad k)ˣ, pinf M.val = 1 ∧ pv v M.val = z.val ∧ ∀ w ≠ v, pv w M.val = 1 := by
  have key : ∀ a b : v.adicCompletion k, a * b = 1 → (1 + ev v (a - 1)) * (1 + ev v (b - 1)) = (1 : Ad k) := by
    intro a b hab
    refine hb.ext _ _ ?_ fun w => ?_
    · simp [(hb.ev v _).1]
    · by_cases hw : w = v
      · subst hw; simp [(hb.ev w _).2.1, hab]
      · simp [(hb.ev v _).2.2 w hw]
  refine ⟨⟨1 + ev v (z.val - 1), 1 + ev v (z⁻¹.val - 1), key _ _ (by simp), key _ _ (by simp)⟩, ?_, ?_, fun w hw => ?_⟩
  · simp [(hb.ev v _).1]
  · simp [(hb.ev v _).2.1]
  · simp [(hb.ev v _).2.2 w hw]

theorem deep (hq : NumberFieldPlaces.St_q1) (hp : TwistsAndConjugates.UniformiserAndDetCompatibility) (hb : AdeleComponentProperties k) (v : Pl k) (C : ℝ) :
    ∃ M : (Ad k)ˣ, IsModulus₂ {v} M ∧ ‖pv v M.val‖ < 1 ∧ ‖pv v M.val‖ * C ≤ 1 := by
  obtain ⟨ϖ, hϖ⟩ := (hp k 1 v).1
  have h1 : ‖ϖ.val‖ = (q v)⁻¹ := by
    have := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
    rw [this, _root_.zpow_neg, zpow_one]
  have h2 : ‖ϖ.val‖ < 1 := by
    rw [h1]; exact inv_lt_one_of_one_lt₀ (by linarith [(hq k).1 v])
  have hx : 0 < 1 / (|C| + 1) := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hx h2
  obtain ⟨M, m1, m2, m3⟩ := mkV hb v (ϖ ^ N)
  have e : ‖pv v M.val‖ = ‖ϖ.val‖ ^ N := by rw [m2]; simp
  have hle : 1 / (|C| + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [abs_nonneg C]
  refine ⟨M, ⟨m1, fun w => ?_, fun w hw => ?_⟩, ?_, ?_⟩
  · by_cases hw : w = v
    · subst hw; rw [e]; exact (hN.trans_le hle).le
    · rw [m3 w hw]; simp
  · rw [m3 w (by simpa using hw)]; simp
  · rw [e]; exact hN.trans_le hle
  · rw [e]
    calc ‖ϖ.val‖ ^ N * C ≤ ‖ϖ.val‖ ^ N * (|C| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) (by positivity)
      _ ≤ 1 / (|C| + 1) * (|C| + 1) := mul_le_mul_of_nonneg_right hN.le (by positivity)
      _ = 1 := by field_simp

theorem near_mono' {S : Set (Pl k)} {M M' : (Ad k)ˣ} {y : G k n} (h : Near S 0 M y)
    (hM : ∀ v ∈ S, ‖pv v M.val‖ ≤ ‖pv v M'.val‖) : Near S 0 M' y := by
  refine ⟨h.1, h.2.1, fun v => ⟨(h.2.2 v).1, fun a b => ?_⟩⟩
  by_cases hv : v ∈ S
  · exact ((h.2.2 v).2 a b).trans (hM v hv)
  · rw [h.2.1 v hv]; simp

theorem eq_finiteEmbedding_of_components_eq_one (hc : AdelicGLComponentProperties k n) {v : Pl k} {y : G k n} (h1 : glInfiniteComponent y = 1) (h2 : ∀ w ≠ v, gv w y = 1) : y = finitePlaceEmbedding v (gv v y) := by
  refine hc.ext _ _ (by rw [h1, (hc.jF v _).1]) fun w => ?_
  by_cases hw : w = v
  · subst hw; rw [(hc.jF w _).2.1]
  · rw [h2 w hw, (hc.jF v _).2.2 w hw]

theorem level_singleton_of_maximalCompact_invariant (hc : AdelicGLComponentProperties k n) {v : Pl k} {φ : G k n → ℂ} (h : ∀ x ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g) (M : (Ad k)ˣ) :
    Lev {v} M φ := by
  intro y g hy
  rw [eq_finiteEmbedding_of_components_eq_one hc (TestFunctionUnits.near_inf hy) (fun w hw => hy.2.1 w (by simpa using hw))]
  exact h _ (hy.2.2 v).1 g

theorem comm_v (hc : AdelicGLComponentProperties k n) {v : Pl k} {d x : G k n} (h1 : glInfiniteComponent d = 1) (h2 : ∀ w ≠ v, gv w d = 1) (hx : gv v x = 1) :
    d * x = x * d := by
  refine hc.ext _ _ (by simp [h1]) fun w => ?_
  by_cases hw : w = v
  · subst hw; simp [hx]
  · simp [h2 w hw]

theorem diagonal_components_eq_one_off_place (hM : MatApi (Ad k) n) {D : (Ad k)ˣ} {v : Pl k} {t : Fin n → (Ad k)ˣ} (hB : Base 1 D {v}ᶜ t) :
    glInfiniteComponent (dg t) = 1 ∧ ∀ w ≠ v, gv w (dg t) = 1 := by
  refine ⟨?_, fun w hw => ?_⟩
  · rw [glInfiniteComponent, (hM.map _ pinf).2.2.1]
    have : (fun i => Units.map pinf.toMonoidHom (t i)) = fun _ => (1 : (EE k)ˣ) := funext fun i => Units.ext (hB i).1
    rw [this]; exact TestFunctionUnits.diagonalGL_const_one_eq_one
  · rw [gv, (hM.map _ (pv w)).2.2.1]
    have : (fun i => Units.map (pv w).toMonoidHom (t i)) = fun _ => (1 : (w.adicCompletion k)ˣ) :=
      funext fun i => Units.ext ((hB i).2.1 w (by simpa using hw))
    rw [this]; exact TestFunctionUnits.diagonalGL_const_one_eq_one

end GeneralLinearForms.Proofs₂.JacquetShalikaComparison
