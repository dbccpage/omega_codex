import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.CasimirOperator

open NumberField Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceEigenfunctionSpace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalForms GeneralLinearForms.LaplaceEigenvalues

abbrev I0 (n : ℕ) : GL (Fin n) ℝ →* GL (Fin n) ℝ := MonoidHom.id _

theorem lw {n : ℕ} (f : GL (Fin n) ℝ → ℂ) (x : GL (Fin n) ℝ) :
    glLaplacian (I0 n) f x = -(1 / 2) * ∑ a, ∑ b, wd [(a, b), (b, a)] f x := rfl

theorem lin (h1 : ConverseTheoremPreliminaries.St_r1) {n : ℕ} {f f' : GL (Fin n) ℝ → ℂ} {d : ℂ} (c : ℂ)
    (hf : LapAt (I0 n) f d) (hf' : LapAt (I0 n) f' d) : LapAt (I0 n) (c • f + f') d := by
  obtain ⟨hs, he⟩ := hf
  obtain ⟨hs', he'⟩ := hf'
  obtain ⟨hS, hw⟩ := (h1 n f hs).2.2.1 f' c hs'
  refine ⟨hS, fun x => ?_⟩
  have e1 := he x
  have e2 := he' x
  rw [lw] at e1 e2 ⊢
  simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e2, mul_left_comm _ c, e1]
  ring

theorem smooth_zero₆ (n : ℕ) : IsSmoothOnRealGroup (0 : GL (Fin n) ℝ → ℂ) := fun _ => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩

theorem zer (h1 : ConverseTheoremPreliminaries.St_r1) {n : ℕ} (d : ℂ) : LapAt (I0 n) (0 : GL (Fin n) ℝ → ℂ) d := by
  refine ⟨smooth_zero₆ n, fun x => ?_⟩
  rw [lw]
  have hw : ∀ w, wd w (0 : GL (Fin n) ℝ → ℂ) = 0 := fun w => by
    have := ((h1 n 0 (smooth_zero₆ n)).2.2.1 0 1 (smooth_zero₆ n)).2 w
    simpa using this
  simp [hw]

theorem main : ConverseTheoremPreliminaries.St_r1 → LaplaceEigenvalueReductionAlongMap → LaplaceEigenspaceTranslationStable := by
  intro h1 h3 n H _ j l
  refine ⟨{ carrier := {Φ | LapAt j Φ l}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, fun Φ => Iff.rfl, ?_⟩
  · intro a b ha hb
    have ha' := (h3 n H j a l).1 ha
    have hb' := (h3 n H j b l).1 hb
    refine (h3 n H j (a + b) l).2 fun g => ?_
    have := lin h1 1 (ha' g) (hb' g)
    rw [one_smul] at this
    exact this
  · exact (h3 n H j 0 l).2 fun g => zer h1 l
  · intro c a ha
    have ha' := (h3 n H j a l).1 ha
    refine (h3 n H j (c • a) l).2 fun g => ?_
    have := lin h1 c (ha' g) (zer h1 l)
    rw [add_zero] at this
    exact this
  · intro Φ hΦ y
    have h := (h3 n H j Φ l).1 hΦ
    refine ⟨(h3 n H j _ l).2 fun g => ?_, fun hy => (h3 n H j _ l).2 fun g => ?_⟩
    · have := h (y * g)
      simpa only [mul_assoc] using this
    · have := h (g * y)
      have e : (fun x => Φ (g * y * j x)) = fun x => Φ (g * j x * y) := by
        funext x
        rw [mul_assoc, (hy x).eq, mul_assoc]
      rw [e] at this
      exact this

end GeneralLinearForms.Proofs₂.LaplaceEigenfunctionSpace
