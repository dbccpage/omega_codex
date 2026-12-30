import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.GroupsHermitianForms

open NumberField Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterLinear
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

abbrev I0 (n : ℕ) : GL (Fin n) ℝ →* GL (Fin n) ℝ := MonoidHom.id _

theorem lin (h1 : ConverseTheoremPreliminaries.St_r1) (h2 : GodementJacquet.CapelliAsIteratedDerivatives) {n : ℕ} {f f' : GL (Fin n) ℝ → ℂ} {l : Multiset ℂ} (c : ℂ)
    (hf : InfAt (I0 n) f l) (hf' : InfAt (I0 n) f' l) : InfAt (I0 n) (c • f + f') l := by
  obtain ⟨hc, hs, he⟩ := hf
  obtain ⟨-, hs', he'⟩ := hf'
  obtain ⟨hS, hw⟩ := (h1 n f hs).2.2.1 f' c hs'
  refine ⟨hc, hS, fun u x => ?_⟩
  obtain ⟨s, k, hk⟩ := h2 n u
  have e1 := he u x
  have e2 := he' u x
  rw [hk f hs x] at e1
  rw [hk f' hs' x] at e2
  rw [hk _ hS x]
  simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [e2, mul_left_comm _ c, ← e1, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

theorem smooth_zero₅ (n : ℕ) : IsSmoothOnRealGroup (0 : GL (Fin n) ℝ → ℂ) := fun _ => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩

theorem zer (h1 : ConverseTheoremPreliminaries.St_r1) (h2 : GodementJacquet.CapelliAsIteratedDerivatives) {n : ℕ} {l : Multiset ℂ} (hl : l.card = n) :
    InfAt (I0 n) (0 : GL (Fin n) ℝ → ℂ) l := by
  refine ⟨hl, smooth_zero₅ n, fun u x => ?_⟩
  obtain ⟨s, k, hk⟩ := h2 n u
  rw [hk _ (smooth_zero₅ n) x]
  have hw : ∀ w, wd w (0 : GL (Fin n) ℝ → ℂ) = 0 := fun w => by
    have := ((h1 n 0 (smooth_zero₅ n)).2.2.1 0 1 (smooth_zero₅ n)).2 w
    simpa using this
  simp [hw]

theorem main : ConverseTheoremPreliminaries.St_r1 → GodementJacquet.CapelliAsIteratedDerivatives → InfinitesimalCharacterAlongIff → InfinitesimalCharacterSubspace := by
  intro h1 h2 h3 n H _ j l hl
  refine ⟨{ carrier := {Φ | InfAt j Φ l}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, fun Φ => Iff.rfl, ?_⟩
  · intro a b ha hb
    have ha' := (h3 n H j a l).1 ha
    have hb' := (h3 n H j b l).1 hb
    refine (h3 n H j (a + b) l).2 fun g => ?_
    have := lin h1 h2 1 (ha' g) (hb' g)
    rw [one_smul] at this
    exact this
  · exact (h3 n H j 0 l).2 fun g => zer h1 h2 hl
  · intro c a ha
    have ha' := (h3 n H j a l).1 ha
    refine (h3 n H j (c • a) l).2 fun g => ?_
    have := lin h1 h2 c (ha' g) (zer h1 h2 hl)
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

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterLinear
