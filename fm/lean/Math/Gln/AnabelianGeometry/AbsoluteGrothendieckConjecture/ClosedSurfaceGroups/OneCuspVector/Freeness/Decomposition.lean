import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.EigensectionDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.ComponentSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Eigensections

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

variable (D : PDc p h R)

theorem d_TT_smul {n : ℕ} (f : TT D.K (D.ρ n)) (w : Fin R → IteratedPowerSeries D.K) :
    D.d (f • w) = PowerSeries.C (f : PowerSeries D.K) * D.d w := by
  rw [TT_smul_eq_C_smul]; exact fr_d_smul _ _

theorem eigensections_eq_cycles_add_smul (n : ℕ) (y : D.K) : ∃ z ∈ eigensectionSubmodule D n y False, (z = 0 ∨ D.d z ≠ 0) ∧ ∀ w ∈ eigensectionSubmodule D n y False,
    ∃ (f : TT D.K (D.ρ n)) (κ : Fin R → IteratedPowerSeries D.K), κ ∈ eigensectionSubmodule D n y True ∧ w = κ + f • z := by
  obtain ⟨G, hG⟩ := exists_generator_ode_solutions D.toPB n y
  have := fr_TT_pid D.toPB n
  let I : Ideal (TT D.K (D.ρ n)) :=
    { carrier := {c | ∃ w ∈ eigensectionSubmodule D n y False, D.d w = PowerSeries.C (c : PowerSeries D.K) * G}
      zero_mem' := ⟨0, zero_mem _, by simp [PDc.d, fr_d_zero]⟩
      add_mem' := fun ⟨v, hv, e1⟩ ⟨w, hw, e2⟩ => ⟨v + w, add_mem hv hw, by
        unfold PDc.d at e1 e2 ⊢
        rw [fr_d_add, e1, e2]; simp [add_mul]⟩
      smul_mem' := fun f c ⟨v, hv, e1⟩ => ⟨f • v, Submodule.smul_mem _ _ hv, by
        rw [d_TT_smul, e1]; simp [mul_assoc]⟩ }
  obtain ⟨c0, hc0⟩ := (IsPrincipalIdealRing.principal I).principal
  obtain ⟨z, hz, e0⟩ : c0 ∈ I := hc0 ▸ Submodule.mem_span_singleton_self c0
  have key : ∀ w ∈ eigensectionSubmodule D n y False, ∃ f : TT D.K (D.ρ n), D.d w = PowerSeries.C (f : PowerSeries D.K) * D.d z := by
    intro w hw
    obtain ⟨c, hc⟩ := hG _ (d_mem_frA D hw.1) (Ep_d_of_eigP D hw.2.1)
    have h1 : c ∈ I := ⟨w, hw, hc⟩
    rw [hc0] at h1
    obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨f, by rw [hc, e0]; simp [mul_assoc]⟩
  by_cases h0 : D.d z = 0
  · refine ⟨0, zero_mem _, Or.inl rfl, fun w hw => ⟨0, w, ⟨hw.1, hw.2.1, fun _ => ?_⟩, by simp⟩⟩
    obtain ⟨f, hf⟩ := key w hw
    rw [hf, h0, mul_zero]
  · refine ⟨z, hz, Or.inr h0, fun w hw => ?_⟩
    obtain ⟨f, hf⟩ := key w hw
    have h1 := add_mem hw (Submodule.smul_mem _ (-f) hz)
    refine ⟨f, w + (-f) • z, ⟨h1.1, h1.2.1, fun _ => ?_⟩, by simp⟩
    have h2 : D.d (w + (-f) • z) = D.d w + D.d ((-f) • z) := fr_d_add _ _
    rw [h2, d_TT_smul, hf]; simp

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
