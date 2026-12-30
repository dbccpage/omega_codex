import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.AutomorphicVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g2
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ} {d : GivenVectorRankinSelbergData k m n} {c : RankinSelbergChoices k m n}

theorem near_mono {S S' : Set (Pl k)} {M M' : (Ad k)ˣ} {ε : ℝ} {y : G k n} (h : Near S ε M y) (hS : S ⊆ S')
    (hM : ∀ u, ‖pv u M.val‖ ≤ ‖pv u M'.val‖) : Near S' ε M' y :=
  ⟨h.1, fun u hu => h.2.1 u fun hs => hu (hS hs), fun u => ⟨(h.2.2 u).1, fun a b => ((h.2.2 u).2 a b).trans (hM u)⟩⟩

theorem nmul_le_left (M M' : (Ad k)ˣ) (h : IsIntegralAdele₂ M'.val) (u : Pl k) : ‖pv u (M * M').val‖ ≤ ‖pv u M.val‖ := by
  rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (h u)

theorem nmul_le_right (M M' : (Ad k)ˣ) (h : IsIntegralAdele₂ M.val) (u : Pl k) : ‖pv u (M * M').val‖ ≤ ‖pv u M'.val‖ := by
  rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (h u)

theorem lev_univ (hC : St_cmp) (hd : d.Ok) (w : AdelicBoundedContinuous k n) (hw : w ∈ d.V) : Lev Set.univ (d.M₁ * d.Mv) w := by
  obtain ⟨-, h1, h2⟩ := hd.mem w hw
  refine (hC k n).lev Set.univ _ w w.continuous fun u _ => ?_
  intro y g hy
  by_cases hu : u = d.v
  · subst hu
    exact h2 y g (near_mono hy subset_rfl (nmul_le_right _ _ hd.md.2.1))
  · exact h1 y g (near_mono hy (fun x hx => by
      rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hu) (nmul_le_left _ _ hd.mdv.2.1))

end GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g2
