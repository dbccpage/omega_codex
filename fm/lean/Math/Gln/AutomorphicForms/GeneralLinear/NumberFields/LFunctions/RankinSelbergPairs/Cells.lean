import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CellIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.MeanAndLevel

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)

namespace Cells
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {m : ℕ} {e : (kv v)ˣ}
theorem right (g h : GLv v m) {o : GLv v m} (ho : o ∈ KO v m) : h * o ∈ coset e (g * o) ↔ h ∈ coset e g := by
  refine ⟨fun ⟨u, hu, k, hk, E⟩ => ⟨u, hu, _, Kl_conj ho hk, ?_⟩, fun ⟨u, hu, k, hk, E⟩ => ⟨u, hu, _, Kl_conj (inv_mem ho) hk, by rw [E]; group⟩⟩
  rw [eq_mul_inv_of_mul_eq E]; group
theorem left (a : Fin m → (kv v)ˣ) (g h : GLv v m) : dg a * h ∈ coset e (dg a * g) ↔ h ∈ coset e g := by
  refine ⟨fun ⟨u, hu, k, hk, E⟩ => ⟨_, unipotent_diag_conj hu a⁻¹, k, hk, ?_⟩, fun ⟨u, hu, k, hk, E⟩ => ⟨_, unipotent_diag_conj hu a, k, hk, by rw [E]; group⟩⟩
  rw [eq_inv_mul_of_mul_eq E, ← diagonal_units_inv₂]; group
theorem level (g h : GLv v m) {k : GLv v m} (hk : k ∈ PrincipalCongruenceSubgroup₉ v m e.val) : h * k ∈ coset e g ↔ h ∈ coset e g := by
  refine ⟨fun ⟨u, hu, k', hk', E⟩ => ⟨u, hu, _, (congr v m e.val).mul_mem hk' ((congr v m e.val).inv_mem hk), ?_⟩,
    fun ⟨u, hu, k', hk', E⟩ => ⟨u, hu, _, (congr v m e.val).mul_mem hk' hk, by rw [E]; group⟩⟩
  rw [eq_mul_inv_of_mul_eq E]; group
theorem self (g : GLv v m) : g ∈ coset e g := ⟨1, uni_one, 1, (congr v m e.val).one_mem, by simp⟩
theorem sml (g : GLv v m) : IsCongruenceRightInvariant v e.val ((coset e g).indicator 1) := smoothOfLevel_iff.2 fun k hk h => by
  simp only [Set.indicator_apply, level g h hk, Pi.one_apply]
end Cells

theorem s_cells (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_cells K := fun v L m => by
  refine ⟨fun A t l ht hA => ?_, fun e _ => ?_⟩
  · obtain ⟨_, _, P, _, -, _, -, H⟩ := exists_mean L m
    obtain ⟨ι, T, κ, a, h1, h2, h3⟩ := Proofs₂.MaximalCompactMean.compactMean_eq_finite_mean_of_level (m := m) Main.Top.reduction_theory_aux_two Main.Top.adelic_analysis_basis_statement Main.Top.adelicAnalysis_aux_three_holds v ht
    set f : GLv v m → ℂ := fun κ => A (dg (fun i => L.ϖ ^ l i) * κ) with hf
    have c : Continuous f := (isLocallyConstant_of_smoothOfLevel ht hA).continuous.comp (by fun_prop)
    have E (d : KO v m) : GammaMultiplicativity.mK v f = ∑ c ∈ T, a c * f (d * κ c) := by
      rw [← Proofs₂.TorusLaurentExpansion.compactMean_mul_left Main.Top.adelicAnalysis_aux_three_holds v d.2]
      exact h3 _ fun k hk g => by simp only [hf, ← mul_assoc, smoothOfLevel_iff.1 hA k hk]
    have I (c) (hc : c ∈ T) : ∫ d : KO v m, a c * f (d * κ c) ∂P = a c * ∫ d : KO v m, f d ∂P := by
      rw [integral_const_mul, ← integral_mul_right_eq_self (fun d : KO v m => f d) ⟨_, h1 c hc⟩]; rfl
    rw [H]
    congr 1
    calc _ = ∑ c ∈ T, a c * ∫ d : KO v m, f d ∂P := by rw [← Finset.sum_mul, h2, one_mul]
      _ = ∫ d : KO v m, ∑ c ∈ T, a c * f (d * κ c) ∂P := by
        rw [integral_finsetSum _ fun i _ => by simpa using Cell.int P (A := fun g => a i * f (g * κ i)) (by fun_prop) 1, Finset.sum_congr rfl I]
      _ = _ := by simp [← E]
  · let a : GLv v m → ℝ := (coset e 1).indicator 1
    have ea : (fun g => (a g : ℂ)) = (coset e 1).indicator 1 := funext fun g => by
      simp only [a, Set.indicator_apply]; split_ifs <;> simp
    have a0 (g) : 0 ≤ a g := Set.indicator_nonneg (fun _ _ => zero_le_one) g
    have ac : Continuous a := by
      simpa [← ea, Function.comp_def] using Complex.continuous_re.comp (isLocallyConstant_of_smoothOfLevel e.ne_zero (Cells.sml (1 : GLv v m))).continuous
    have d0 : dg (fun i : Fin m => L.ϖ ^ (0 : Fin m → ℤ) i) = 1 := Units.ext (by simp [dg])
    refine ⟨_, norm_pos_iff.2 (cell_pos L (l := 0) ac a0 (one_mem _) (by rw [d0]; simp [a, Cells.self])), fun l l' o ho => ?_⟩
    rw [← cell_right L _ ho, ← cell_nonneg L a0, ea]
    split_ifs with h
    · subst h
      have := cell_left L (fun h => (coset e (dg (fun i => L.ϖ ^ l' i) * o)).indicator (1 : GLv v m → ℂ) (h * o)) (fun i => L.ϖ ^ l' i) l' (fun i => Cell.norm_pow L _) 0
      rw [add_zero] at this
      rw [this, mul_comm]
      congr 2
      ext g
      have := Cells.left (e := e) (fun i => L.ϖ ^ l' i) 1 g
      rw [mul_one] at this
      simp only [Set.indicator_apply, Cells.right _ _ ho, this, Pi.one_apply]
    · rw [cell_const L (a := 0), mul_zero]
      intro κ hκ
      refine Set.indicator_of_notMem (fun hh => h ?_) _
      obtain ⟨u, hu, k, hk, E⟩ := (Cells.right _ _ ho).1 hh
      exact (iwasawa L _).unique ⟨1, uni_one, κ, hκ, (one_mul _).symm⟩ ⟨u, hu, k, hk.1, E.trans (mul_assoc ..)⟩

end GeneralLinearForms.Pairs
