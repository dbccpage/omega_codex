import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DoublingProductIsobaric
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k]

theorem hasFunctionWithParameters_congr {c : k} {S : Finset (Pl k)} {n : ℕ} {a a' : Sys k} (h : ∀ u ∉ S, a u = a' u) (H : HasFunctionWithParameters c S n a) : HasFunctionWithParameters c S n a' := by
  obtain ⟨Φ, hΦ⟩ := H
  exact ⟨Φ, hΦ.mg, hΦ.inv, hΦ.cen, hΦ.lev, fun u hu => by rw [← h u hu]; exact hΦ.sat u hu, hΦ.one⟩

theorem hasFunctionWithParameters_sum (hes : WhittakerRays.FunctionForSumOfSystems) (c : k) (S : Finset (Pl k)) (hS : S.Nonempty) (hU : IsUnramifiedCharacterOff c S) : ∀ (r : ℕ) (n : Fin (r + 1) → ℕ) (A : Fin (r + 1) → Sys k),
    (∀ i, HasFunctionWithParameters c S (n i) (A i)) → HasFunctionWithParameters c S (∑ i, n i) (fun u => ∑ i, A i u) := by
  intro r
  induction r with
  | zero =>
    intro n A h
    have e : (fun u => ∑ i, A i u) = A 0 := by funext u; simp
    rw [e]; simpa using h 0
  | succ r ih =>
    intro n A h
    obtain ⟨Φ, hΦ⟩ := h 0
    obtain ⟨Φ', hΦ'⟩ := ih (fun i => n i.succ) (fun i => A i.succ) fun i => h i.succ
    obtain ⟨Θ, hΘ⟩ := hes k _ _ c S _ _ Φ Φ' hS hU hΦ hΦ'
    rw [Fin.sum_univ_succ]
    refine hasFunctionWithParameters_congr (fun u _ => ?_) ⟨Θ, hΘ⟩
    rw [Fin.sum_univ_succ]; rfl

theorem main : WhittakerRays.FunctionForSumOfSystems → WhittakerExponentBound.ShiftedCuspFormParametersRealized → WhittakerExponentBound.IsobaricSumParametersRealized := by
  intro hes h1 k _ _ _ _ Y S a c hr hS hY hU
  have hex : ∀ u, ∃ b : Fin Y.r → Multiset ℂ, u ∉ S → (∀ i, Sat u (Y.f i).φ (b i)) ∧ a u = ∑ i, (b i).map fun z : ℂ => z * (q u ^ (-Y.x i) : ℝ) := by
    intro u
    by_cases hu : u ∈ S
    · exact ⟨fun _ => 0, fun h => absurd hu h⟩
    · obtain ⟨b, hb⟩ := hY u hu
      exact ⟨b, fun _ => hb⟩
  choose b hb using hex
  obtain ⟨r, hr'⟩ : ∃ r, Y.r = r + 1 := ⟨Y.r - 1, by omega⟩
  obtain ⟨r₀, f, x⟩ := Y
  simp only at hr' hb
  subst hr'
  have := hasFunctionWithParameters_sum hes c S hS hU r (fun i => (f i).n) (fun i u => (b u i).map (· * ((q u ^ (-x i) : ℝ) : ℂ)))
    fun i => h1 k (f i) S (fun u => b u i) c (x i) (fun u hu => (hb u hu).1 i) hU
  exact hasFunctionWithParameters_congr (fun u hu => ((hb u hu).2).symm) this

end GeneralLinearForms.Proofs₂.DoublingProductIsobaric
