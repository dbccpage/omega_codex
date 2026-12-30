import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.PlacesEulerProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyGammaPair
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.WeakTransferTowers GeneralLinearForms.CayleyRelation

theorem one (h : ArchimedeanModels.TwistedEulerProductConvergence) (k : Type) [Field k] [NumberField k] (T : Finset (Pl k)) (a : Sys k) (e : Pl k → ℂ) (n : ℕ)
    (hy : ∀ u ∉ T, (a u).card ≤ n ∧ ‖e u‖ = 1 ∧ ∀ z ∈ a u, ‖z‖ ≤ q u) :
    ∃ H : ℂ → ℂ, ∀ s : ℂ, 2 < s.re → GammaMultiplicativity.LR T a e s (H s) ∧ H s ≠ 0 := by
  have A : ∀ s : ℂ, ∃ L : ℂ, 2 < s.re → GammaMultiplicativity.LR T a e s L ∧ L ≠ 0 := by
    intro s
    by_cases hs : 2 < s.re
    · obtain ⟨C, hC⟩ := h k T a e n 1 s.re
        (fun u hu => ⟨(hy u hu).1, (hy u hu).2.1, fun z hz => by
          rw [Real.rpow_one]; exact (hy u hu).2.2 z hz⟩) (by linarith)
      obtain ⟨L, h1, h2, _⟩ := hC s rfl
      exact ⟨L, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' hs⟩
  choose H hH using A
  exact ⟨H, hH⟩

theorem main : ArchimedeanModels.TwistedEulerProductConvergence → EulerProductFunctionsFarRight := by
  intro h k _ _ T a e n hy
  obtain ⟨H, hH⟩ := one h k T a e n (fun u hu => ⟨(hy u hu).1, (hy u hu).2.1, fun z hz => ((hy u hu).2.2 z hz).1⟩)
  obtain ⟨H', hH'⟩ := one h k T (GammaMultiplicativity.iv a) (fun u => (e u)⁻¹) n (fun u hu => by
    refine ⟨?_, ?_, ?_⟩
    · simpa [GammaMultiplicativity.iv] using (hy u hu).1
    · simp [(hy u hu).2.1]
    · intro z hz
      simp only [GammaMultiplicativity.iv, Multiset.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ((hy u hu).2.2 w hw).2)
  exact ⟨H, H', fun s hs => ⟨(hH s hs).1, (hH s hs).2, (hH' s hs).1, (hH' s hs).2⟩⟩

end GeneralLinearForms.Proofs₂.CayleyGammaPair
