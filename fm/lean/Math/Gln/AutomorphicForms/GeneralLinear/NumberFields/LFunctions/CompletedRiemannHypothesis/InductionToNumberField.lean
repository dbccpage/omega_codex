import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.StepStatements

open NumberField Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.Y
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top

theorem all_iff {k : Type} [Field k] [NumberField k] (g : Pl k → ℂ) {x : ℂ} : HasProd (fun v : {v // v ∉ (∅ : Finset (Pl k))} => g v) x ↔ HasProd g x :=
  (Equiv.subtypeUnivEquiv fun _ => Finset.notMem_empty _).hasProd_iff (f := g)

theorem s_wholeK : St_wholeK := fun w K _ _ wi api li γ L wa hL => by
  obtain ⟨wq, e⟩ := li γ wa
  obtain ⟨T, b, W⟩ := w _ _ wq (s_ExactTransfers_St_hlI ℚ K wi γ L hL)
  rw [e] at W b
  choose P _ hP using (s_deg (dirichletMeanRulesImplication_holds s_chr) K).fib
  have c : ∀ v, ∀ z ∈ lr γ v, ‖z‖ ≤ 1 := fun v z hz => by
    have f0 := ((numberFieldPlaces_aux_holds ℚ K).2.2 v).1
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z f0
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) (b (v.under (𝓞 ℚ)) x ?_)
    rw [inductionToRat_eq_sum_nthRoots hP]
    exact Multiset.mem_sum.2 ⟨v, (hP _ v).2 rfl, Multiset.mem_bind.2 ⟨_, hz, (Polynomial.mem_nthRoots f0).2 rfl⟩⟩
  obtain ⟨Y, -, r⟩ := api.full γ wa
  obtain ⟨μ, N, ε, Λ, M, h3, h4, h5, h6, h7, h8, h9⟩ := W
  refine ⟨T, c, μ, N, ε, Λ, by simpa [eq_iff_true_of_subsingleton, Embeddings.card ℚ ℂ] using M, h3, h4, h5, h6, h7, h8, fun s hs => ?_⟩
  have p := (G.conv (S := ∅) (fun v _ => ⟨(r v).1, c v⟩) hs).hasProd
  rw [(G.up (S₀ := ∅) (fun _ => by simp) p).unique ((all_iff _).2 (h9 s hs))] at p
  exact (all_iff _).1 p

end GeneralLinearForms.Link.Y
