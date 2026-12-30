import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Basic

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
theorem senTheory_first_statement_holds : PairAtPoint := by
  intro p _ X hp t B S n ρ tr fB _ rp ur V hV T hT
  obtain ⟨m, c, co⟩ := cv_holds₂ p X hp t B tr fB
  obtain ⟨i, k⟩ := Set.mem_iUnion.1 (co.2.2.2.1 ▸ hV)
  obtain ⟨a, b, e⟩ := co.2.1 i
  obtain ⟨Θ, θ, -, h⟩ := exists_sen_operators_on_chart hp tr fB rp ur (c i) (co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (c i).Y0) i) e
  obtain ⟨h1, ⟨β, h2⟩, γ, -, h3⟩ := h V k
  rw [(un_holds₂ p X hp n S ρ V rp hV.1).1 _ _ hT h2, h3]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, smul_add]
  rw [smul_comm β γ]; abel
theorem senTheory_second_statement_holds : FieldIndependentFormsConstant := by
  intro p _ X hp t B S d ρ tr fB _ rp ur Φ q V hV W hW T U hT hU
  obtain ⟨n, c, co⟩ := cv_holds₂ p X hp t B tr fB
  obtain ⟨F, ep⟩ : ∃ F : X.ValuationRings → Matrix (Fin d) (Fin d) ℂ_[p], ∀ V ∈ X.PP t Bᶜ, ∀ T, X.IsSenOperatorAt ρ V T → F V = T :=
    ⟨fun V => Classical.epsilon (X.IsSenOperatorAt ρ V), fun V m T a => (un_holds₂ p X hp d S ρ V rp m.1).1 _ _ (Classical.epsilon_spec ⟨T, a⟩) a⟩
  rw [← sub_eq_zero, ← norm_le_zero_iff, ← ep V hV T hT, ← ep W hW U hU]
  refine le_of_forall_pos_le_add fun η hη => ?_
  rw [zero_add]
  apply senTheory_s1 p X hp t B n c (fun V => Φ.eval fun j => F V j.1 j.2) η co (fun i => ?_) V hV W hW
  obtain ⟨a, b, e⟩ := co.2.1 i
  have y : (c i).Y0 ⊆ X.PP t Bᶜ := co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (c i).Y0) i
  obtain ⟨Θ, θ, ap, h⟩ := exists_sen_operators_on_chart hp tr fB rp ur (c i) y e
  obtain ⟨f, f1, f2⟩ := exists_approx_mvPolynomial_eval_on_chart (c i) (fun (j : Fin d × Fin d) V => Θ V j.1 j.2) (fun j η o => (ap j.1 j.2 η o).1) Φ η hη
  refine ⟨f, f1, fun V m => ?_⟩
  obtain ⟨-, ⟨β, h2⟩, γ, γ0, h3⟩ := h V m
  have := q V (y m) _ (-(β / γ)) h2
  rw [h3, smul_smul, neg_mul, div_mul_cancel₀ _ γ0, neg_smul, add_neg_cancel_right] at this
  beta_reduce
  rw [ep V (y m) _ h2, ← this]
  exact f2 V m
end ProPGrothendieck.SO.G
