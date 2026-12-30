import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ContinuousExtension

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}

theorem exists_mvPolynomial_gaussNorm_kill_sub_le {ρ : Fin (m + 1) → ℝ} (S : Fin (m + 1) → Prop) {f : PS m CC} (hf : Cv S ρ f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MvPolynomial (Fin (m + 1)) CC, kill S (P : PS m CC) = P ∧ polyradiusGaussNorm ρ (kill S f - (P : PS m CC)) ≤ δ := by
  classical
  have hfin : {t : Fin (m + 1) →₀ ℕ | ¬ ‖MvPowerSeries.coeff t (kill S f)‖ * t.prod (ρ · ^ ·) < δ}.Finite :=
    Filter.eventually_cofinite.mp (Filter.Tendsto.eventually hf (gt_mem_nhds hδ))
  have hc : ∀ I, MvPowerSeries.coeff I ((∑ t ∈ hfin.toFinset,
      MvPolynomial.monomial t (MvPowerSeries.coeff t (kill S f)) : MvPolynomial (Fin (m + 1)) CC) : PS m CC) =
      if I ∈ hfin.toFinset then MvPowerSeries.coeff I (kill S f) else 0 := fun I => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  refine ⟨∑ t ∈ hfin.toFinset, MvPolynomial.monomial t (MvPowerSeries.coeff t (kill S f)), ?_, ?_⟩
  · ext I
    rw [kill_coeff, hc, kill_coeff]
    split_ifs <;> rfl
  · refine polyradiusGaussNorm_le_of_forall_le hδ.le fun t => ?_
    rw [map_sub, hc]
    split_ifs with h
    · rw [sub_self, norm_zero, zero_mul]; exact hδ.le
    · rw [sub_zero]
      rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at h
      exact h.le

namespace FaceGaussPointField
variable {Ψ : Type} [NormedField Ψ] [NormedAlgebra CC Ψ] {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ}
  (x : FaceGaussPointField (CC := CC) Ψ S ρ)

theorem exists_mvPolynomial_norm_ev_sub_le {f : PS m CC} (hf : Cv S ρ f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MvPolynomial (Fin (m + 1)) CC, kill S (P : PS m CC) = P ∧ ‖x.ev (ik f) - x.ev (ik (P : PS m CC))‖ ≤ δ := by
  obtain ⟨P, h1, h2⟩ := exists_mvPolynomial_gaussNorm_kill_sub_le S hf hδ
  refine ⟨P, h1, ?_⟩
  rw [← x.gaussPoint_ev_sub (x.ik_mem_L_of_Cv hf) (x.ik_mem_L_of_Cv (Cv_coe_mvPolynomial S ρ P)), ← map_sub,
    x.ev_norm _ (Cv_sub₂ hf (Cv_coe_mvPolynomial S ρ P)), map_sub, h1]
  exact h2

theorem ev_mem_closure_mvPolynomial_values {f : PS m CC} (hf : Cv S ρ f) : x.ev (ik f) ∈
    closure {w | ∃ P : MvPolynomial (Fin (m + 1)) CC, kill S (P : PS m CC) = P ∧ x.ev (ik (P : PS m CC)) = w} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨P, h1, h2⟩ := x.exists_mvPolynomial_norm_ev_sub_le hf (half_pos hε)
  exact ⟨_, ⟨P, h1, rfl⟩, by rw [dist_eq_norm]; linarith⟩

theorem exists_mvPolynomial_quotient_norm_sub_lt (z : Ψ) (ε : ℝ) (hε : 0 < ε) : ∃ P Q : MvPolynomial (Fin (m + 1)) CC,
    kill S (P : PS m CC) = P ∧ kill S (Q : PS m CC) = Q ∧ Q ≠ 0 ∧
      ‖z - x.ev (ik (P : PS m CC)) / x.ev (ik (Q : PS m CC))‖ < ε := by
  obtain ⟨y, hy, h⟩ := x.dense z ε hε
  obtain ⟨f, g, hf, hg, hg0, e⟩ := (x.mem y).1 hy
  rw [x.gaussPoint_ev_eq_div hf hg hg0 e] at h
  have hne : x.ev (ik g) ≠ 0 := fun h0 => hg0 ((x.gaussPoint_ev_ik_eq_zero_iff hg).1 h0)
  have hc : ContinuousAt (fun q : Ψ × Ψ => ‖z - q.1 / q.2‖) (x.ev (ik f), x.ev (ik g)) :=
    (continuousAt_const.sub (continuousAt_fst.div continuousAt_snd hne)).norm
  have h1 : ∀ᶠ q : Ψ × Ψ in nhds (x.ev (ik f), x.ev (ik g)), ‖z - q.1 / q.2‖ < ε ∧ q.2 ≠ 0 :=
    (hc.eventually (gt_mem_nhds h)).and (continuousAt_snd.eventually_ne hne)
  have h2 := Set.mk_mem_prod (x.ev_mem_closure_mvPolynomial_values hf) (x.ev_mem_closure_mvPolynomial_values hg)
  rw [← closure_prod_eq] at h2
  obtain ⟨q, hq, ⟨P, hP, eP⟩, Q, hQ, eQ⟩ := mem_closure_iff_nhds.1 h2 _ h1
  refine ⟨P, Q, hP, hQ, ?_, by rw [eP, eQ]; exact hq.1⟩
  rintro rfl
  apply hq.2
  rw [← eQ, MvPolynomial.coe_zero, map_zero, x.gaussPoint_ev_zero]

end FaceGaussPointField

end
end AbsoluteGrothendieck.DifferentialModuleFamily
