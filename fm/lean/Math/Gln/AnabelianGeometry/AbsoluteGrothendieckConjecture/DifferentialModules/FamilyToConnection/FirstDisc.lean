import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.FamilyToConnection.IterateEvaluation

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] {μ0 : ℝ}
  {m k r : ℕ} {S : Con p CC μ0 m k r} (W : Tw0 S) (z : Ix m)
  {b : Matrix (Fin k) (Fin r) (W.fd z).Ψ} {c : Matrix (Fin r) (Fin k) (W.fd z).Ψ}

theorem mulVec_mulVec_of_mul_eq_one₂ {Ψ : Type} [CommRing Ψ] {b : Matrix (Fin k) (Fin r) Ψ} {c : Matrix (Fin r) (Fin k) Ψ}
    (h : c * b = 1) (w : Fin r → Ψ) : c.mulVec (b.mulVec w) = w := by
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

theorem eq_sum_mulVec_smul_of_left_inverse {Ψ : Type} [CommRing Ψ] {b : Matrix (Fin k) (Fin r) Ψ} {c : Matrix (Fin r) (Fin k) Ψ}
    (h : c * b = 1) (w : Fin r → Ψ) : w = ∑ j, b.mulVec w j • fun i => c i j := by
  refine (mulVec_mulVec_of_mul_eq_one₂ h w).symm.trans (funext fun i => ?_)
  rw [Finset.sum_apply]
  exact Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => mul_comm (c i j) (b.mulVec w j)

theorem mulVec_sum_smul_apply {Ψ : Type} [CommRing Ψ] (b : Matrix (Fin k) (Fin r) Ψ) (s : Finset ℕ) (x : ℕ → Ψ)
    (u : ℕ → Fin r → Ψ) (i : Fin k) : b.mulVec (∑ j ∈ s, x j • u j) i = ∑ j ∈ s, x j * b.mulVec (u j) i := by
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

theorem ev_pol_eq_mulVec_aeval (hC : S.Conn) (hF : W.Frame z b c) {w : Fin k → LeafSeriesFractionField m CC} (hw : ∀ i, w i ∈ (W.pl z).L)
    (hin : S.In z.a w) (P : Polynomial CC) (i : Fin k) : (W.pl z).ev (S.pol z.a P w i) =
      b.mulVec (Polynomial.aeval (W.pt z b c).na P (c.mulVec fun i => (W.pl z).ev (w i))) i := by
  have h1 := (W.pl z).gaussPoint_ev_mulVec _ _ (mK_mem_L W z S.e_mem) hw
  have h2 : (S.mK z.a S.e).mulVec w = w := hin
  rw [h2, map_ev_mK_eq_mat W z S.e_mem, ← hF.2, ← Matrix.mulVec_mulVec] at h1
  have h3 := ev_na_iterate_eq_mulVec W z hC hF hw h1
  have hc : ∀ x : CC, (ik (MvPowerSeries.C x) : LeafSeriesFractionField m CC) ∈ (W.pl z).L := fun x => Q_L_at_gaussPoint _ (ik_C_mem_Q x)
  rw [pol_eq_sum_na_iterate, (W.pl z).gaussPoint_ev_sum _ _ (fun j _ => mul_mem (hc _) ((h3 j).1 i))]
  refine Eq.trans ?_ (congrFun (congrArg b.mulVec (aeval_na_eq_sum (W.pt z b c) P _)) i).symm
  refine Eq.trans ?_ (mulVec_sum_smul_apply b _ _ _ i).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(W.pl z).ev_mul _ (hc _) _ ((h3 j).1 i), (W.pl z).ev_C, congrFun (h3 j).2 i]
  rfl

theorem Ab_pol_of_PLe (hIn : OneVariableSeriesInclusion CC m) (hC : S.Conn) (hF : W.Frame z b c) (Γ : Finset CC) (μ : ℝ)
    (hA : (W.pt z b c).Acts Γ μ) : ∃ K0 : ℝ, ∀ (P : Polynomial CC) (B : ℝ) (w : Fin k → LeafSeriesFractionField m CC) (K : ℝ),
    PLe Γ μ P B → S.In z.a w → (∀ i, IsBoundedFraction₂ z.a (S.rad z.n z.a) (w i) K) →
      ∀ i, IsBoundedFraction₂ z.a (S.rad z.n z.a) (S.pol z.a P w i) (K0 * B * K) := by
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨γ, hγ⟩
  · refine ⟨0, fun P B w K _ hin hw i => ?_⟩
    have hq := fun i => ((seriesQuotients_ab_at_gaussPoint (W.pl z) _ _).1 (hw i)).1
    refine (seriesQuotients_ab_at_gaussPoint (W.pl z) _ _).2 ⟨pol_mem_Q S hIn z.ok hq P i, ?_⟩
    rw [ev_pol_eq_mulVec_aeval W z hC hF (fun i => Q_L_at_gaussPoint _ (hq i)) hin]
    have e := congrFun ((congrArg b.mulVec (eq_zero_of_acts_empty _ μ hA (Polynomial.aeval (W.pt z b c).na P
      (c.mulVec fun i => (W.pl z).ev (w i))))).trans (Matrix.mulVec_zero b)) i
    rw [e]
    simp
  · obtain ⟨K1, hK1⟩ := hA
    refine ⟨(∑ i, ∑ j, ‖b i j‖) * max K1 0 * ∑ i, ∑ j, ‖c i j‖, fun P B w K hP hin hw i => ?_⟩
    have hq := fun i => ((seriesQuotients_ab_at_gaussPoint (W.pl z) _ _).1 (hw i)).1
    have hn := fun i => ((seriesQuotients_ab_at_gaussPoint (W.pl z) _ _).1 (hw i)).2
    have hK : 0 ≤ K := (norm_nonneg _).trans (hn i)
    have hB : 0 ≤ B := le_trans (by positivity) (hP γ hγ 0)
    refine (seriesQuotients_ab_at_gaussPoint (W.pl z) _ _).2 ⟨pol_mem_Q S hIn z.ok hq P i, ?_⟩
    rw [ev_pol_eq_mulVec_aeval W z hC hF (fun i => Q_L_at_gaussPoint _ (hq i)) hin]
    have h1 := norm_mulVec_le_sum_norm_mul c _ hK hn
    have h2 := hK1 P B (c.mulVec fun i => (W.pl z).ev (w i)) hP
    have h3 := norm_mulVec_le_sum_norm_mul b _ (norm_nonneg _)
      (norm_le_pi_norm (Polynomial.aeval (W.pt z b c).na P (c.mulVec fun i => (W.pl z).ev (w i))))
    refine (norm_le_pi_norm _ i).trans (h3.trans ?_)
    have h4 : (0 : ℝ) ≤ ∑ i, ∑ j, ‖b i j‖ := by positivity
    have h5 := h2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left K1 0) hB) h1 (norm_nonneg _)
      (mul_nonneg (le_max_right K1 0) hB))
    exact (mul_le_mul_of_nonneg_left h5 h4).trans (le_of_eq (by ring))

theorem acts_zero_of_Ab_na_iterate (hAct : ActionOnCurveDatum CC μ0 r) (hC : S.Conn) (hF : W.Frame z b c) {la K : ℝ}
    (hla : 0 < la) (h : ∀ (t : ℕ) (j i : Fin k),
      IsBoundedFraction₂ z.a (S.rad z.n z.a) ((S.na z.a)^[t] (fun l => S.mK 0 S.e l j) i) (K * la ^ t)) :
    (W.pt z b c).Acts {0} (max la μ0 + 1) := by
  refine (hAct _).2 _ (max la μ0) _ (le_max_right _ _) (lt_add_one _) fun w => ?_
  have hg : ∀ j, (fun i => c i j) ∈ (W.pt z b c).GrowthSpace₂ 0 (max la μ0) := by
    intro j s hs
    refine ⟨(∑ i, ∑ j, ‖c i j‖) * max K 0, fun t => ?_⟩
    have hu : (fun l => (W.pl z).ev (S.mK 0 S.e l j)) = b.mulVec fun i => c i j := by
      funext l
      exact (congrFun (congrFun hF.2 l) j).symm
    have h1 := (congrArg c.mulVec (ev_na_iterate_eq_mulVec W z hC hF (fun l => mK_zero_mem_L W z S.e_mem l j) hu t).2).trans
      (mulVec_mulVec_of_mul_eq_one₂ hF.1 _)
    have h0 : (W.pt z b c).sh 0 = (W.pt z b c).na := by simp [Point.sh]
    have hs' : la ≤ s := (le_max_left _ _).trans hs.le
    have hs0 : 0 ≤ s := hla.le.trans hs'
    rw [h0, mul_assoc]
    refine (congrArg norm h1).ge.trans (norm_mulVec_le_sum_norm_mul c _ (by positivity) fun i => ?_)
    exact ((seriesQuotients_ab_at_gaussPoint (W.pl z) _ _).1 (h t j i)).2.trans
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hla.le hs' t) (by positivity) (le_max_right _ _))
  have hw : (∑ j, b.mulVec w j • fun i => c i j : Fin r → (W.pt z b c).Ψ) ∈ Submodule.span (W.pt z b c).Ψ
      (⋃ x ∈ ({0} : Finset CC), (W.pt z b c).GrowthSpace₂ x (max la μ0)) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_iUnion₂.2 ⟨0, Finset.mem_singleton_self _, hg j⟩))
  exact (congrArg (· ∈ Submodule.span (W.pt z b c).Ψ
    (⋃ x ∈ ({0} : Finset CC), (W.pt z b c).GrowthSpace₂ x (max la μ0))) (eq_sum_mulVec_smul_of_left_inverse hF.1 w)).mpr hw

end
end AbsoluteGrothendieck.DifferentialModuleFamily
