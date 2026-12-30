import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.LocalisedRelation.TrivialCharacterWeights

namespace AbsoluteGrothendieck.WeightTowerSplitting.R1
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.MultivariableSenOperator.J MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (form)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : ChainFormData p} {act : OpenInertiaAction p A.h}

theorem linearCoeff_relation_mem_values_at_one (hA : A.Ok) (hP : A.Plus act) (l : Fin A.h) :
    (fun r => GaussFieldAbelConverse.zc p (DeterminantFactorization.lin p (A.ρ r) l)) ∈ A.SpanOfValuesAt 1 := by
  have hu := SplittingAssembly.isUnit_det_B_map_ev A hA ChainComplexLemmas.ap_tor_one
  have hx : A.B.map (ev p 1) *ᵥ (fun r => GaussFieldAbelConverse.zc p (DeterminantFactorization.lin p (A.ρ r) l)) =
      fun r => form (-Pi.single l 1) (A.δ r) := funext fun i => by
    have : DeterminantFactorization.lin p (IwasawaAlgebraModules.th p (-A.δ i) - 1) l = -A.δ i l := by
      have h := congrFun ((DeterminantFactorization.w64_GR p A.h).2.2.1 (-A.δ i)).2 l
      simp only [DeterminantFactorization.lin] at h ⊢
      rw [map_sub, ChainComplexLemmas.ap_th_grp, h, coeff_one, if_neg (by simp)]
      simp
    rw [Ext.ex_lin_rho hA, Ext.ex_B_rho hA, this]
    simp [form, Pi.single_apply]
  refine mem_of_forall_annihilator_dotProduct_eq_zero _ fun y hy => ?_
  obtain ⟨u, rfl⟩ : ∃ u, A.B.map (ev p 1) *ᵥ u = y :=
    ⟨(A.B.map (ev p 1))⁻¹ *ᵥ y, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]⟩
  have hp : u ∈ A.orthogonalComplementAt 1 := (ChainComplexLemmas.mem_orthogonalComplementAt A).2 fun w hw => by
    rw [inv_one] at hw
    rw [ChainFormData.bz, dotProduct_comm]; exact hy w hw
  have e := SplittingAssembly.as_skew_one A hA u fun r => GaussFieldAbelConverse.zc p (DeterminantFactorization.lin p (A.ρ r) l)
  rw [ChainFormData.bz, ChainFormData.bz, hx, dotProduct_comm u, ((hP.2 _).1 ⟨_, rfl⟩).2 u hp, neg_zero] at e
  rw [dotProduct_comm]; exact e

theorem relation_mem_complexSpan_sup_orderFiltration_two (hA : A.Ok) (hP : A.Plus act) :
    (fun r => zA p (A.ρ r)) ∈ complexPadicSpan (variablesIdeal p A.h • A.J) ⊔ orderFiltration ℂ_[p] A.h A.R 2 := by
  classical
  obtain ⟨u, -, hu⟩ := exists_eq_sum_X_smul_of_mem_orderFiltration_succ (j := 0) (v := A.ρ) fun r => orderAtLeast_one_iff.mpr (Ext.ex_rho_const hA r)
  have h1 : ∀ l r, DeterminantFactorization.lin p (A.ρ r) l = constantCoeff (u l r) := fun l r => by
    rw [DeterminantFactorization.lin, hu, Finset.sum_apply, map_sum, Finset.sum_eq_single l]
    · simp [X, coeff_monomial_mul]
    · intro i _ hi
      simp [X, coeff_monomial_mul, Finsupp.single_le_iff, Finsupp.single_apply, Ne.symm hi]
    · simp
  have h2 : (fun r => zA p (A.ρ r)) = ∑ l, (X l : padicComplexPowerSeries p A.h) • fun r => zA p (u l r) := by
    funext r; rw [hu]; simp [Finset.sum_apply]
  rw [h2]
  refine Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp (const_mem_sup_orderFiltration_one_of_mem_Jz (linearCoeff_relation_mem_values_at_one hA hP l))
  have h3 : (fun r => zA p (u l r)) - (a + b) ∈ orderFiltration ℂ_[p] A.h A.R 1 := fun r => orderAtLeast_one_iff.mpr (by
    rw [e]; simp [h1])
  have h4 : (fun r => zA p (u l r)) = a + (b + ((fun r => zA p (u l r)) - (a + b))) := by abel
  rw [h4, smul_add]
  exact Submodule.add_mem_sup (X_smul_mem_sp_ideal_smul l a ha)
    (smul_mem_orderFiltration_add (a := 1) (b := 1) (orderAtLeast_one_iff.mpr (by simp)) (add_mem hb h3))

theorem localisedRelation_of_pointWeights (p : ℕ) [Fact p.Prime] : Pt_Cut p → R1_Cut p := by
  intro hPt A act U N T s hG hP
  have hJ := hG.2.1.2.2.2.2.2
  refine exists_smul_eq_sum_X_smul_descent A.J hG.1.2.2.2.2.2.1 (fixed_mem_sup_orderFiltration_all (Θ := senOperatorLinearMap N T)
    (orderFiltration_le_weightJetSpan_sup senOperatorLinearMap_smul (X_mem_span_positive_weight_series hG.2.1.1.1 hP.1) (mem_weightJetSpan_sup_complexSpan_sup_order_one hPt hG) X_smul_mem_sp_ideal_smul ?_)
    (senOperatorLinearMap_stable_jets hG.2.1.1 fun σ hσ => omv_mem_ideal_smul_of_stable (hJ σ hσ)) ((hPt A act U N T hG.1 hG.2.1).2.2.2 hP.1) (relation_mem_complexSpan_sup_orderFiltration_two hG.1 hP))
  exact Submodule.span_mono fun v ⟨z, hz, e⟩ => ⟨z, Submodule.smul_le_right hz, e⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.R1
