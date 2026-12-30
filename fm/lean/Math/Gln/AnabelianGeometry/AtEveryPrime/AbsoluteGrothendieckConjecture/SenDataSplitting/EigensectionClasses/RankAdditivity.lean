import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.RankAdditivity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivarianceStatements

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology PowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rankAdditivity_of_splitting_atEveryPrime (hF : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (h0 : FreeModuleSplittingOnSigmaAtEveryPrime p) (hE : EigenvectorStatementAtEveryPrime p) (hQ : SenCommutesEquivariantMapAtEveryPrime p) :
    RankAdditivityAtEveryPrime p := by
  intro hp d e R R'' q act c up U T U'' T'' hB hB'' H Φ m y a hH hΦ hon hli hker hm g G ι β hβ x
  classical
  obtain ⟨⟨j, hj, -⟩, -, hlin, hE0⟩ := hO d e c up G.CC G.io fun j => G.θ (ι j)
  obtain ⟨x1, w1, hE1⟩ := h0 hp d e R act c up U T hB g G ι
  obtain ⟨x2, w2, hE2⟩ := h0 hp d e R'' act c up U'' T'' hB'' g G ι
  have hEm := fun i => hE hp d e R act c up U T hB H (m i) 1 (y i) (a i) hH
    (fun σ hσ => by rw [pow_one]; exact (hm i σ hσ).1) (fun σ hσ => (hm i σ hσ).2) G.CC G.io fun j => G.θ (ι j)
  have hl := hlin hB.1.2.2.1
  rw [← hβ] at hj hl hE0 hE1 hE2 hEm
  obtain ⟨hops, -, -, -, -, -, hL3, -, -, hon'⟩ := hF G.CC G.io _ β G.io_norm hl
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hl
  have hc : holomorphicClosureProperties β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩
  let jz : padicIntMvPowerSeries p (d + 1 + e) →+* PowerSeries G.CC := j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))
  have hjz : ∀ f, jz f = onZ G.io β f := fun f => hj _
  have hta : ∀ (f : padicIntMvPowerSeries p (d + 1 + e)), ∀ r ∈ admissibleNormRadii ℂ_[p] p,
      MvPowerSeries.map (GaussFieldAbelConverse.zc p) f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := fun f r hr => by
    rw [← rankOneBaseCp_iota_eq_zc]
    exact AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.map_padicInt_mem_tateAlgebra (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).1 hr.2.1 _
  have hol : ∀ f, Hol β (jz f) := fun f => by
    rw [hjz]
    exact (hon' _ (hta f)).1
  obtain ⟨S, W, B, hWm, e0, e1, e2⟩ := exists_matrix_splitting hon hli hker
  have hR : R = R'' + q := by
    have h1 := congrArg Matrix.trace e1
    rw [trace_add, trace_mul_comm S, trace_mul_comm W, e0, e2, trace_one, trace_one, trace_one] at h1
    have h2 := congrArg MvPowerSeries.constantCoeff h1
    simp only [Fintype.card_fin, map_add, map_natCast] at h2
    exact_mod_cast h2.symm
  obtain ⟨H0, H1, n1, c1, -, hS⟩ := hB.2
  obtain ⟨H0', H1', n1', c1', -, hS'⟩ := hB''.2
  obtain ⟨t, u, hL⟩ := hS.2.2.2.2.1
  have hT := hQ hp d e act c up hB.1 R R'' H0 H1 H0' H1' H U U'' T T'' n1 n1' c1 c1' hS hS' 0
    (Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) (fun i k => hta _ _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ 0)) hH (fun σ hσ => by
      have h1 : Φ * U σ = U'' σ * Φ.map (openActionSubst p act σ) := Matrix.ext fun i k => by
        have h2 := congrFun (hΦ σ hσ (Pi.single k 1)) i
        rw [OpenGroupFoxCalculus.omv_single_eq_column, mulVec_single_one] at h2
        exact h2
      have h3 := congrArg (fun A => A.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) h1
      simp only [Matrix.map_mul] at h3
      rw [cocycleOverPadicComplex, cocycleOverPadicComplex, rankOneBaseCp_iota_eq_zc, h3]
      congr 1
      exact Matrix.ext fun i k => map_substAction_eq_inertiaAction_map act σ _) t u hL
  have hle : ∀ y, Module.finrank G.CC (Eig β (T.map (onS G.io β)) y) ≤
      Module.finrank G.CC (Eig β (T''.map (onS G.io β)) y) +
        (Finset.univ.filter fun i => Eqv β (∑ j, G.θ (ι j) * G.io (a i j)) y).card := fun y => by
    have := (hE1.2.2.2.2 y).2.2.1
    have := (hE2.2.2.2.2 y).2.2.1
    refine eigensection_rank_add_le hc hL3 (Φ := Φ.map jz) (S := S.map jz) (W := W.map jz) (B := B.map jz) (fun i k => hol _)
      (fun i k => hol _) ?_ ?_ ?_ (fun i r => ?_) y
    · have h1 := congrArg (fun A => A.map j) hT
      simp only [Matrix.map_mul, Matrix.map_add _ (map_add j)] at h1
      rw [show T.map (onS G.io β) = T.map j from Matrix.ext fun _ _ => (hj _).symm,
        show T''.map (onS G.io β) = T''.map j from Matrix.ext fun _ _ => (hj _).symm]
      refine Eq.trans ?_ h1
      congr 1
      exact Matrix.ext fun i k => ((hj _).trans (((hE0 act t u hB.1 hL).2.2 _).trans (by rw [← hj]; rfl))).symm
    · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add jz), e1,
        Matrix.map_one _ (map_zero jz) (map_one jz)]
    · rw [← Matrix.map_mul, e2, Matrix.map_one _ (map_zero jz) (map_one jz)]
    · have h1 := hEm i r
      simp only [← hjz, Nat.cast_one] at h1
      simp only [Matrix.map_apply, hWm]
      exact h1
  simp only [fun y => (hE1.2.2.2.2 y).2.2.2, fun y => (hE2.2.2.2.2 y).2.2.2] at hle ⊢
  obtain ⟨XX, h1, h2⟩ := exists_finset_class_representatives hc (Sum.elim (fun _ : Unit => x) (Sum.elim x1 (Sum.elim x2
    fun i => ∑ j, G.θ (ι j) * G.io (a i j))))
  obtain ⟨y0, h3, h4⟩ := h2 (Sum.inl ())
  have h5 := (Finset.sum_eq_sum_iff_of_le fun y (_ : y ∈ XX) => hle y).mp (by
    rw [Finset.sum_add_distrib, sum_card_filter_eqv_eq hc x1 h1 fun i => h2 (Sum.inr (Sum.inl i)),
      sum_card_filter_eqv_eq hc x2 h1 fun i => h2 (Sum.inr (Sum.inr (Sum.inl i))),
      sum_card_filter_eqv_eq hc (fun i => ∑ j, G.θ (ι j) * G.io (a i j)) h1 fun i => h2 (Sum.inr (Sum.inr (Sum.inr i))), hR]) y0 h3
  have h4 : Eqv β y0 x := h4
  rw [card_filter_eqv_congr hc x1 h4, card_filter_eqv_congr hc x2 h4, card_filter_eqv_congr hc _ h4]
  exact h5

end

end AbsoluteGrothendieck.W71.Ch
