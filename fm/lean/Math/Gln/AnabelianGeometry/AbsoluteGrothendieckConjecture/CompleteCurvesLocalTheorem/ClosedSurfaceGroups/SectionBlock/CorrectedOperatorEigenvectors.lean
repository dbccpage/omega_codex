import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.NilpotentTwistJets

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js
  MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {d e R : ℕ}
  {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
  {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up t u)
  (io : ℂ_[p] →+* CC) (θ : Fin (d + 1) → CC)

include hHT hL in
theorem eq_top_of_vectorRestrictToSigma_mem (hθ : θ 0 ≠ 0) (k : ℕ) (B : Submodule CC (Fin R → PowerSeries CC))
    (h1 : LinearMap.ker (vectorJetTruncation k) ≤ B) (h2 : ∀ v, vectorRestrictToSigma io (beta p io θ c) v ∈ B) : B = ⊤ := by
  classical
  have hs : ∀ ri : Fin R × Fin (k + 1), (fun j => if ri = j then (1 : CC) else 0) ∈ B.map (vectorJetTruncation k) := by
    intro ri
    have h := Submodule.mem_map_of_mem (f := vectorJetTruncation k) (h2 fun r => if r = ri.1 then t 0 ^ (ri.2 : ℕ) else 0)
    have e : vectorJetTruncation k (fun r => onS io (beta p io θ c) (if r = ri.1 then t 0 ^ (ri.2 : ℕ) else 0)) =
        (θ 0 ^ (ri.2 : ℕ)) • (fun j => if ri = j then (1 : CC) else 0) := by
      funext j
      simp only [vectorJetTruncation, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      by_cases hr : j.1 = ri.1
      · rw [if_pos hr, ← restrictionToSigmaHom_apply, map_pow, restrictionToSigmaHom_apply, onS_th hHT hL io θ 0, mul_pow, ← map_pow,
          PowerSeries.coeff_C_mul_X_pow]
        by_cases hi : (j.2 : ℕ) = ri.2
        · rw [if_pos hi, if_pos (Prod.ext hr.symm (Fin.ext hi.symm)), mul_one]
        · rw [if_neg hi, if_neg (fun h0 => hi (by rw [← h0])), mul_zero]
      · rw [if_neg hr, onS_zero, map_zero, if_neg (fun h0 => hr (by rw [← h0])), mul_zero]
    have h3 := Submodule.smul_mem _ ((θ 0 ^ (ri.2 : ℕ))⁻¹) h
    rwa [vectorRestrictToSigma_apply, e, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hθ), one_smul] at h3
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨b, hb, e⟩ : vectorJetTruncation k f ∈ B.map (vectorJetTruncation k) := by
    rw [pi_eq_sum_univ (vectorJetTruncation k f)]
    exact Submodule.sum_mem _ fun ri _ => Submodule.smul_mem _ _ (hs ri)
  have h4 := B.add_mem hb (h1 (show vectorJetTruncation k (f - b) = 0 by rw [map_sub, e, sub_self]))
  rwa [add_sub_cancel] at h4

theorem onS_lg_eq_zero_of_sum_eq_zero {lam : Fin (d + 1 + e) → ℂ_[p]} (h : ∀ j, ∑ i, lam i * c j (Pi.single i 1) = 0) :
    onS io (beta p io θ c) (OpenSubgroupModule.lg p lam) = 0 := by
  have h1 : ∑ i, io (lam i) * beta p io θ c (Pi.single i 1) = 0 := by
    simp only [beta_single, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrArg (fun a => θ j * io a) (h j)
    simpa only [map_sum, map_mul, Finset.mul_sum, map_zero, mul_zero, mul_left_comm] using this
  rw [OpenSubgroupModule.lg, ← restrictionToSigmaHom_apply, map_sum]
  simp only [map_mul, restrictionToSigmaHom_apply, onS_C, onS_log, ← mul_assoc, ← Finset.sum_mul]
  simp only [← map_mul, ← map_sum, h1, map_zero, zero_mul]

include hHT hL in
theorem galois_action_corrected_eigenvectors (hθ : θ 0 ≠ 0) {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} {δ S lam} (hJ : ClosedSurfaceClasses.CorrectedJetsCondition p act c up U T δ S lam) {β}
    (hβ : beta p io θ c = β) (hth : ∀ a, onZ io β (th p a) = es (β a))
    {Z : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)} (hS : ∀ m ∈ S, (fun r => onZ io β (m r)) ∈ Z) :
    ∃ y : Fin R → PowerSeries CC, ∀ k : ℕ, ∃ (Hz : Subgroup (padicInertiaSubgroup p)) (m L : ℕ)
      (x : Fin m → Fin R → PowerSeries CC) (w : Fin m → ℕ), IsOpen (Hz : Set (padicInertiaSubgroup p)) ∧
      supJetKernel k Z ⊔ Submodule.span CC (Set.range x) = ⊤ ∧ (∀ l, (rankOneBoundaryEnd β δ y ^ L) (x l) ∈ supJetKernel k Z) ∧
      (∀ l, ThetaConnection (T.map (onS io β)) (x l) - rankOneBoundaryEnd β δ y (x l) - (w l : CC) • x l ∈ supJetKernel k Z) ∧
      ∀ g ∈ Hz, ∃ a : ℕ → CC, a 0 = 1 ∧ ∀ σ : CC →+* CC, (∀ a, σ (io a) = io (g • a)) → (∀ j, σ (θ j) = θ j) → ∀ l,
        semilinearMatrixAction₃ (fun r l => onZ io β (U g r l)) σ (io (chi p (g : padicAbsGaloisGroup p))) (x l) -
          io (chi p (g : padicAbsGaloisGroup p)) ^ w l • ∑ i ∈ Finset.range L, a i • (rankOneBoundaryEnd β δ y ^ i) (x l) ∈ supJetKernel k Z := by
  subst hβ
  set β := beta p io θ c with hβ
  have hla : onS io β (OpenSubgroupModule.lg p lam) = 0 := onS_lg_eq_zero_of_sum_eq_zero io θ hJ.1.1
  obtain ⟨y, hy⟩ := hJ.2 t u hL 0 1 (fun i => by simp)
  obtain ⟨n1, n2⟩ := vectorRestrictToSigma_nil_iterate io β δ hth hla y
  refine ⟨vectorRestrictToSigma io β y, fun k => ?_⟩
  obtain ⟨Hz, ho, hG, -, m, K, L, a, mm, w, v, hv, -, hsp, hE, hN, hσ⟩ := hy k
  refine ⟨Hz, m, L, fun l => vectorRestrictToSigma io β (v l), w, ho, eq_top_of_vectorRestrictToSigma_mem hHT hL io θ hθ k _
    (le_sup_of_le_left le_sup_right) fun v' => ?_, fun l => n2 L _ ▸ vectorRestrictToSigma_mem_supJetKernel io β hS (hN l), fun l => ?_,
    fun g hg => ⟨fun i => io (AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.padicLogLimit p (chi p (g : padicAbsGaloisGroup p)) ^ i / (i.factorial : ℂ_[p])),
      by simp, fun σ s1 s2 l => ?_⟩⟩
  · obtain ⟨b, hb⟩ := hsp v'
    have h1 := vectorRestrictToSigma_mem_supJetKernel io β hS hb
    simp only [map_sub, map_sum, vectorRestrictToSigma_C_smul] at h1
    exact Submodule.mem_sup.2 ⟨_, h1, _, Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩), sub_add_cancel _ _⟩
  · have h1 := vectorRestrictToSigma_mem_supJetKernel io β hS (hE l)
    rw [map_sub, map_sub, n1, ← map_natCast (C : ℂ_[p] →+* _), vectorRestrictToSigma_C_smul, map_natCast, ClosedSurfaceClasses.Thc, map_add,
      vectorRestrictToSigma_smul, hla, zero_smul, add_zero, show shift p (1 : Fin (d + 1 + e) → ℂ_[p]) = id from
        funext TransportRankOne.Res.shift_one_eq_self, Matrix.map_id] at h1
    convert h1 using 3
    funext r
    simp only [vectorRestrictToSigma_apply, ThetaConnection, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply]
    rw [hβ, ← onS_E hHT hL io θ (v l r)]
    simp only [← restrictionToSigmaHom_apply, map_add, map_sum, map_mul]
  · have h1 := vectorRestrictToSigma_mem_supJetKernel io β hS (hσ g hg l)
    rw [map_sub, map_sum _ _ (Finset.range L)] at h1
    simp only [vectorRestrictToSigma_C_smul, n2, mul_div_assoc, map_mul, map_pow io (chi p _), mul_smul, ← Finset.smul_sum] at h1
    convert h1 using 2
    have hA : ∀ f, rescaleMapHom σ (io (chi p (g : padicAbsGaloisGroup p))) (onS io β f) = onS io β (semilinearSeriesAction₂ p act g f) :=
      fun f => AbsoluteGrothendieck.W71.Pn.restriction_to_sigma_equivariant (p := p) d e act c up hHT CC io θ σ g (hG hg) s1 s2 f
    have e0 : v l = integralSeriesCombination a mm l := by
      rw [hv l]
      funext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ClosedSurfaceClasses.vectorAtPoint, TransportRankOne.Res.shift_one_eq_self, integralSeriesCombination]
      rfl
    funext r
    have e1 := actV_M act U g a mm l r
    rw [← e0] at e1
    have e2 : (∑ q, (C (g • a l q) : padicComplexPowerSeries p (d + 1 + e)) • ClosedSurfaceClasses.vectorAtPoint p 1 (auxiliaryActionDatum p act U g (mm l q))) r =
        semilinearVectorAction₂ p act U g (v l) r := by
      rw [e1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ClosedSurfaceClasses.vectorAtPoint, TransportRankOne.Res.shift_one_eq_self]
      rfl
    simp only [vectorRestrictToSigma_apply, e2]
    simp only [semilinearMatrixAction₃, semilinearVectorAction₂, Matrix.mulVec, dotProduct, cocycleOverPadicComplex, Matrix.map_apply, hA, onZ, rankOneBaseCp_iota_eq_zc]
    simp only [← restrictionToSigmaHom_apply, map_sum, map_mul]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
