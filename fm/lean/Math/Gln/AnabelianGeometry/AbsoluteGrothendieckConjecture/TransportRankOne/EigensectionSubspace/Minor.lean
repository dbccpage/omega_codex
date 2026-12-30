import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.EigensectionSubspace.ConnectionStabilityKey

namespace AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
  {ws : Fin R → Fin R → PowerSeries CC}
  {E : Matrix (Fin R) (Fin m) (PowerSeries CC)} {La : Matrix (Fin m) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)}
local notation "s" => (PowerSeries.X : PowerSeries CC)
local notation "∂" => PowerSeries.derivative (R := CC)

open Classical in
theorem exists_nonzero_eigensectionInSubspace (H : holomorphicClosureProperties₂ β) (hB : EigBasis p β T xs ws) (hS : Sub p β T E La g Γ) (n : ℕ) :
    ∀ f : Fin R → PowerSeries CC, (Finset.univ.filter fun i => f i ≠ 0).card ≤ n → f ≠ 0 → (∀ i, Hol β (f i)) →
      g • (∑ i, f i • ws i) = E.mulVec (La.mulVec (∑ i, f i • ws i)) → ∃ x v, v ≠ 0 ∧ IsEigensectionInSubspace p β T E La g x v := by
  induction n with
  | zero =>
    intro f hc hf
    exfalso
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    have : i ∈ Finset.univ.filter fun i => f i ≠ 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at this
    simp at this
  | succ n ih =>
    intro f hc hf hH hI
    obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hf
    have hi0 : f i0 ≠ 0 := hi0
    set v := ∑ i, f i • ws i with hv
    let f' : Fin R → PowerSeries CC := fun i => f i0 * (s * ∂ (f i) + (1 + PowerSeries.C (xs i) * s) * f i) -
      s * ∂ (f i0) * f i - (1 + PowerSeries.C (xs i0) * s) * f i0 * f i
    have he : ∑ i, f' i • ws i =
        f i0 • ThetaConnection T v - (s * ∂ (f i0)) • v - ((1 + PowerSeries.C (xs i0) * s) * f i0) • v := by
      rw [hv, Th_comb hB]
      simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul, f']
    have h1 : ∀ i, Hol β (1 + PowerSeries.C (xs i) * s) := fun i => H.add (hol_one_of_closure H) (H.mul (H.C _) H.X)
    by_cases h0 : f' = 0
    · have hvH : ∀ r, Hol β (v r) := fun r => by
        rw [hv, Finset.sum_apply]
        exact hol_sum_of_closure H _ fun i => H.mul (hH i) ((hB.1.2.2.1 i).1 r)
      rw [h0] at he
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at he
      obtain ⟨c, -, h3, h4⟩ := eigensection_key H hB (xs i0) v (f i0) hvH (hH i0) hi0 (sub_eq_zero.1 he.symm)
      refine ⟨xs i0, _, fun h5 => hf (eigBasis_coeff_unique hB f 0 ?_), h3, smul_eq_mulVec_of_saturated hS (mul_ne_zero hS.1 hi0) (f := La.mulVec v) ?_⟩
      · rw [← hv, h4, h5]; simp
      · rw [← hI, mul_smul, ← h4]
    · refine ih f' ?_ h0 (fun i => hol_sub_of_closure H (hol_sub_of_closure H (H.mul (hH i0) (H.add (H.mul H.X (H.der (hH i)))
        (H.mul (h1 i) (hH i)))) (H.mul (H.mul H.X (H.der (hH i0))) (hH i))) (H.mul (H.mul (h1 i0) (hH i0)) (hH i))) ?_
      · have hsub : (Finset.univ.filter fun i => f' i ≠ 0) ⊆ (Finset.univ.filter fun i => f i ≠ 0).erase i0 := by
          intro i hi
          have hi := (Finset.mem_filter.1 hi).2
          refine Finset.mem_erase.2 ⟨fun h => hi ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hi ?_⟩⟩
          · subst h; simp only [f']; ring
          · simp only [f', h, map_zero]; ring
        have := Finset.card_le_card hsub
        have hm : i0 ∈ Finset.univ.filter fun i => f i ≠ 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩
        rw [Finset.card_erase_of_mem hm] at this
        omega
      · rw [he]
        simp only [smul_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, ← hI, ← smul_Th_eq_mulVec_mulVec hS hI, smul_comm g]

variable (p) in
theorem eigensection_SG1 : StableSubspaceFirstPartReduction p := by
  intro hF g0 h R m G β T xs ws E La g Γ hβ hB hm hS
  have H := holomorphicClosureProperties_of_disc hF G β hβ
  let j : Fin m := ⟨0, hm⟩
  obtain ⟨f, hf, he⟩ := exists_hol_coeff_X_smul_eq_sum H hB (fun r => E r j) fun r => hS.2.2.1 r j
  have hE : (fun r => E r j) = E.mulVec (Pi.single j 1) := by
    funext r; simp
  refine exists_nonzero_eigensectionInSubspace H hB hS _ f le_rfl (fun h0 => ?_) hf ?_
  · have h1 := congrArg La.mulVec he
    rw [h0, hE, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hS.2.2.2.2.2.1] at h1
    have h2 := congrFun h1 j
    simp at h2
    exact hS.1 h2
  · rw [← he, hE, ← Matrix.mulVec_smul]
    exact smul_eq_mulVec_of_saturated hS one_ne_zero (one_smul _ _)

end
end AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
