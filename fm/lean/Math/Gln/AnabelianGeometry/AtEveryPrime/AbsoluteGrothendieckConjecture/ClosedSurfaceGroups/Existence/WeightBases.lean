import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Existence.WeightBases
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.KernelStability

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ey
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.L0 (form chi GaussField₂ eps)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate Matrix
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem exists_action_of_full_atEveryPrime (hp : 2 ≤ p) (hT : TateTwistNoInvariantsAtEveryPrime p) (hAct : isJointlyContinuousAction p H0 F ρ) (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ) (hW : OnlyWeightsZeroOne p ρ)
    {V : Subgroup F} (hV : IsOpen (V : Set F)) {R : ℕ} {b : Fin R → V}
    (hb : ∀ φ, isContinuousHomToCp p V φ → (∀ r, φ (b r) = 0) → φ = 0) {h : ℕ} {ab : F → Fin h → ℤ_[p]}
    (hab : ∀ i, IsHom p V fun y => ab y i) (hon : ∀ x, ∃ v ∈ V, ab v = x) (hF : Full p ρ V ab) :
    ∃ act : OpenInertiaAction p h, Pair p ρ V act ab ∧ spannedByWeightsZeroOne p ρ V act.G := by
  obtain ⟨H, m, x, w, hHo, hH0, hK, hx, hsp, hli⟩ := exists_weight_basis_homs ρ hG1 hW hV hb
  have hM : ∀ σ : padicInertiaSubgroup p, ∃ A : Matrix (Fin h) (Fin h) ℤ_[p], ∀ hσ : σ ∈ H, ∀ v ∈ V,
      ab (ρ ⟨σ, hH0 hσ⟩ v) = A *ᵥ ab v := by
    intro σ
    by_cases hσ : σ ∈ H
    swap
    · exact ⟨1, fun h => absurd h hσ⟩
    have hk := fun v hv => (hK ⟨σ, hH0 hσ⟩ hσ v).2 hv
    have hc : Continuous fun v => ρ ⟨σ, hH0 hσ⟩ v := hAct.comp (continuous_const.prodMk continuous_id)
    obtain ⟨A, hA⟩ := exists_matrix_mulVec_ab hV (a := fun v => ab (ρ ⟨σ, hH0 hσ⟩ v)) hab hon
      (fun i => ⟨(hab i).1.comp hc.continuousOn hk, fun u hu v hv => by
        simp only [map_mul]; exact (hab i).2 _ (hk u hu) _ (hk v hv)⟩) (fun v hv h0 => by
      refine (hF ⟨_, hk v hv⟩).2 fun φ hφ => ?_
      obtain ⟨c, hc0, rfl⟩ := weight_one_hom_eq_sum_basis_atEveryPrime p ρ hT hp hHo hH0 hK hx hsp hli φ hφ
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases (hx i).1 with hw | hw
      · simp [hc0 i hw]
      · have h1 := (hF ⟨v, hv⟩).1 h0 (x i) ⟨H, hHo, hH0, hw ▸ (hx i).2⟩
        rw [Pi.smul_apply, (hx i).2.2 ⟨σ, hH0 hσ⟩ hσ ⟨v, hv⟩ (hk v hv), h1, cl_smul_zero, mul_zero, smul_zero])
    exact ⟨A, fun _ => hA⟩
  choose M hM using hM
  have h1 : M 1 = 1 := Matrix.ext_of_mulVec_single fun i => by
    obtain ⟨v, hv, e⟩ := hon (Pi.single i 1)
    rw [← e, ← hM 1 H.one_mem v hv, Matrix.one_mulVec]
    exact congrArg ab (by rw [show (⟨1, hH0 H.one_mem⟩ : H0) = 1 from rfl, map_one, MulAut.one_apply])
  have hmul : ∀ σ ∈ H, ∀ τ ∈ H, M (σ * τ) = M σ * M τ := fun σ hσ τ hτ =>
    Matrix.ext_of_mulVec_single fun i => by
      obtain ⟨v, hv, e⟩ := hon (Pi.single i 1)
      rw [← e, ← hM _ (H.mul_mem hσ hτ) v hv, ← Matrix.mulVec_mulVec, ← hM τ hτ v hv,
        ← hM σ hσ _ ((hK ⟨τ, hH0 hτ⟩ hτ v).2 hv), ← MulAut.mul_apply, ← map_mul]
      rfl
  refine ⟨cl_act p H hHo M h1 hmul, ⟨hH0, hK, hab, hon, fun σ hσ v hv i => ?_⟩, fun φ hφ => ?_⟩
  · rw [cl_act_int (G := H) (hG := hHo) (h1 := h1) (hmul := hmul) hσ (ab v) i, ← hM σ hσ v hv]
  · refine Submodule.span_mono ?_ (hsp φ hφ)
    rintro _ ⟨i, rfl⟩
    have hxi := (hx i).2
    rcases (hx i).1 with h0 | h0
    · rw [h0] at hxi; exact Or.inl hxi
    · rw [h0] at hxi; exact Or.inr hxi

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ey
