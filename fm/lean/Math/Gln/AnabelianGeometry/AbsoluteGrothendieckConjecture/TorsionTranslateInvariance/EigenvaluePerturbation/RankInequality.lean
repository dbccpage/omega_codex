import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.InjectiveBlockMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.NearIdentityMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.IndependencePerturbation

namespace AbsoluteGrothendieck.W72.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

open Matrix

theorem mulVec_mem_span_columns {CC : Type} [Field CC] {ι : Type} [Fintype ι] {R : ℕ} (Y : Matrix (Fin R) ι CC)
    (S1 : Finset ι) (z : ι → CC) (hz : ∀ j, j ∉ S1 → z j = 0) :
    Y *ᵥ z ∈ Submodule.span CC {v : Fin R → CC | ∃ j ∈ S1, v = fun r => Y r j} := by
  have : Y *ᵥ z = ∑ j ∈ S1, z j • (fun r => Y r j) := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ S1) (fun j _ hj => by simp [hz j hj])]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

open Classical in
theorem rank_main : Rank_Cut := by
  intro CC _ _ _ ι _ R Y
  obtain ⟨ε0, hε0, hb⟩ := exists_uniform_linearIndependent_perturb Y
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  set cY : ℝ := ∑ r, ∑ k, ‖Y r k‖
  have hn0 : 0 ≤ n := by positivity
  have hcY : 0 ≤ cY := by positivity
  set κ : ℝ := min (1 / (2 * (n + 1))) (ε0 / (4 * (n + 1) * (cY + 1)))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ 1 / (2 * (n + 1)) := min_le_left _ _
  have hκ2 : κ ≤ ε0 / (4 * (n + 1) * (cY + 1)) := min_le_right _ _
  have hnκ : n * κ ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hκ1
    nlinarith
  have hYκ : cY * (2 * (n * κ)) < ε0 := by
    rw [le_div_iff₀ (by positivity)] at hκ2
    nlinarith
  refine ⟨κ, hκ, fun Φ G H hΦ hGH S0 S1 hsupp => ?_⟩
  have hHG : H * G = 1 := mul_eq_one_comm.mp hGH
  have hM : Function.Injective (Φ * G).mulVec := by
    intro x y hxy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    have h1 := mulVec_injective_of_near_one Φ hκ.le hΦ hnκ hxy
    have h2 := congrArg (H *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, hHG] using h2
  have hs1 : ∀ i j, j ∈ S1 → (Φ * G) i j ≠ 0 → i ∈ S0 := fun i j hj h => (hsupp i j h).mpr hj
  have hs2 : ∀ i j, j ∈ S1ᶜ → (Φ * G) i j ≠ 0 → i ∈ S0ᶜ := fun i j hj h => by
    rw [Finset.mem_compl] at hj ⊢; exact fun hi => hj ((hsupp i j h).mp hi)
  have hc1 := card_le_card_of_mulVec_injective _ hM S0 S1 hs1
  have hc2 := card_le_card_of_mulVec_injective _ hM S0ᶜ S1ᶜ hs2
  rw [Finset.card_compl, Finset.card_compl] at hc2
  have hcard : S0.card = S1.card := by
    have := Finset.card_le_univ S0; have := Finset.card_le_univ S1; omega
  refine ⟨hcard, ?_⟩
  obtain ⟨b, hbs, hfb, hrank, hlin⟩ := hb S0
  have hidx : ∀ v : b, ∃ i ∈ S0, (v : Fin R → CC) = fun r => Y r i := fun v => hbs v.2
  choose idx hidx1 hidx2 using hidx
  have hz : ∀ v : b, ∃ z : ι → CC, (∀ j, j ∉ S1 → z j = 0) ∧ (Φ * G) *ᵥ z = Pi.single (idx v) 1 :=
    fun v => exists_supported_mulVec_eq_single _ hM S0 S1 hs1 hcard.symm (idx v) (hidx1 v)
  choose z hz1 hz2 using hz
  let g : b → (Fin R → CC) := fun v => (Y * G) *ᵥ z v
  have hg : LinearIndependent CC g := by
    refine hlin g fun v => ?_
    have hx : Φ *ᵥ (G *ᵥ z v) = Pi.single (idx v) 1 := by rw [Matrix.mulVec_mulVec]; exact hz2 v
    have he : ‖(Pi.single (idx v) 1 : ι → CC)‖ ≤ 1 := by
      rw [Pi.norm_single, norm_one]
    have hnear := norm_sub_le_of_mulVec_eq_of_near_one Φ hκ.le hΦ hnκ _ _ he hx
    have hv : (v : Fin R → CC) = Y *ᵥ Pi.single (idx v) 1 := by
      rw [hidx2 v, Matrix.mulVec_single_one]; rfl
    rw [hv, show g v = Y *ᵥ (G *ᵥ z v) from (Matrix.mulVec_mulVec _ _ _).symm, ← Matrix.mulVec_sub]
    refine (pi_norm_lt_iff hε0).mpr fun r => ?_
    refine (norm_mulVec_le_sum_norm_entries_mul Y _ r).trans_lt (lt_of_le_of_lt ?_ hYκ)
    exact mul_le_mul_of_nonneg_left hnear hcY
  have hle : Submodule.span CC (Set.range g) ≤
      Submodule.span CC {v : Fin R → CC | ∃ j ∈ S1, v = fun r => (Y * G) r j} := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact mulVec_mem_span_columns (Y * G) S1 (z v) (hz1 v)
  rw [hrank, ← finrank_span_eq_card hg]
  exact Submodule.finrank_mono hle

end
end AbsoluteGrothendieck.W72.Core
