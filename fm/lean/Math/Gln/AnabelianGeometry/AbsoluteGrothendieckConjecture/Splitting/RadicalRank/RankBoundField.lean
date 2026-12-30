import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.Statement

namespace AbsoluteGrothendieck.WeightTowerSplitting.R
open AbsoluteGrothendieck.WeightTowerSplitting Module
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rank_mul_add_card_le_of_dotProduct_eq_zero {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ] {h R kg : ℕ} (π : Matrix (Fin h) (Fin R) K)
    (m φ : ι → Fin R → K) (w : κ → Fin R → K) (hmw : LinearIndependent K (Sum.elim m w))
    (hφ : LinearIndependent K φ) (hm : ∀ j, π *ᵥ m j = 0) (hw : ∀ i, π *ᵥ w i = 0) (hφw : ∀ j i, φ j ⬝ᵥ w i = 0)
    (hΓ : (Matrix.of fun j j' => φ j' ⬝ᵥ m j).rank ≤ kg) (Q : Matrix (Fin R) (Fin h) K) (v0 : Fin R → K)
    (hQ : ∀ l, ∃ c : K, ∀ j, φ j ⬝ᵥ (Q.col l - c • v0) = 0) :
    (π * Q).rank + 2 * Fintype.card ι + Fintype.card κ ≤ 1 + R + kg := by
  classical
  set F := LinearMap.ker (Matrix.of φ).mulVecLin with hF
  have hmF : ∀ v, v ∈ F ↔ ∀ j, φ j ⬝ᵥ v = 0 := fun v => by
    rw [hF, LinearMap.mem_ker, funext_iff]; rfl
  have h1 : Fintype.card ι + finrank K F = R := by
    have a1 := LinearMap.finrank_range_add_finrank_ker (Matrix.of φ).mulVecLin
    have a2 : (Matrix.of φ).rank = Fintype.card ι := LinearIndependent.rank_matrix hφ
    rw [Module.finrank_fin_fun] at a1
    rw [← a2]; exact a1
  set Γ : Matrix ι ι K := Matrix.of fun j j' => φ j' ⬝ᵥ m j with hΓd
  set K0 := LinearMap.ker Γᵀ.mulVecLin with hK0
  have h2 : Γ.rank + finrank K K0 = Fintype.card ι := by
    have a1 := LinearMap.finrank_range_add_finrank_ker Γᵀ.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at a1
    rw [← Matrix.rank_transpose]; exact a1
  let f : F →ₗ[K] (Fin h → K) := π.mulVecLin.domRestrict F
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  let Ψ0 : (K0 × (κ → K)) →ₗ[K] (Fin R → K) :=
    ((Fintype.linearCombination K m).comp K0.subtype).coprod (Fintype.linearCombination K w)
  have hΨ0 : ∀ x, Ψ0 x = ∑ j, x.1.1 j • m j + ∑ i, x.2 i • w i := fun x => by
    simp [Ψ0, Fintype.linearCombination_apply]
  have hΨF : ∀ x, Ψ0 x ∈ F := fun x => (hmF _).2 fun j => by
    have := congrFun (LinearMap.mem_ker.1 x.1.2) j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hΓd, Matrix.of_apply,
      Pi.zero_apply] at this
    rw [hΨ0, dotProduct_add, dotProduct_sum, dotProduct_sum]
    simp only [dotProduct_smul, hφw, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero]
    exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans this
  have hΨk : ∀ x, (⟨Ψ0 x, hΨF x⟩ : F) ∈ LinearMap.ker f := fun x => by
    rw [LinearMap.mem_ker]
    show π.mulVecLin (Ψ0 x) = 0
    rw [hΨ0, map_add, map_sum, map_sum]
    simp [hm, hw]
  let Ψ : (K0 × (κ → K)) →ₗ[K] LinearMap.ker f := (Ψ0.codRestrict F hΨF).codRestrict _ hΨk
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have e : Ψ0 x = 0 := congrArg (fun y : LinearMap.ker f => ((y : F) : Fin R → K)) hx
    rw [hΨ0] at e
    have := Fintype.linearIndependent_iff.1 hmw (Sum.elim x.1.1 x.2) (by simpa [Fintype.sum_sum_type] using e)
    exact Prod.ext (Subtype.ext (funext fun j => this (Sum.inl j))) (funext fun i => this (Sum.inr i))
  have h4 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at h4
  have h5 : (π * Q).rank ≤ finrank K (LinearMap.range f) + 1 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hle : Submodule.span K (Set.range (π * Q).col) ≤ LinearMap.range f ⊔ Submodule.span K {π *ᵥ v0} := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      obtain ⟨c, hc⟩ := hQ l
      have e : (π * Q).col l = f ⟨_, (hmF _).2 hc⟩ + c • π *ᵥ v0 := by
        show _ = π *ᵥ (Q.col l - c • v0) + _
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_add_cancel]
        rfl
      rw [e]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    refine (Submodule.finrank_mono hle).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_)
    have := finrank_span_le_card (R := K) ({π *ᵥ v0} : Set (Fin h → K))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    exact Nat.add_le_add_left this _
  omega

end
end AbsoluteGrothendieck.WeightTowerSplitting.R
