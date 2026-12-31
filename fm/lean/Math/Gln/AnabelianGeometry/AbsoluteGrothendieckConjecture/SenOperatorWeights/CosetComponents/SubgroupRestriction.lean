import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CosetComponents.InclusionMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.LeafAutomorphism.TwistedSubstitution

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.Comp
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.T0
  AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.LeafAutomorphism₂ MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem pushforward_one_eq_subst₂ {h h' : ℕ} (π : Fin h → Fin h' → ℤ_[p]) (f : padicComplexPowerSeries p h) :
    psh p ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) π f = subst (fun i : Fin h => zA p (th p (π i) - 1)) f := by
  unfold psh
  congr 1
  funext I
  exact one_smul (padicAbsGaloisGroup p) _

theorem pushforward_one_integralSeries {h h' : ℕ} (π : Fin h → Fin h' → ℤ_[p]) (f : padicIntMvPowerSeries p h) :
    psh p ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) π (zA p f) = zA p (binomialSubstRingHom π f) := by
  rw [pushforward_one_eq_subst₂, binomialSubstRingHom_apply, map_subst (T_hasSubst π)]
  rfl

theorem leafRestriction_pushforward_one {h h' : ℕ} (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)
    (β' : Fin (m + 1) → (Fin h' → ℤ_[p]) → CC) (π : Fin h' → Fin h → ℤ_[p])
    (hβ : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1))
    (hπ : ∀ i l, β i (π l) = β' i (Pi.single l 1)) (f : padicComplexPowerSeries p h') :
    onL io β (psh p ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) π f) = onL io β' f := by
  have hB := onL_hs (p := p) (h := h) β
  have hP := hasSubst_groupLike_sub_one₂ (p := p) π
  have h1 : ∀ l, subst (fun l : Fin h => (ex fun i => β i (Pi.single l 1)) - 1)
      (map io (zA p (th p (π l) - 1))) = (ex fun i => β' i (Pi.single l 1)) - 1 := fun l => by
    have : onL io β (zA p (th p (π l) - 1)) = (ex fun i => β i (π l)) - 1 := by
      rw [map_sub, map_one, onL_sub, onL_th io β hβ, onL_one]
    simp only [hπ] at this
    exact this
  rw [pushforward_one_eq_subst₂]
  unfold onL
  rw [map_subst hP, subst_comp_subst_apply (hP.map io) hB]
  simp only [h1]

theorem leafRestriction_subgroup_identities (hFun : Fun_Cut p) (X : Ctx p) (M M' : Mod X) (hV : M'.V ≤ M.V) (io : ℂ_[p] →+* CC)
    (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC) (β' : Fin (m + 1) → (Fin M'.h → ℤ_[p]) → CC)
    (w : Fin (m + 1) → ℤ) (hT : M.Tan io β w)
    (hc : ∀ i, ∀ v ∈ M'.V, β' i (M'.ab v) = β i (M.ab v)) :
    (∀ y ∈ M'.V.comap X.pr, ∀ r, onL io β (zA p (M.D y r)) =
      ∑ l, onL io β (zA p (M.D (M'.b l : X.Ph) r)) * onL io β' (zA p (M'.D y l))) ∧
    ∀ l r, ∑ k, onL io β (zA p (M.D (M'.b k : X.Ph) r)) * onL io β' (M'.T k l) =
      WeightedEulerOperator w (onL io β (zA p (M.D (M'.b l : X.Ph) r))) +
        ∑ k, onL io β (M.T r k) * onL io β (zA p (M.D (M'.b l : X.Ph) k)) := by
  obtain ⟨π, hπ⟩ := exists_abelianisation_inclusion_matrix M M' hV
  have hP := leafRestriction_pushforward_one io β β' π (fun i => (hT.2.2 i).2.1) fun i l => by
    obtain ⟨v, hv, e, e'⟩ := exists_abelianisation_eq_single₂ M M' π hπ l
    rw [← e, ← e', hc i v hv]
  refine ⟨fun y hy r => ?_, fun l r => ?_⟩
  · rw [congrFun (derivation_eq_subgroupInclusionMatrix_mulVec M M' hV π hπ y hy) r]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, onL_sum, onL_mul, ← hP, pushforward_one_integralSeries]
    rfl
  · have key := (hFun _ _ _ _ M'.act M.act M'.N M.N M'.U M.U M'.T M.T (SenWeightsAssembly.as_sen M') (SenWeightsAssembly.as_sen M) 1 π
      (subgroupInclusionMatrix M M') (M.act.G ⊓ M'.act.G) (M.act.G_open.inter M'.act.G_open) fun τ hτ => by
        rw [inv_one, one_mul, mul_one]
        refine ⟨abelianisation_inclusion_equivariant M M' hV π hπ τ hτ.1 hτ.2, ?_⟩
        rw [← subgroupInclusionMatrix_mul_cocycle M M' hV π hπ τ hτ.1 hτ.2, Matrix.map_mul]
        congr 1
        ext1 i j
        exact pushforward_one_integralSeries π _).2
    have e := congrArg (onL io β) (congrFun (congrFun key r) l)
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, onL_sum, onL_add, onL_mul, hP,
      leafRestriction_discEuler_of_tangent M.toDat hT] at e
    exact e

end
end AbsoluteGrothendieck.OpenSubgroupModule.Comp
