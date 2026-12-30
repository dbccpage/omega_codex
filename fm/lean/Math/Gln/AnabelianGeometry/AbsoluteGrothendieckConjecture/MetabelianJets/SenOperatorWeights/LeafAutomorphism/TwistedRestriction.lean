import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestrictionValues

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.LeafAutomorphism
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MvPowerSeries AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}

theorem seriesTwist_eq_subst_map (γ : CC →+* CC) (u : Fin (m + 1) → CC) (F : PS m CC) :
    tw γ u F = subst (u • X) (map γ F) := by
  rw [← rescale_eq_subst]
  ext I
  rw [coeff_seriesTwist, coeff_rescale, coeff_map, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

theorem hasSubst_groupLike_sub_one {h' : ℕ} (π : Fin h → Fin h' → ℤ_[p]) :
    HasSubst (fun i => zA p (th p (π i) - 1) : Fin h → padicComplexPowerSeries p h') :=
  hasSubst_of_constantCoeff_zero fun _ => by
    rw [map_sub, map_one, map_sub, zA, constantCoeff_map, constantCoeff_groupElement, map_one, map_one, sub_self]

theorem leafRestriction_pushforward_eq_seriesTwist [CharZero CC] (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)
    (γ : CC →+* CC) (u : Fin (m + 1) → CC) (s : padicAbsGaloisGroup p) (π : Fin h → Fin h → ℤ_[p])
    (hβ : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1))
    (hio : ∀ x, γ (io x) = io (s • x))
    (hπ : ∀ i l, β i (π l) = u i * γ (β i (Pi.single l 1))) (f : padicComplexPowerSeries p h) :
    onL io β (psh p s π f) = tw γ u (onL io β f) := by
  have hB := onL_hs (p := p) (h := h) β
  have hP := hasSubst_groupLike_sub_one (p := p) π
  have h1 : ∀ l, subst (fun l : Fin h => (ex fun i => β i (Pi.single l 1)) - 1)
      (map io (zA p (th p (π l) - 1))) = (ex fun i => β i (π l)) - 1 := fun l => by
    have : onL io β (zA p (th p (π l) - 1)) = (ex fun i => β i (π l)) - 1 := by
      rw [map_sub, map_one, onL_sub, onL_th io β hβ, onL_one]
    exact this
  have h2 : ∀ l, subst (u • X) (map γ ((ex fun i => β i (Pi.single l 1)) - 1 : PS m CC)) =
      (ex fun i => β i (π l)) - 1 := fun l => by
    rw [← seriesTwist_eq_subst_map, ← seriesTwistRingHom_apply, map_sub, map_one, seriesTwistRingHom_apply, twist_expSeries]
    simp only [hπ]
  have key : ∀ G : padicComplexPowerSeries p h, (∀ I, γ (io (coeff I f)) = io (coeff I G)) →
      subst (fun l : Fin h => (ex fun i => β i (Pi.single l 1)) - 1) (map io (subst
        (fun i => zA p (th p (π i) - 1)) G)) =
      subst (u • X) (map γ (subst (fun l : Fin h => (ex fun i => β i (Pi.single l 1)) - 1) (map io f))) := by
    intro G hG
    rw [map_subst hP, subst_comp_subst_apply (hP.map io) hB,
      map_subst hB, subst_comp_subst_apply (hB.map γ) (HasSubst.smul_X u)]
    simp only [h1, h2]
    congr 1
    ext I
    simp only [coeff_map, hG]
  rw [seriesTwist_eq_subst_map]
  exact key (fun I => s • coeff I f) fun I => hio _

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.LeafAutomorphism
