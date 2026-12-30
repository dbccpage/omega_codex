import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.LatticeBasisHodgeTate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.CharactersIndependent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.TwistRestriction

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 Topology Filter
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem kummer_characters_image_lattice : Lat_Cut p := by
  intro X A C κ hK
  have hc : Continuous κ := continuous_pi fun j => by
    have := (hK.1 j).1
    rw [Subgroup.coe_top] at this
    exact continuousOn_univ.1 this
  have hadd : ∀ v ∈ C.V, ∀ w ∈ C.V, κ (v * w) = κ v + κ w := fun v _ w _ => funext fun j =>
    (hK.1 j).2 v (Subgroup.mem_top _) w (Subgroup.mem_top _)
  obtain ⟨Λ, hΛ⟩ := exists_submodule_eq_image_of_continuous_additive C.V C.V_open κ hc hadd
  have hmem : ∀ v ∈ C.V, κ v ∈ Λ := fun v hv => (hΛ _).2 ⟨v, hv, rfl⟩
  obtain ⟨w, t, h1, h2, h3, hwli⟩ := exists_basis_padicInt_lattice Λ fun m hm =>
    kummer_characters_independent C κ hK m fun v hv => hm (κ v) (hmem v hv)
  have ht_add : ∀ y ∈ Λ, ∀ y' ∈ Λ, t (y + y') = t y + t y' := fun y hy y' hy' => by
    have e : y + y' = ∑ i, (t y + t y') i • w i := by
      conv_lhs => rw [← h2 y hy, ← h2 y' hy']
      simp [add_smul, Finset.sum_add_distrib]
    rw [e, (h1 _).2]
  have ht_smul : ∀ (c : ℤ_[p]), ∀ y ∈ Λ, t (c • y) = c • t y := fun c y hy => by
    have e : c • y = ∑ i, (c • t y) i • w i := by
      conv_lhs => rw [← h2 y hy]
      simp [Finset.smul_sum, mul_smul]
    rw [e, (h1 _).2]
  obtain ⟨Hk, hHko, hHk0, hkeep⟩ := AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction.keeps_open p X.ρ X.H0_open X.act C.V C.V_open
  obtain ⟨H, hHo, hwt⟩ := hK.2.1
  have hG : IsOpen ((Hk ⊓ H : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact hHko.inter hHo
  refine ⟨cyclotomicAction (C.d + 1 + 0) (Hk ⊓ H) hG, fun v => t (κ v), fun j => latticeBasisForm (n := C.d + 1 + 0) w j,
    ⟨fun σ hσ => hHk0 hσ.1, fun σ hσ u => hkeep σ hσ.1 u, fun i => ⟨?_, ?_⟩, fun a => ?_, ?_⟩,
    hodgeTate_cyclotomicAction_latticeBasisForm C.d _ hG w hwli, fun v hv j => ?_⟩
  · obtain ⟨a, ℓ, ha, hℓ⟩ := h3 i
    exact div_cont _ a ha _ (fun v => ∑ j, ℓ j * κ v j)
      (continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp hc))
      fun v hv => hℓ (κ v) (hmem v hv)
  · intro x hx y hy
    show t (κ (x * y)) i = t (κ x) i + t (κ y) i
    rw [hadd x hx y hy, ht_add _ (hmem x hx) _ (hmem y hy)]
    rfl
  · obtain ⟨v, hv, hv'⟩ := (hΛ _).1 (h1 a).1
    exact ⟨v, hv, by show t (κ v) = a; rw [hv', (h1 a).2]⟩
  · intro σ hσ v hv i
    rw [cyclotomicAction_in hG hσ]
    show ((t (κ (X.ρ σ v)) i : ℤ_[p]) : ℚ_[p]) = cyclotomicValuePadic (σ : padicInertiaSubgroup p) * ((t (κ v) i : ℤ_[p]) : ℚ_[p])
    rw [hwt σ hσ.2 v, ht_smul _ _ (hmem v hv), Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, cyclotomicValuePadic_val]
    rfl
  · change algebraMap ℚ_[p] ℂ_[p] (∑ i, ((t (κ v) i : ℤ_[p]) : ℚ_[p]) * (w i j : ℚ_[p])) = GaussFieldAbelConverse.zc p (κ v j)
    have e := congrArg (fun y : Fin (C.d + 1) → ℤ_[p] => ((y j : ℤ_[p]) : ℚ_[p])) (h2 _ (hmem v hv))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PadicInt.coe_sum, PadicInt.coe_mul] at e
    rw [e]
    rfl

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
