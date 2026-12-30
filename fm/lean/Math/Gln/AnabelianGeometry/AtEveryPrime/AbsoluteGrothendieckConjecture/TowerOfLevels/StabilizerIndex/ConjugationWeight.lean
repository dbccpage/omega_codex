import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StabilizerIndex.ConjugationWeight
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Equivariance.Main


namespace AbsoluteGrothendieck.W77.StabilizerIndex
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem conj_mem_weight_atEveryPrime (X : CtxAtEveryPrime p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (s : X.F)
    (hs : ∀ u ∈ V, s * u * s⁻¹ ∈ V) {k : ℤ} {φ : V → ℂ_[p]} (h : φ ∈ HomsOfWeight₂ p X.ρ V k) :
    (fun u : V => φ ⟨s * u * s⁻¹, hs u u.2⟩) ∈ HomsOfWeight₂ p X.ρ V k := by
  obtain ⟨H, h1, h2, h3⟩ := h
  obtain ⟨H', g1, g2, hK, -⟩ := X.hyp.1.2.2.2.2.2 V hV
  let K : Subgroup X.H0 :=
    { carrier := {σ | (σ : padicInertiaSubgroup p) ∈ H' ∧ X.ρ σ s * s⁻¹ ∈ V}
      one_mem' := ⟨H'.one_mem, by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨H'.mul_mem ha.1 hb.1, by
        have := V.mul_mem ((hK a ha.1 _).2 hb.2) ha.2
        simpa [mul_assoc] using this⟩
      inv_mem' := fun {a} ha => ⟨H'.inv_mem ha.1, by
        have := V.inv_mem ((hK a⁻¹ (H'.inv_mem ha.1) _).2 ha.2)
        simpa [mul_assoc] using this⟩ }
  have hc : Continuous fun σ : X.H0 => X.ρ σ s * s⁻¹ :=
    (X.hyp.1.2.2.2.2.1.comp (continuous_id.prodMk continuous_const)).mul continuous_const
  have hKo : IsOpen (K : Set X.H0) := (g1.preimage continuous_subtype_val).inter (hV.preimage hc)
  have hK2 : IsOpen ((K.map X.H0.subtype : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_map]
    exact X.hyp.1.2.1.isOpenMap_subtype_val _ hKo
  refine ⟨H ⊓ K.map X.H0.subtype, by rw [Subgroup.coe_inf]; exact h1.inter hK2, inf_le_left.trans h2,
    ⟨h3.1.1.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _),
      fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
  · rw [← h3.1.2]
    exact congrArg φ (Subtype.ext (by simp [mul_assoc]))
  · have hσK : σ ∈ K := (Subgroup.mem_map_iff_mem X.H0.subtype_injective).1 hσ.2
    have hm : X.ρ σ (s * u * s⁻¹) ∈ V := (hK σ hσK.1 _).2 (hs u u.2)
    refine Eq.trans ?_ (h3.2 σ hσ.1 ⟨s * u * s⁻¹, hs u u.2⟩ hm)
    exact (PeriodEquivariance.hom_apply_conj_atEveryPrime (φ := φ) h3.1 ⟨_, hσK.2⟩ _).symm.trans (congrArg φ (Subtype.ext (by simp [mul_assoc])))

end

end AbsoluteGrothendieck.W77.StabilizerIndex
