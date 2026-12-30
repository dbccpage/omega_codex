import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Reduction.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.ActionAndMarking

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.WeightCondition₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductTowers.TowerReduction₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ Γ3 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem inertia_action_hypotheses_of_section (π : E →* Γ) (ρ : InertiaOfOpenSubgroup p Γ3 →* MulAut π.ker) (hO : OvI p π Γ3 ρ) :
    isJointlyContinuousAction p (InertiaOfOpenSubgroup p Γ3) π.ker ρ := by
  obtain ⟨-, -, s, hsc, -, hρ⟩ := hO
  show Continuous fun q : InertiaOfOpenSubgroup p Γ3 × π.ker => ρ q.1 q.2
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ fun q : InertiaOfOpenSubgroup p Γ3 × π.ker => ρ q.1 q.2) =
      fun q => s q.1 * (q.2 : E) * (s q.1)⁻¹ := by
    funext q; exact hρ q.1 q.2
  rw [this]
  exact ((hsc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
    (hsc.comp continuous_fst).inv

theorem inertia_secondHomology_cyclotomic_of_extension (π : E →* Γ) (ρ : InertiaOfOpenSubgroup p Γ3 →* MulAut π.ker) (hO : OvI p π Γ3 ρ) {g : ℕ}
    {a b : Fin g → (⊤ : Subgroup π.ker)} (h : H2E p π a b) : InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b := by
  obtain ⟨-, -, s, -, hs, hρ⟩ := hO
  intro σ l l' hl hl'
  have e : ∀ z : π.ker, ρ σ z = MulAut.conjNormal (s σ) z := fun z =>
    Subtype.ext (by rw [hρ, MulAut.conjNormal_apply])
  have h1 := h (s σ) l l' hl hl'
  rw [hs] at h1
  simp only [e]
  exact h1

theorem noStableProcyclicClass_of_noStableNoncuspidalClass (π : E →* Γ) (hπ : Continuous π) (ρ : InertiaOfOpenSubgroup p Γ3 →* MulAut π.ker) (hO : OvI p π Γ3 ρ) {g : ℕ}
    {a b : Fin g → (⊤ : Subgroup π.ker)} (hyp : ClosedSurfaceGroupHypotheses p ρ a b)
    (hN : NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker)) : NoStableMaximalProcyclicClass p ρ := by
  classical
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨-, -, s, -, hs, hρ⟩ := hO
  rintro c hc ⟨H, hHo, hH0, hH⟩
  obtain ⟨k, z, -, hZ⟩ := AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses.finitelyManyStableClasses_holds p _ _ ρ g a b hyp
  refine hN c hc (by rintro ⟨i, -⟩; exact i.elim0) ⟨Finset.univ.image z, fun γ c' hc' => ?_⟩
  have e : c' = MulAut.conjNormal γ c := Subtype.ext (by rw [hc', MulAut.conjNormal_apply])
  have h2 : MaxCyc c' := e ▸ InertiaExtension.maxCyc_conjNormal p π γ hc
  let τ : padicAbsGaloisGroup p := π γ
  let cj : padicInertiaSubgroup p →* padicInertiaSubgroup p := MonoidHom.mk' (fun σ => ⟨_, InertiaExtension.conj_mem_padicInertiaSubgroup p τ σ.2⟩) fun a b =>
    Subtype.ext (by simp [mul_assoc])
  have hcj : Continuous cj := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have h1 : c' ∈ GaloisEigenclassElements p ρ := AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses.stableClassMemClosed_holds p _ _ ρ g a b hyp c' h2 ⟨H.comap cj ⊓ InertiaOfOpenSubgroup p Γ3,
    (hHo.preimage hcj).inter hyp.1.2.1, inf_le_right, fun σ hσ => by
      let σ' : InertiaOfOpenSubgroup p Γ3 := ⟨cj σ, hH0 hσ.1⟩
      obtain ⟨t, ht⟩ := hH σ' hσ.1
      have hd : γ⁻¹ * s σ * γ * (s σ')⁻¹ ∈ π.ker := by
        apply Subtype.ext
        simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hs, Subgroup.coe_one]
        exact mul_inv_cancel _
      let d : π.ker := ⟨_, hd⟩
      let Φ : MulAut π.ker := MulAut.conjNormal (γ * d)
      have hmap : ∀ {x y : π.ker}, x ∈ Cyc y → Φ x ∈ Cyc (Φ y) := fun h =>
        AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem Φ.toMonoidHom (InertiaExtension.continuous_conjNormal_ker p π _) h
      have e1 : ρ σ c' = Φ (ρ σ' c) := Subtype.ext (by
        rw [hρ, hc', MulAut.conjNormal_apply, hρ]
        simp only [d]
        group)
      have e2 : MulAut.conjNormal γ (d * t) * c' * (MulAut.conjNormal γ (d * t))⁻¹ = Φ (t * c * t⁻¹) :=
        Subtype.ext (by
          simp only [Φ, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply, hc']
          group)
      exact ⟨MulAut.conjNormal γ (d * t), by
        rw [e1, e2]
        exact le_antisymm (procyclic_le_of_mem₂ (hmap (ht ▸ mem_cyc_self₂ _))) (procyclic_le_of_mem₂ (hmap (ht ▸ mem_cyc_self₂ _)))⟩⟩
  rcases hZ h1 with h3 | h3
  · obtain ⟨i, hi⟩ := InertiaExtension.cusp_cc h2 h3
    exact ⟨z i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
  · exact absurd h3 h2.1

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.WeightCondition₂
