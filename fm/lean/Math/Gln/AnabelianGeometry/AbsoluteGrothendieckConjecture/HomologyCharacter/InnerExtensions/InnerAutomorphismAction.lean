import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.CircleWithSection.Transport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.InnerExtensions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} (τ : E →* π.ker)

theorem is_eq (hτ : ∀ (e : E) (z : π.ker), e * (z : E) * e⁻¹ = ((τ e * z * (τ e)⁻¹ : π.ker) : E)) {e : E}
    {z y : π.ker} (h : (y : E) = e * (z : E) * e⁻¹) : y = τ e * z * (τ e)⁻¹ := Subtype.ext (h.trans (hτ e z))

theorem is_fin (hτ : ∀ (e : E) (z : π.ker), e * (z : E) * e⁻¹ = ((τ e * z * (τ e)⁻¹ : π.ker) : E)) (c : π.ker) :
    HasFiniteConjClassOrbit π c :=
  ⟨{c}, fun γ _ h => ⟨c, Finset.mem_singleton_self c, τ γ, congrArg Cyc (is_eq τ hτ h)⟩⟩

theorem weight_condition_of_inner_action [CompactSpace π.ker] [T2Space E] [TotallyDisconnectedSpace E] (hc : Continuous τ)
    (hτ : ∀ (e : E) (z : π.ker), e * (z : E) * e⁻¹ = ((τ e * z * (τ e)⁻¹ : π.ker) : E))
    (hP : ProP p π.ker) (hS : Surf p (⊤ : Subgroup π.ker)) : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := by
  intro V hV φ hφ
  obtain ⟨g, a, b, h1⟩ := OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p π.ker hP hS V hV
  obtain ⟨l, hl, hle⟩ := u0_h2_dual p h1
  have e0 : φ = ∑ j : Fin g ⊕ Fin g, φ (Sum.elim a b j) • fun u : V => (rankOneBaseCp p).ι (l j u) := by
    funext u
    rw [u0_h2_span p hV h1 hl hle hφ u, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [e0]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨u0_h2_isHomC p (hl j), 0, V.comap τ, Or.inl rfl, hV.preimage hc, fun e he u y hy => ?_⟩)
  have ht : τ e ∈ V := he
  obtain rfl := is_eq τ hτ hy
  refine ⟨V.mul_mem (V.mul_mem ht u.2) (V.inv_mem ht), ?_⟩
  have e1 : l j (τ e * u * (τ e)⁻¹) = l j u := by
    rw [(hl j).2 _ (V.mul_mem ht u.2) _ (V.inv_mem ht), (hl j).2 _ ht _ u.2, isHom_map_inv₃ p (hl j) ht]
    ring
  rw [zpow_zero, one_mul]
  exact (congrArg (rankOneBaseCp p).ι e1).trans (padicAbsGalois_smul_algebraMap (π e : padicAbsGaloisGroup p) (l j u : ℚ_[p])).symm

theorem is_by (hτ : ∀ (e : E) (z : π.ker), e * (z : E) * e⁻¹ = ((τ e * z * (τ e)⁻¹ : π.ker) : E)) {g : ℕ}
    (a b : Fin g → (⊤ : Subgroup π.ker)) (e : E) : ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) 1 := by
  have h : ∀ z : π.ker, MulAut.conjNormal e z = τ e * z * (τ e)⁻¹ :=
    fun z => is_eq τ hτ (MulAut.conjNormal_apply e z)
  intro l l' hl hl'
  simp only [h, ActionOnDouble.phi_conj p hl, ActionOnDouble.phi_conj p hl', one_mul]

theorem is_not (hp : p ≠ 2) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hs : Function.Surjective π)
    (hτ : ∀ (e : E) (z : π.ker), e * (z : E) * e⁻¹ = ((τ e * z * (τ e)⁻¹ : π.ker) : E)) {g : ℕ}
    {a b : Fin g → (⊤ : Subgroup π.ker)} (hS : SurfSys p ⊤ g a b) (U : Subgroup (padicAbsGaloisGroup p))
    (hU : IsOpen (U : Set (padicAbsGaloisGroup p))) (h : ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ U →
      (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) (chE π e)) : False := by
  refine one_ne_zero (tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_of_ne_two hp) ((U ⊓ Γ).comap (padicInertiaSubgroup p).subtype)
    ((hU.inter hΓ).preimage continuous_subtype_val) 1 one_ne_zero (1 : ℂ_[p]) fun σ hσ => ?_)
  obtain ⟨e, he⟩ := hs ⟨σ, hσ.2⟩
  have k : (π e : padicAbsGaloisGroup p) = σ := congrArg Subtype.val he
  have e1 := NodalSurfaceGroup.CircleWithSection.sh_uniq hS (h e (by rw [k]; exact hσ.1) (by rw [k]; exact σ.2)) (is_by τ hτ a b e)
  rw [chE, k] at e1
  have e2 : inertiaCyclotomicChar p σ = 1 := Units.ext e1
  have h1 : σ • (1 : ℂ_[p]) = 1 := map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
  rw [h1, mul_one, cyclotomicCharPow, e2, one_zpow, Units.val_one, map_one]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.InnerExtensions
