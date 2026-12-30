import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.ProcyclicSubgroups

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
noncomputable section

section
variable {G T : Type} [Group G] [Group T]

def restrictActionToStableSubgroup (U : Subgroup T) (ρ : G →* MulAut T) (h : ∀ g, ∀ u ∈ U, ρ g u ∈ U) : G →* MulAut U where
  toFun g :=
    { toFun := fun u => ⟨ρ g u, h g u u.2⟩
      invFun := fun u => ⟨ρ g⁻¹ u, h g⁻¹ u u.2⟩
      left_inv := fun u => by
        apply Subtype.ext
        show ρ g⁻¹ (ρ g u) = u
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      right_inv := fun u => by
        apply Subtype.ext
        show ρ g (ρ g⁻¹ u) = u
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      map_mul' := fun u u' => by
        apply Subtype.ext
        show ρ g ((u : T) * u') = ρ g u * ρ g u'
        exact map_mul _ _ _ }
  map_one' := by
    ext u
    show ρ 1 (u : T) = u
    rw [map_one, MulAut.one_apply]
  map_mul' g g' := by
    ext u
    show ρ (g * g') (u : T) = ρ g (ρ g' u)
    rw [map_mul, MulAut.mul_apply]

theorem restrictActionToStableSubgroup_apply (U : Subgroup T) (ρ : G →* MulAut T) (h : ∀ g, ∀ u ∈ U, ρ g u ∈ U) (g : G) (u : U) :
    ((restrictActionToStableSubgroup U ρ h g u : U) : T) = ρ g u := rfl

theorem map_mulAut_eq_of_stable (N : Subgroup T) (ρ : G →* MulAut T) (h : ∀ g, ∀ z ∈ N, ρ g z ∈ N) (g : G) :
    N.map ((ρ g : T ≃* T) : T →* T) = N := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact h g z hz
  · intro z hz
    refine ⟨ρ g⁻¹ z, h g⁻¹ z hz, ?_⟩
    show ρ g (ρ g⁻¹ z) = z
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

def quotientGroupAction (N : Subgroup T) [N.Normal] (ρ : G →* MulAut T) (h : ∀ g, ∀ z ∈ N, ρ g z ∈ N) :
    G →* MulAut (T ⧸ N) where
  toFun g := QuotientGroup.congr N N (ρ g) (map_mulAut_eq_of_stable N ρ h g)
  map_one' := by
    ext q
    induction q using QuotientGroup.induction_on with | _ z => ?_
    rw [QuotientGroup.congr_mk, map_one]
    rfl
  map_mul' g g' := by
    ext q
    induction q using QuotientGroup.induction_on with | _ z => ?_
    rw [MulAut.mul_apply, QuotientGroup.congr_mk, QuotientGroup.congr_mk, QuotientGroup.congr_mk, map_mul]
    rfl

theorem quotientGroupAction_mk (N : Subgroup T) [N.Normal] (ρ : G →* MulAut T) (h : ∀ g, ∀ z ∈ N, ρ g z ∈ N) (g : G) (z : T) :
    quotientGroupAction N ρ h g (z : T ⧸ N) = ((ρ g z : T) : T ⧸ N) :=
  QuotientGroup.congr_mk _ _ _ (map_mulAut_eq_of_stable N ρ h g) _

end

section
variable {G T : Type} [Group G] [Group T] [TopologicalSpace G] [TopologicalSpace T] [IsTopologicalGroup T]

theorem restrictActionToStableSubgroup_cont (U : Subgroup T) (ρ : G →* MulAut T) (h : ∀ g, ∀ u ∈ U, ρ g u ∈ U)
    (hc : Continuous fun q : G × T => ρ q.1 q.2) : Continuous fun q : G × U => restrictActionToStableSubgroup U ρ h q.1 q.2 := by
  apply Continuous.subtype_mk
  exact hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem quotientGroupAction_cont (N : Subgroup T) [N.Normal] (ρ : G →* MulAut T) (h : ∀ g, ∀ z ∈ N, ρ g z ∈ N)
    (hc : Continuous fun q : G × T => ρ q.1 q.2) : Continuous fun q : G × (T ⧸ N) => quotientGroupAction N ρ h q.1 q.2 := by
  have hq : IsOpenQuotientMap (Prod.map id ((↑) : T → T ⧸ N) : G × T → G × (T ⧸ N)) :=
    IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk
  rw [hq.isQuotientMap.continuous_iff]
  have : (fun q : G × (T ⧸ N) => quotientGroupAction N ρ h q.1 q.2) ∘ (Prod.map id ((↑) : T → T ⧸ N)) =
      fun q : G × T => ((ρ q.1 q.2 : T) : T ⧸ N) := by
    funext q
    exact quotientGroupAction_mk N ρ h q.1 q.2
  rw [this]
  exact QuotientGroup.continuous_mk.comp hc

end
end
end AbsoluteGrothendieck.CrossedProductTowers.GM
