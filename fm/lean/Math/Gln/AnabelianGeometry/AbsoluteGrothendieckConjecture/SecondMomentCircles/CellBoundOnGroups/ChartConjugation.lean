import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.IntermediateStatements

namespace AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Rho
variable {F : Type} [Group F] [TopologicalSpace F] {Q : Dist p F} {V V' : Subgroup F} {h' : ℕ}
  {π' : F → Lat p (Fin h')} {μ' : Dist p (Lat p (Fin h'))}

theorem conj_mem_of_normal_subgroupOf (hle : V' ≤ V) [hN : (V'.subgroupOf V).Normal] (g : V) {x : F}
    (hx : x ∈ V') : (g : F) * x * (g : F)⁻¹ ∈ V' := by
  have h1 : (⟨x, hle hx⟩ : V) ∈ V'.subgroupOf V := Subgroup.mem_subgroupOf.mpr hx
  have h2 := hN.conj_mem _ h1 g
  rw [Subgroup.mem_subgroupOf] at h2
  simpa using h2

theorem abelianisationChart_end_ext (hc : IsAbelianisationChart p Q V' h' π' μ')
    {L L' : Module.End ℤ_[p] (Lat p (Fin h'))} (h : ∀ x ∈ V', L (π' x) = L' (π' x)) : L = L' := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨x, hx, rfl⟩ := hc.2.1 a
  exact h x hx

variable [IsTopologicalGroup F]

theorem exists_end_chart_conj (hc : IsAbelianisationChart p Q V' h' π' μ') (hle : V' ≤ V)
    [(V'.subgroupOf V).Normal] (g : V) :
    ∃ L : Module.End ℤ_[p] (Lat p (Fin h')),
      ∀ x ∈ V', L (π' x) = π' ((g : F) * x * (g : F)⁻¹) := by
  have hhom : ∀ i, IsHom p V' (fun x => π' ((g : F) * x * (g : F)⁻¹) i) := by
    intro i
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : F => (g : F) * x * (g : F)⁻¹) :=
        (continuous_const.mul continuous_id).mul continuous_const
      exact (hc.2.2.1 i).1.comp hcont.continuousOn (fun x hx => conj_mem_of_normal_subgroupOf hle g hx)
    · intro x hx y hy
      show π' ((g : F) * (x * y) * (g : F)⁻¹) i =
        π' ((g : F) * x * (g : F)⁻¹) i + π' ((g : F) * y * (g : F)⁻¹) i
      have e : (g : F) * (x * y) * (g : F)⁻¹ =
          ((g : F) * x * (g : F)⁻¹) * ((g : F) * y * (g : F)⁻¹) := by group
      rw [e, hc.1 _ (conj_mem_of_normal_subgroupOf hle g hx) _ (conj_mem_of_normal_subgroupOf hle g hy)]
      rfl
  choose l hl using fun i => hc.2.2.2.1 _ (hhom i)
  refine ⟨LinearMap.pi l, fun x hx => ?_⟩
  funext i
  rw [LinearMap.pi_apply]
  exact (hl i x hx).symm

def chartConjLinearMap (hc : IsAbelianisationChart p Q V' h' π' μ') (hle : V' ≤ V) [(V'.subgroupOf V).Normal]
    (g : V) : Module.End ℤ_[p] (Lat p (Fin h')) :=
  (exists_end_chart_conj p hc hle g).choose

theorem chartConjEnd_apply_chart (hc : IsAbelianisationChart p Q V' h' π' μ') (hle : V' ≤ V)
    [(V'.subgroupOf V).Normal] (g : V) (x : F) (hx : x ∈ V') :
    chartConjLinearMap p hc hle g (π' x) = π' ((g : F) * x * (g : F)⁻¹) :=
  (exists_end_chart_conj p hc hle g).choose_spec x hx

def chartConjMonoidHom (hc : IsAbelianisationChart p Q V' h' π' μ') (hle : V' ≤ V) [(V'.subgroupOf V).Normal] :
    V →* Module.End ℤ_[p] (Lat p (Fin h')) where
  toFun := chartConjLinearMap p hc hle
  map_one' := abelianisationChart_end_ext p hc fun x hx => by
    rw [chartConjEnd_apply_chart p hc hle 1 x hx, Module.End.one_apply]
    simp
  map_mul' g g' := abelianisationChart_end_ext p hc fun x hx => by
    rw [chartConjEnd_apply_chart p hc hle (g * g') x hx, Module.End.mul_apply, chartConjEnd_apply_chart p hc hle g' x hx,
      chartConjEnd_apply_chart p hc hle g _ (conj_mem_of_normal_subgroupOf hle g' hx)]
    congr 1
    push_cast
    group

theorem chartConjHom_eq_one_of_mem (hc : IsAbelianisationChart p Q V' h' π' μ') (hle : V' ≤ V) [(V'.subgroupOf V).Normal]
    (g : V) (hg : g ∈ V'.subgroupOf V) : chartConjMonoidHom p hc hle g = 1 := by
  have hg' : (g : F) ∈ V' := Subgroup.mem_subgroupOf.mp hg
  refine abelianisationChart_end_ext p hc fun x hx => ?_
  show chartConjLinearMap p hc hle g (π' x) = (1 : Module.End ℤ_[p] (Lat p (Fin h'))) (π' x)
  rw [chartConjEnd_apply_chart p hc hle g x hx, hc.1 _ (V'.mul_mem hg' hx) _ (V'.inv_mem hg'),
    hc.1 _ hg' _ hx, abelianisationChart_inv p hc hg', Module.End.one_apply]
  abel

theorem exists_quotient_rep_chart_conj (hc : IsAbelianisationChart p Q V' h' π' μ') (hle : V' ≤ V)
    [(V'.subgroupOf V).Normal] :
    ∃ ρ : (↥V ⧸ V'.subgroupOf V) →* Module.End ℤ_[p] (Lat p (Fin h')),
      ∀ (g : V) (x : F), x ∈ V' →
        ρ (g : ↥V ⧸ V'.subgroupOf V) (π' x) = π' ((g : F) * x * (g : F)⁻¹) :=
  ⟨QuotientGroup.lift (V'.subgroupOf V) (chartConjMonoidHom p hc hle)
      (fun g hg => (MonoidHom.mem_ker).mpr (chartConjHom_eq_one_of_mem p hc hle g hg)),
    fun g x hx => by
      rw [QuotientGroup.lift_mk]
      exact chartConjEnd_apply_chart p hc hle g x hx⟩

end Rho

theorem RhoP_thm : chartConjugationThroughQuotient p :=
  fun _ _ _ _ _ _ _ _ _ _ hc hle _ => exists_quotient_rep_chart_conj p hc hle


end
end AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups
