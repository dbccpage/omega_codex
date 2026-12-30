import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.FreeActions.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
noncomputable section
open Topology Filter

theorem fr_sec_lc {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (f : LocallyConstant (X × Y) Z) :
    IsLocallyConstant (fun x => f.comap ⟨fun y => (x, y), by fun_prop⟩) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x0
  have h := (isCompact_univ (X := Y)).eventually_forall_of_forall_eventually
    (P := fun x y => f (x, y) = f (x0, y)) (x₀ := x0) (by
      intro y _
      have h1 : ∀ᶠ z in 𝓝 (x0, y), f z = f (x0, y) := f.isLocallyConstant.eventually_eq _
      have h2 : ∀ᶠ z in 𝓝 (x0, y), f (x0, z.2) = f (x0, y) :=
        (f.isLocallyConstant.comp_continuous (f := fun z : X × Y => (x0, z.2))
          (by fun_prop)).eventually_eq (x0, y)
      filter_upwards [h1, h2] with z h1 h2
      rw [h1, h2])
  filter_upwards [h] with x hx
  ext y
  simpa [LocallyConstant.coe_comap] using hx y (Set.mem_univ _)

theorem locallyConstant_prod_eq_sum_mul {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [Semiring Z] (f : LocallyConstant (X × Y) Z) :
    ∃ (n : ℕ) (a : Fin n → LocallyConstant X Z) (b : Fin n → LocallyConstant Y Z),
      ∀ x y, f (x, y) = ∑ i, a i x * b i y := by
  classical
  let G : LocallyConstant X (LocallyConstant Y Z) := ⟨_, fr_sec_lc f⟩
  have hfin : (Set.range G).Finite := G.range_finite
  let s := hfin.toFinset
  let e := s.equivFin
  refine ⟨s.card, fun i => ⟨fun x => if G x = (e.symm i : LocallyConstant Y Z) then 1 else 0,
    G.isLocallyConstant.comp (fun g => if g = (e.symm i : LocallyConstant Y Z) then (1 : Z) else 0)⟩, fun i => (e.symm i : LocallyConstant Y Z), ?_⟩
  intro x y
  have hs : G x ∈ s := hfin.mem_toFinset.mpr (Set.mem_range_self x)
  have key : ∑ i : Fin s.card, (if G x = (e.symm i : LocallyConstant Y Z) then (1 : Z) else 0) *
      (e.symm i : LocallyConstant Y Z) y =
      ∑ c : s, (if G x = (c : LocallyConstant Y Z) then (1 : Z) else 0) * (c : LocallyConstant Y Z) y :=
    Equiv.sum_comp e.symm (fun c : s => (if G x = (c : LocallyConstant Y Z) then (1 : Z) else 0) *
      (c : LocallyConstant Y Z) y)
  simp only [LocallyConstant.coe_mk]
  rw [key, Finset.sum_coe_sort s (fun c => (if G x = c then (1 : Z) else 0) * c y)]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq s (G x) (fun c => c y), if_pos hs]
  rfl

theorem locallyConstantProdEqSum_holds (p : ℕ) [Fact p.Prime] : locallyConstantProdEqSum p := by
  intro X Y _ _ _ _ _ _ _ _ f
  exact locallyConstant_prod_eq_sum_mul f

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
