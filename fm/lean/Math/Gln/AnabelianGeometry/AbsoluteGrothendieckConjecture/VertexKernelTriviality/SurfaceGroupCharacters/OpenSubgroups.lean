import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CharacterKernels.Main

namespace AbsoluteGrothendieck.LeglessGraphSystems.SurfaceGroupCharacters
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section

theorem map_surfaceRelator₃ {G G' : Type} [Group G] [Group G'] (f : G →* G') {g : ℕ} (α β : Fin g → G) :
    f (rel α β (nil G)) = rel (fun i : Fin g => f (α i)) (fun i : Fin g => f (β i)) (nil G') := by
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv, List.ofFn_zero,
    List.prod_nil, map_one]

theorem surfaceRelator_eq_one_of_commGroup {Q : Type} [CommGroup Q] {g : ℕ} (α β : Fin g → Q) : rel α β (nil Q) = 1 := by
  rw [rel, List.ofFn_zero, List.prod_nil, mul_one, List.prod_ofFn]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {g : ℕ} {α β : Fin g → G}

theorem locallyConstant_hom_ext_generators₂ (h : PreAll α β (nil G)) {P : Type} [Group P] [Finite P] {s t : G →* P}
    (hs : IsLocallyConstant s) (ht : IsLocallyConstant t) (ha : ∀ i : Fin g, s (α i) = t (α i))
    (hb : ∀ i : Fin g, s (β i) = t (β i)) : s = t := by
  obtain ⟨t0, -, hu⟩ := h.2 P (fun i => t (α i)) (fun i => t (β i)) (nil P) (by rw [← map_surfaceRelator₃, h.1, map_one])
  exact (hu s ⟨hs, ha, hb, fun c => c.elim0⟩).trans (hu t ⟨ht, fun _ => rfl, fun _ => rfl, fun c => c.elim0⟩).symm

theorem finite_locallyConstant_hom_surface (h : PreAll α β (nil G)) (P : Type) [Group P] [Finite P] :
    Finite {s : G →* P // IsLocallyConstant s} :=
  Finite.of_injective (fun s : {s : G →* P // IsLocallyConstant s} =>
    ((fun i : Fin g => s.1 (α i)), fun i : Fin g => s.1 (β i))) fun s t e =>
    Subtype.ext (locallyConstant_hom_ext_generators₂ h s.2 t.2 (congrFun (congrArg Prod.fst e)) (congrFun (congrArg Prod.snd e)))

theorem exists_locallyConstant_lift_of_surjective₂ (h : PreAll α β (nil G)) {P Q : Type} [CommGroup P] [Group Q] [Finite P] [Finite Q]
    (π : P →* Q) (hπ : Function.Surjective π) (t : G →* Q) (ht : IsLocallyConstant t) :
    ∃ s : G →* P, IsLocallyConstant s ∧ ∀ u : G, π (s u) = t u := by
  obtain ⟨s, ⟨h1, h2, h3, -⟩, -⟩ := h.2 P (fun i => Function.surjInv hπ (t (α i)))
    (fun i => Function.surjInv hπ (t (β i))) (nil P) (surfaceRelator_eq_one_of_commGroup _ _)
  have := locallyConstant_hom_ext_generators₂ h (s := π.comp s) (by rw [MonoidHom.coe_comp]; exact h1.comp _) ht
    (fun i => by rw [MonoidHom.comp_apply, h2, Function.surjInv_eq hπ])
    (fun i => by rw [MonoidHom.comp_apply, h3, Function.surjInv_eq hπ])
  exact ⟨s, h1, fun u => DFunLike.congr_fun this u⟩
end

def OpenSubgroupsAreSurfaceGroups : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F) (U : Subgroup F),
    2 ≤ g → PreAll α β (nil F) → IsOpen (U : Set F) →
    ∃ α1 β1 : Fin (U.index * (g - 1) + 1) → U, PreAll α1 β1 (nil U)

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g : ℕ} {α β : Fin g → F}

theorem finite_characters_openSubgroup (hT : OpenSubgroupsAreSurfaceGroups) (hg : 2 ≤ g) (h : PreAll α β (nil F)) {N : Subgroup F} (hN : IsOpen (N : Set F))
    (C : Type) [CommGroup C] [Finite C] : Finite (gr_H N C) := by
  obtain ⟨α1, β1, h1⟩ := hT F g α β N hg h hN
  exact finite_locallyConstant_hom_surface h1 C

end
end AbsoluteGrothendieck.LeglessGraphSystems.SurfaceGroupCharacters
