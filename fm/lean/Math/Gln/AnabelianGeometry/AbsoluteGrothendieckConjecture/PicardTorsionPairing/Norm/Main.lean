import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.Norm.NormValue

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)

theorem norm_divisor_and_values : Nrm_Cut := by
  intro k _ _ X Y a u hu
  classical
  letI : Algebra X.F Y.F := a.toRingHom.toAlgebra
  haveI : IsScalarTower k X.F Y.F := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  refine ⟨Algebra.norm X.F u, ps_norm_ne (k := k) hu, fun U E hU hE => ⟨ps_norm_ne (k := k) hu, fun V => ?_⟩,
    fun D D' hD hun => ?_⟩
  · obtain ⟨S, hS, -⟩ := ps_fib a V
    rw [(ps_push_iff a U E).1 hE, ps_map_sum _ _ V S hS, ps_norm_ord (F := X.F) hS hu]
    exact Finset.sum_congr rfl fun W _ => hU.2 W
  have hb : ∀ W : Place k Y.F, D' W = ord W (a (chosenUniformiser (ps_b a W))) * D (ps_b a W) := fun W =>
    (hD W).1 _ _ (ps_b_spec a W) (isUnif_uniformizer _)
  have he : ∀ W : Place k Y.F, 1 ≤ ord W (a (chosenUniformiser (ps_b a W))) := fun W =>
    ps_e_pos (a := a.toRingHom) (ps_b_spec a W) (isUnif_uniformizer _)
  have hs : ∀ W : Place k Y.F, W ∈ D'.support ↔ ps_b a W ∈ D.support := fun W => by
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hb, mul_ne_zero_iff]
    exact ⟨fun h => h.2, fun h => ⟨by have := he W; omega, h⟩⟩
  rw [ev_eq _ (D := D) subset_rfl, ev_eq _ (D := D') subset_rfl,
    ← Finset.prod_fiberwise_of_maps_to (t := D.support) (g := ps_b a) fun W hW => (hs W).1 hW]
  refine Finset.prod_congr rfl fun V hV => ?_
  have hS : ∀ W : Place k Y.F, W ∈ D'.support.filter (fun W => ps_b a W = V) ↔ placeBelowExtension X.F W = V := fun W => by
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(hs W).2 (by rw [show ps_b a W = V from h]; exact hV), h⟩⟩
  rw [val_norm_eq_prod_val_pow_ord hS (isUnif_uniformizer V) hu fun W hW =>
    hun W V (ps_b_iff.2 (Finset.mem_filter.1 hW).2) (Finsupp.mem_support_iff.1 hV), ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun W hW => ?_
  rw [hb, (Finset.mem_filter.1 hW).2, zpow_mul]
  rfl

end AbsoluteGrothendieck.PicTorsionPairing
