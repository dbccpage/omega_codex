import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.UnramifiedSurfaceGroups

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.MaximalProPQuotient₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up Quo Up_Cut)
open AbsoluteGrothendieck.ClosedSurfaceTowers.Cv (surfSys_of_pre rel_nil_eq_prod_commutators SurfaceRelationSolutions card_surfaceRelationSolutions)
open AbsoluteGrothendieck.CurveSurfaceGroup (as_rel_map)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem proP_presentation_of_profinite_presentation {g : ℕ} {α β : Fin g → F} (h : PreAll α β (nil F)) : CurveSurfaceGroup.Pre p α β (nil F) :=
  ⟨h.1, fun P _ _ _ a b ξ hr => h.2 P a b ξ hr⟩

theorem card_locallyConstant_homs_eq_pow_mul_pow {g : ℕ} {α β : Fin g → F} (h : PreAll α β (nil F)) (A : Type) [CommGroup A] [Finite A] :
    Nat.card {χ : F →* A // IsLocallyConstant χ} = Nat.card A ^ g * Nat.card A ^ g := by
  rw [← card_surfaceRelationSolutions A g]
  have hr : ∀ χ : F →* A, rel (fun i => χ (α i)) (fun i => χ (β i)) (nil A) = 1 := fun χ => by
    have := as_rel_map χ α β (nil F)
    rw [h.1, map_one, rel_nil_eq_prod_commutators] at this
    rw [rel_nil_eq_prod_commutators]
    exact this.symm
  refine Nat.card_congr (Equiv.ofBijective (fun χ => (⟨(fun i => χ.1 (α i), fun i => χ.1 (β i)), hr χ.1⟩ : SurfaceRelationSolutions A g))
    ⟨fun χ ψ e => ?_, fun r => ?_⟩)
  · have e1 := congrArg (fun w : SurfaceRelationSolutions A g => w.1.1) e
    have e2 := congrArg (fun w : SurfaceRelationSolutions A g => w.1.2) e
    exact Subtype.ext ((h.2 A _ _ _ (hr ψ.1)).unique ⟨χ.2, congrFun e1, congrFun e2, fun c => c.elim0⟩
      ⟨ψ.2, fun _ => rfl, fun _ => rfl, fun c => c.elim0⟩)
  · obtain ⟨t, h0, ha, hb, -⟩ := (h.2 A r.1.1 r.1.2 (nil A) r.2).exists
    exact ⟨⟨t, h0⟩, Subtype.ext (Prod.ext (funext ha) (funext hb))⟩

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {U : Subgroup F}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
  [TotallyDisconnectedSpace F1] {q : U →* F1}

theorem proP_presentation_maximal_quotient (hUp : Up_Cut) (hU : IsOpen (U : Set F)) (hq : Up p U q) {g : ℕ} {α β : Fin g → U}
    (h : PreAll α β (nil U)) : CurveSurfaceGroup.Pre p (fun i => q (α i)) (fun i => q (β i)) (nil F1) := by
  refine ⟨?_, fun P _ _ hP a b ξ hr => ?_⟩
  · have := as_rel_map q α β (nil U)
    rw [h.1, map_one, rel_nil_eq_prod_commutators] at this
    rw [rel_nil_eq_prod_commutators]
    exact this.symm
  · obtain ⟨t, ⟨h0, ha, hb, -⟩, hu⟩ := h.2 P a b ξ hr
    obtain ⟨t', k0, kt⟩ := ((hUp p F U hU).2 F1 q hq).2.2.1 P t hP h0
    refine ⟨t', ⟨k0, fun i => (kt _).trans (ha i), fun i => (kt _).trans (hb i), fun c => c.elim0⟩, ?_⟩
    rintro t1 ⟨j0, ja, jb, -⟩
    have e := hu (t1.comp q) ⟨j0.comp_continuous hq.1, ja, jb, fun c => c.elim0⟩
    refine MonoidHom.ext fun y => ?_
    obtain ⟨u, rfl⟩ := hq.2.1 y
    rw [kt, ← e]
    rfl

theorem two_le_index_mul_genus_sub_one_add_one (hU : IsOpen (U : Set F)) {g : ℕ} (hg : 2 ≤ g) : 2 ≤ U.index * (g - 1) + 1 := by
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  have k : 0 < U.index := Nat.pos_of_ne_zero U.index_ne_zero_of_finite
  have : 0 < U.index * (g - 1) := Nat.mul_pos k (by omega)
  omega

variable (p) in
theorem maximalProPQuotient_surfaceGroup_of_open (hT : OpenSubgroupIsSurfaceGroup) (hUp : Up_Cut) : Sur_Cut p := by
  intro F _ _ _ _ _ _ g α β U F1 _ _ _ _ _ _ q hg hP hU hq
  obtain ⟨α1, β1, h1, -⟩ := hT F g α β U (by omega) hP hU
  exact ⟨_, _, surfSys_of_pre (proP_presentation_maximal_quotient hUp hU hq h1) (two_le_index_mul_genus_sub_one_add_one hU hg)⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.MaximalProPQuotient₂
