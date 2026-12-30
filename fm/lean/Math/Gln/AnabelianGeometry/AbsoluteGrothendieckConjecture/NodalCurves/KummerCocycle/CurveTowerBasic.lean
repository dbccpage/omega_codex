import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodalDataFieldStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.Main

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ℤ_[p]} {g : ℕ}

theorem group_property_aux (hI : C.IsCurveGaloisGroup ε ι pr y h g) : AbsoluteGrothendieck.CurveSurfaceGroup.Grp p C.S C.π := hI.2.2.2.1

theorem curveTower_acts (hI : C.IsCurveGaloisGroup ε ι pr y h g) : AbsoluteGrothendieck.ProPCurveIsomorphisms.Acts C.π (C.Φ.comp ι) := hI.2.2.2.2.2.2.2.1

theorem charZero_curve_functionField : CharZero C.M := charZero_of_injective_algebraMap (algebraMap (Qb p) C.M).injective

theorem curveTower_inclusion_injective [T2Space F] (hI : C.IsCurveGaloisGroup ε ι pr y h g) : Function.Injective ι := by
  have := charZero_curve_functionField (C := C)
  obtain ⟨hc, hs, -⟩ := group_property_aux hI
  refine (injective_iff_map_eq_one ι).2 fun d hd => ?_
  obtain ⟨γ, rfl⟩ := hs d
  exact AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers.map_eq_one_of_fixes_kernel_field hc fun z => by
    rw [← curveTower_acts hI γ z]
    simp [hd]

theorem curve_action_inclusion_trivial (hI : C.IsCurveGaloisGroup ε ι pr y h g) (d : F) (z : C.M) : C.a (ι d) z = z := by
  obtain ⟨-, hs, -⟩ := group_property_aux hI
  obtain ⟨γ, rfl⟩ := hs d
  apply (algebraMap C.M (Fx C.π)).injective
  rw [← hI.2.2.2.2.2.2.2.2.1 (ι (C.π γ)) z]
  apply Subtype.ext
  exact (curveTower_acts hI γ _).trans (γ.commutes z)

theorem algebraMap_tower_const_eq (c : Qb p) : algebraMap (Qb p) (Fx C.π) c = algebraMap C.M (Fx C.π) (algebraMap (Qb p) C.M c) :=
  Subtype.ext (IsScalarTower.algebraMap_apply (Qb p) C.M (AlgebraicClosure C.M) c)

theorem curveTower_constant_eq_algebraMap (c : Qb p) : C.cs c = algebraMap (Qb p) (Fx C.π) c := (algebraMap_tower_const_eq c).symm

theorem curveTower_action_constant (hI : C.IsCurveGaloisGroup ε ι pr y h g) (e : E) (c : Qb p) :
    C.Φ e (algebraMap (Qb p) (Fx C.π) c) = algebraMap (Qb p) (Fx C.π) (pr e c) := by
  rw [algebraMap_tower_const_eq, algebraMap_tower_const_eq, hI.2.2.2.2.2.2.2.2.1, (hI.2.2.2.2.1 e).1 c]

theorem curveTower_proP (hIn : In p) [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (hI : C.IsCurveGaloisGroup ε ι pr y h g) : ProP p F :=
  ((hIn.grp (Qb p) C.M (AlgebraicClosure C.M) C.S).2.2 F C.π (group_property_aux hI)).1

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
