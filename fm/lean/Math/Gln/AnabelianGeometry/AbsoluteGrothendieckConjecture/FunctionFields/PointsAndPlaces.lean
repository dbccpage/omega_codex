import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PointsAndPlaces.CountingPlaces

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

section TrivialPlaces
variable {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {F' : Type} [Field F']
  [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F']
  [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'}

theorem dx_constExt_comm (hι : IsConstExt k k' ι) (a : F) : dx k' F' (ι a) = ι (dx k F a) := dx_map_constExt hι a

theorem pt_ord (hι : IsConstExt k k' ι) {V' : Place k' F'} {V : Place k F} (h : Over ι V' V) (a : F) :
    ord V' (ι a) = ord V a := ord_constExt_of_over hι h a

theorem pt_indep (hι : IsConstExt k k' ι) (m : ℕ) (c : Fin m → k') (f : Fin m → F)
    (hc : LinearIndependent k c) (h : ∑ j, algebraMap k' F' (c j) * ι (f j) = 0) : ∀ j, f j = 0 :=
  indep_over hι (disj_basis hι) m c f hc h

theorem pt_sum (hι : IsConstExt k k' ι) {M : Type} [AddCommMonoid M] (g : Place k' F' → M)
    (hg : (Function.support g).Finite) :
    ∑ᶠ V' : Place k' F', g V' = ∑ᶠ V : Place k F, g (pt_up hι V) +
      ∑ᶠ (V' : Place k' F') (_ : ∀ V : Place k F, ¬ Over ι V' V), g V' := finsum_places_constExt_split hι g hg

end TrivialPlaces

theorem pts : ClassPointsExist k F := by
  intro k' _ _ _ _ F' _ _ _ _ _ ι hι
  refine ⟨fun φ => ?_, fun V' => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨V', hV'⟩ := pt_exists hι φ
    exact ⟨V', hV', fun W hW => (pt_core hι φ).2 W V' hW hV'⟩
  · rw [not_over_iff_forall_mem hι]
    constructor
    · intro h
      exact ⟨pt_phi hι V' h, pt_phi_spec hι V' h⟩
    · rintro ⟨φ, hφ⟩
      exact pt_isVal_mem hφ
  · intro φ φ' h h'
    exact pt_isVal_eq h h'
  · intro h
    have hm := (not_over_iff_forall_mem hι V').1 h
    have hv := pt_phi_spec hι V' hm (algebraMap (RatFunc k) F RatFunc.X)
    rw [pt_iota_sub hι] at hv
    have h1 := (pt_core hι (pt_phi hι V' hm)).1 V' hv
    have ht := isUnif_of_ord V' h1
    rw [ordw_eq_ord_div_dx_uniformizer V' ht, dx_coordinate_sub_const_eq_one, div_one, ord_one]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
