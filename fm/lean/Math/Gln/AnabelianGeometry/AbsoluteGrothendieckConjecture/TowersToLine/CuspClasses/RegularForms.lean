import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.ValuationSubrings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.LogarithmicDerivativeOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.RegularFormRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.FunctionFieldPrimitiveElement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.ChainRule

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch in
theorem uniqueValuationOverGauss_of_functionField (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] : RegularityStatement k M := by
  intro C _ _ _ _ R _ _ _ _ _ E _ _ ι φ C' L D hk hC hD hφ hι ⟨a, r, har, hr⟩ hX g hg P t O ht hO
  letI : Algebra R E := (ι : R →+* E).toAlgebra
  have ha : Transcendental k a := fun h => by
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k _
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
    rw [← hc, hk, ← ι.commutes] at har
    exact hr ((ι : R →+* E).injective har ▸ isAlgebraic_algebraMap _)
  obtain ⟨y, hy1, hy2⟩ := DerivationsRegularForms.exists_primitive_element_over_adjoin_simple a ha
  have hE : ∀ z ∈ IntermediateField.adjoin k {a}, φ z ∈ Set.range (algebraMap R E) :=
    DerivationsRegularForms.map_mem_of_mem_adjoin_simple φ (ι : R →+* E).fieldRange a (fun c => ⟨algebraMap C R (algebraMap k C c), by
      rw [hk]; exact ι.commutes _⟩) ⟨r, har.symm⟩
  let F := IntermediateField.adjoin R {φ y}
  haveI : FiniteDimensional R F := IntermediateField.adjoin.finiteDimensional (DerivationsRegularForms.isIntegral_map_of_range_subset φ _ hE hy2)
  have hF : ∀ m, φ m ∈ F := fun m => by
    have h : (IntermediateField.adjoin (IntermediateField.adjoin k {a}) {y}).toSubfield ≤ F.toSubfield.comap φ := by
      apply IntermediateField.adjoin_le_subfield
      · rintro _ ⟨c, rfl⟩
        obtain ⟨b, hb⟩ := hE c c.2
        change φ c ∈ F
        rw [← hb]
        exact F.algebraMap_mem b
      · rintro _ rfl
        exact IntermediateField.subset_adjoin R _ rfl
    exact h (by rw [hy1]; trivial)
  have hFL : ∀ w : F, (w : E) ∈ L := fun w => by
    have h : F.toSubfield ≤ L := by
      apply IntermediateField.adjoin_le_subfield
      · rintro _ ⟨c, rfl⟩
        exact hι c
      · rintro _ rfl
        exact hφ y
    exact h w.2
  letI : Algebra (RatFunc C) F := ((algebraMap R F).comp (algebraMap (RatFunc C) R)).toAlgebra
  letI : Algebra C F := ((algebraMap R F).comp (algebraMap C R)).toAlgebra
  haveI : IsScalarTower (RatFunc C) R F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional (RatFunc C) F := FiniteDimensional.trans (RatFunc C) R F
  haveI : IsScalarTower C (RatFunc C) F := IsScalarTower.of_algebraMap_eq fun c =>
    congrArg (algebraMap R F) (IsScalarTower.algebraMap_apply C (RatFunc C) R c)
  have c1 := DerivationsRegularForms.chainOfLevels_of_functionField C F E (algebraMap F E) C' L D hD (fun c => by
    change ι (algebraMap C R c) ∈ C'
    rw [ι.commutes]; exact hC c) hFL
  have c2 := DerivationsRegularForms.chainOfLevels_of_functionField k M E φ C' L D hD (fun c => hk c ▸ hC _) hφ
  have c3 := DerivationsRegularForms.chainOfLevels_of_functionField C R E (ι : R →+* E) C' L D hD (fun c => by
    change ι (algebraMap C R c) ∈ C'
    rw [ι.commutes]; exact hC c) hι
  have hOC : ∀ c : C, ι (algebraMap C R c) ∈ O := fun c => by
    have := P.2.1 c
    rw [← hO] at this
    exact this
  have htO : O.valuation (ι t) < 1 := by
    have := ht.2.1
    rw [← hO] at this
    exact (DerivationsRegularForms.valuation_comap_lt_one_iff₆ (ι : R →+* E) O t).mp this
  have ht0 : algebraMap R F t ≠ 0 := (map_ne_zero _).mpr ht.1
  have hs : (O.comap (algebraMap F E)).valuation (algebraMap R F t) < 1 :=
    (DerivationsRegularForms.valuation_comap_lt_one_iff₆ (algebraMap F E) O _).mpr htO
  let Q : Place C F := ⟨O.comap (algebraMap F E), hOC, fun h =>
    ((valuation_lt_one_iff_eq_zero_or_inv_notMem₅ _ _).mp hs).elim ht0 fun h1 => h1 (h ▸ trivial)⟩
  obtain ⟨s, h1, h2, h3⟩ := DerivationsRegularForms.exists_integral_div_dx_mem_of_regular φ O (fun c => by rw [hk, ← ι.commutes]; exact hOC _) g hg
  have h4 := (DerivationsRegularForms.valuation_comap_lt_one_iff₆ (algebraMap F E) O _).mp
    (DerivationsRegularForms.valuation_integral_mul_dx_mul_div_dx_lt_one Q (h := ⟨_, hF (g / dx k M s)⟩) (w := ⟨_, hF s⟩) h3 h1 ht0 hs)
  have e1 : algebraMap F E (dx C F ⟨_, hF s⟩) = φ (dx k M s) * D (φ (algebraMap (RatFunc k) M RatFunc.X)) /
      D (ι (algebraMap (RatFunc C) R RatFunc.X)) := by
    rw [eq_div_iff hX, ← c2 s]
    exact (c1 ⟨_, hF s⟩).symm
  have e2 : algebraMap F E (dx C F (algebraMap R F t)) = ι (dx C R t) :=
    mul_right_cancel₀ hX ((c1 (algebraMap R F t)).symm.trans (c3 t))
  rw [map_div₀, map_mul, map_mul, e1, e2] at h4
  convert h4 using 2
  change _ = φ (g / dx k M s) * _ * ι t / _
  have h5 : φ (dx k M s) ≠ 0 := (map_ne_zero φ).mpr h2
  rw [map_div₀, map_div₀]
  field_simp

end
end AbsoluteGrothendieck.TowerFormsPoints.KY
