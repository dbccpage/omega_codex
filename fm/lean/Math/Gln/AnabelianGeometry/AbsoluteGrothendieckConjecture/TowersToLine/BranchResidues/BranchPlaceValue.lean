import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.PointLimits

namespace AbsoluteGrothendieck.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {A : Arith X}

theorem coe_algebraMap_level (T : Pre0 A) (V : Subgroup X.F) (r : Qb p) :
    ((algebraMap (Qb p) (T.M V) r : T.M V) : T.KK) = algebraMap (Qb p) T.KK r := by
  first
  | rfl
  | exact (IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK r).symm
  | exact (IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK r)

theorem exists_value_at_branch_place (h : In p) (T : Pre A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] {O : Place (Qb p) T.KK} {ν : X.F} (hgen : T.Gen V O ν)
    {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V) {g : T.M V} (hOm : T.IsFormOfHomomorphism V w g) {τ : T.M V} (hτ0 : τ ≠ 0)
    (hτ : O.1.valuation (τ : T.KK) < 1) (Dx : Derivation (Qb p) T.KK T.KK)
    (hDx : ∀ z : T.M V, Dx z = (dx (Qb p) (T.M V) z : T.M V)) :
    ∃ (n : ℕ) (r : Qb p), 0 < n ∧ algebraMap (Qb p) ℂ_[p] r = w ν ∧
      O.1.valuation ((g : T.KK) / Dx τ * τ - algebraMap (Qb p) T.KK (r / n)) < 1 := by
  obtain ⟨b, hb⟩ := exists_place_below₃ h.gal T.toPre0 hV O
  obtain ⟨t, ht⟩ := exists_isUnif_thm b
  obtain ⟨hres, -, hsimple⟩ := value_at_generator_eq_zero_iff_regular₂ h.gal h.om T hV hw hOm hb hgen ht
  have hτb : b.1.valuation τ < 1 := (valuation_lt_one_iff_of_comap_eq₃ T.toPre0 hb τ).mpr hτ
  obtain ⟨n, hn, hv⟩ := residue_simple_pole_eq_order_mul_value b ht hτ0 hτb hsimple
  refine ⟨n, placeResidue b g, hn, hres, ?_⟩
  have hv' := (valuation_lt_one_iff_of_comap_eq₃ T.toPre0 hb _).mp hv
  have e : ((g * τ / dx (Qb p) (T.M V) τ - algebraMap (Qb p) (T.M V) (placeResidue b g / n) : T.M V) : T.KK) =
      (g : T.KK) / Dx τ * τ - algebraMap (Qb p) T.KK (placeResidue b g / n) := by
    rw [AddSubgroupClass.coe_sub, coe_algebraMap_level, hDx τ]
    have hc : ∀ z : T.M V, (z : T.KK) = algebraMap (T.M V) T.KK z := fun z => rfl
    rw [hc (g * τ / _), map_div₀, map_mul, ← hc, ← hc, ← hc]
    ring
  rwa [e] at hv'

end
end AbsoluteGrothendieck.TowerFormsPoints.S8
