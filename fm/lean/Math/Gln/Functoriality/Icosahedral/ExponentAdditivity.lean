import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.TwistParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactTensorProducts
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.Icosahedral.TotallyComplexTemperedness
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TotallyComplexBase.ExponentTowerAdditivity
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open CyclicBaseChange.InfiniteExponentShift
variable {k : Fld} [NumberField k]
theorem support_weakTensorProduct_eq (h3 : SolubleTowers.N.T3n) (hs : LocalLanglandsCorrespondence.RecS) (S : SupercuspidalCorrespondenceExists) (x : Pt) (tc : SolubleTowers.IsTowerOverCMField x.k) (X Z B : Isob x.k)
    (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z B) :
    SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI x B) = SymmetricPowerDeduction.Loc.sup (SymmetricPowerDeduction.Loc.tenP (LocalLanglandsCorrespondence.parI x X) (LocalLanglandsCorrespondence.parI x Z)) := by
  have e := congrFun (h3 x.k X Z B tc uX uZ W) x.P
  rw [Pi.mul_apply, SolubleTowers.N.ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal B x.max, SolubleTowers.N.ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal X x.max, SolubleTowers.N.ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal Z x.max,
    LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point] at e
  have r := (hs S x).2 (LocalLanglandsCorrespondence.parI x X) (LocalLanglandsCorrespondence.parI x Z)
  have r' := (hs S x).2 (LocalLanglandsCorrespondence.parI x B) (SymmetricPowerDeduction.Loc.tenP (LocalLanglandsCorrespondence.parI x X) (LocalLanglandsCorrespondence.parI x Z))
  exact r'.1.1 (e.trans r.2.1.symm)
theorem exT (h3 : SolubleTowers.N.T3n) (hs : LocalLanglandsCorrespondence.RecS) (S : SupercuspidalCorrespondenceExists) (tc : SolubleTowers.IsTowerOverCMField k) (v : AutomorphicTensorProduct.Pl k) (π ρ : CF k) (B : Isob k)
    (uπ : π.f.Unitary) (uρ : ρ.f.Unitary) (W : IsWeakTensorProduct₂ {π} {ρ} B) (σ : CF k) (hσ : σ ∈ B) (e : ℝ) (he : e ∈ exF v σ) :
    ∃ a ∈ exF v π, ∃ b ∈ exF v ρ, ∃ m : ℤ, e = a + b + m := by
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 he
  have H := LocalCoefficients.wlf.laws (ptV k v)
  have t := support_weakTensorProduct_eq h3 hs S (ptV k v) tc {π} {ρ} B (one_unit uπ) (one_unit uρ) W
  have s1 : LocalLanglandsCorrespondence.parI (ptV k v) {π} = π.f.par (ptV k v) := Multiset.singleton_bind _ _
  have s2 : LocalLanglandsCorrespondence.parI (ptV k v) {ρ} = ρ.f.par (ptV k v) := Multiset.singleton_bind _ _
  rw [H.supTensor, s1, s2] at t
  have e0 := SymmetricPowerDeduction.Loc.sup_bind (l := locOf (ptV k v)) B fun π => π.f.par (ptV k v)
  have m1 : c ∈ SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k v) B) :=
    (show SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k v) B) = _ from e0) ▸ Multiset.mem_bind.2 ⟨σ, hσ, hc⟩
  rw [t] at m1
  obtain ⟨a, ha, m2⟩ := Multiset.mem_bind.1 m1
  obtain ⟨b, hb, m3⟩ := Multiset.mem_bind.1 m2
  obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 m3
  exact ⟨a.2, Multiset.mem_map_of_mem _ ha, b.2, Multiset.mem_map_of_mem _ hb, 0, by simp⟩
theorem exponents_additive_over_towers (S : SupercuspidalCorrespondenceExists) (h3 : SolubleTowers.N.T3n) (hs : LocalLanglandsCorrespondence.RecS) : CyclicBaseChange.E.TotallyComplexBase.ExponentsAdditiveOverCMTowers := fun _ _ tc v =>
  ⟨finiteExponents_ne_zero S v, finiteExponents_eq_unitaryPart_shift S v, fun π ρ B uπ uρ W σ hσ e he => exT h3 hs S tc v π ρ B uπ uρ W σ hσ e he⟩
end CyclicBaseChange.E.TotallyComplexBase.ExponentTowerAdditivity
