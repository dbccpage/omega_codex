import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PassageToCompletion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.CoordinateAndGenus

noncomputable section

namespace PadicSections
namespace V

open B

def ConormKeepsDegreeAndDim : Prop :=
  ∀ (K FK E' FE' : Type) [Field K] [CharZero K] [Field FK] [Field E'] [Field FE'] [Algebra K FK]
    [Algebra E' FE'] (ι : K →+* E') (j : FK →+* FE'), IsFunField K FK → IsFunField E' FE' →
    IsConstExtAlong K FK E' FE' ι j → ∀ D : HDiv K FK, FiniteDimensional K (LSp D) →
    ∃ D' : HDiv E' FE', D'.deg = D.deg ∧ FiniteDimensional E' (LSp D') ∧
      (Module.finrank E' (LSp D') : ℤ) = Module.finrank K (LSp D)

def RiemannInequalityConstExt : Prop :=
  ∀ (K FK E' FE' : Type) [Field K] [CharZero K] [Field FK] [Field E'] [Field FE'] [Algebra K FK]
    [Algebra E' FE'] (ι : K →+* E') (j : FK →+* FE'), IsFunField K FK → IsFunField E' FE' →
    IsConstExtAlong K FK E' FE' ι j → ∀ g : ℤ, IsGenus K FK g → ∀ D' : HDiv E' FE',
      FiniteDimensional E' (LSp D') ∧ D'.deg + 1 - g ≤ (Module.finrank E' (LSp D') : ℤ)

def TowerConstExtIsFunField : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    IsFunField (AlgebraicClosure L) F

theorem TowGen_genus (hC : ConormKeepsDegreeAndDim) (hU : RiemannInequalityConstExt) : ConstExtKeepsGenus := by
  intro K FK E' FE' _ _ _ _ _ _ _ ι j hF hFE hBC g hg
  refine ⟨hU K FK E' FE' ι j hF hFE hBC g hg, ?_⟩
  obtain ⟨D, hD⟩ := hg.2
  obtain ⟨D', h1, -, h3⟩ := hC K FK E' FE' ι j hF hFE hBC D (hg.1 D).1
  refine ⟨D', ?_⟩
  rw [h1, h3]
  exact hD

theorem tower_constantExtension_isBaseChange {L FL F E : Type} [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E] (hH : TowHyp L FL F E) :
    IsConstExtAlong L FL (AlgebraicClosure L) F (algebraMap L (AlgebraicClosure L))
      (algebraMap FL F) := by
  refine ⟨hH.agree, hH.gen, fun s hs => ?_⟩
  let e : Fin s.card ≃ s := s.equivFin.symm
  have h1 := hH.disj s.card (fun i => ((e i : s) : FL)) ((linearIndependent_equiv e).2 hs)
  exact (linearIndependent_equiv e).1 h1

theorem TowGen_ext (hC : ConormKeepsDegreeAndDim) (hU : RiemannInequalityConstExt) (hF : TowerConstExtIsFunField) :
    GenusInvariantUnderConstantExt := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hH g hg
  exact TowGen_genus hC hU L FL (AlgebraicClosure L) F _ _ hH.funField
    (hF L FL F E hH) (tower_constantExtension_isBaseChange hH) g hg

end V
end PadicSections
