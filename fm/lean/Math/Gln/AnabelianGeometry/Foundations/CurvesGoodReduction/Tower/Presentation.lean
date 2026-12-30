import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.SectionsActionCocycle
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.SurfaceGroup.ProPPresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems

noncomputable section

namespace PadicSections
namespace V

def ConstantExtCoordinateAndGenus : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ g : ℕ, B.IsGenus L FL (g : ℤ) →
    ∃ (_ : Algebra (RatFunc (AlgebraicClosure L)) F)
      (_ : FiniteDimensional (RatFunc (AlgebraicClosure L)) F)
      (_ : IsScalarTower (AlgebraicClosure L) (RatFunc (AlgebraicClosure L)) F),
      AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen (AlgebraicClosure L) F = g

def UnramifiedExtensionGroupProfinite : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime →
    ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : IsTopologicalGroup Γ)
      (_ : CompactSpace Γ) (_ : T2Space Γ) (_ : TotallyDisconnectedSpace Γ)
      (ρ : AbsoluteGrothendieck.ClassGroupPTorsion.GaM F →* Γ) (q : Γ →* TowGrp L F E p),
      AbsoluteGrothendieck.CurveGroupType.IsUnramifiedOutsideGroup (k := AlgebraicClosure L) ∅ ρ ∧ Continuous q ∧ Function.Surjective q ∧
      ∀ γ : Γ, q γ = 1 ↔ ∀ U : Subgroup Γ, U.Normal → IsOpen (U : Set Γ) →
        (∃ a : ℕ, U.index = p ^ a) → γ ∈ U

def MaximalProPQuotientCriterion : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
    (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [TotallyDisconnectedSpace P] (q : Γ →* P), Continuous q → Function.Surjective q →
    (∀ γ : Γ, q γ = 1 ↔ ∀ U : Subgroup Γ, U.Normal → IsOpen (U : Set Γ) →
      (∃ a : ℕ, U.index = p ^ a) → γ ∈ U) →
    IsProP p P

theorem TowPres_card (L : Type) [Field L] [NumberField L] :
    Cardinal.mk (AlgebraicClosure L) ≤ Cardinal.continuum := by
  have h1 := Algebra.IsAlgebraic.cardinalMk_le_max L (AlgebraicClosure L)
  have h2 : Cardinal.mk L ≤ Cardinal.aleph0 := by
    have h3 := Algebra.IsAlgebraic.cardinalMk_le_max ℚ L
    rw [Cardinal.mkRat, max_self] at h3
    exact h3
  exact h1.trans ((max_le h2 le_rfl).trans Cardinal.aleph0_le_continuum)

theorem TowPres_int {L FL F E : Type} [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E] (hT : TowHyp L FL F E)
    (p : ℕ) : Algebra.IsIntegral F (TowerField₂ L F E p) := by
  have : Algebra.IsAlgebraic F E := hT.alg
  infer_instance

theorem TowPres_main (hC : ConstantExtCoordinateAndGenus) (hG : UnramifiedExtensionGroupProfinite) (hP : MaximalProPQuotientCriterion) :
    TowerGroupProPSurfacePresentation := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hT p hp g hg
  obtain ⟨_, _, _, hgen⟩ := hC L FL F E hT g hg
  obtain ⟨Γ, _, _, _, _, _, _, ρ, q, hρ, hqc, hqs, hqk⟩ := hG L FL F E hT p hp
  have := TowPres_int hT p
  have hProP : IsProP p (TowGrp L F E p) := hP p hp Γ (TowGrp L F E p) q hqc hqs hqk
  obtain ⟨α, β, x, -, hpre, -⟩ := AbsoluteGrothendieck.CurveGroupType.curveGroup_typeTheorem_holds (AlgebraicClosure L) F Γ 0 Fin.elim0 ∅ ρ
    (TowPres_card L) ⟨fun i => i.elim0, fun V => by simp⟩ hρ
  have hx : x = Fin.elim0 := funext fun i => i.elim0
  subst hx
  subst hgen
  exact ⟨_, ProPQuotientPresentation.main p hp _ Γ α β hpre _ q hProP hqc hqs hqk⟩

end V
end PadicSections
