import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DefectlessStatements

noncomputable section

universe u

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

def RiemannRochReductionInclusion : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (D : HDiv E F), (∀ V ∈ D.support, V.deg = 1) →
    ∀ f ∈ LSp D, f ∈ G.A → G.red f ∈ LSp (G.redDiv2 h D)

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem exists_red_eq_of_mem_reductionSpan (G : GoodRed E O F Fb) (L : Submodule E F) {x : Fb}
    (hx : x ∈ ReductionSpan G L) : ∃ f ∈ L, f ∈ G.A ∧ G.red f = x := by
  unfold ReductionSpan at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, ⟨hfL, hfA⟩, rfl⟩ := hy
    exact ⟨f, hfL, hfA, rfl⟩
  | zero =>
    refine ⟨0, L.zero_mem, G.A.zero_mem, ?_⟩
    rw [Defs_red_mem G G.A.zero_mem]
    exact G.res.map_zero
  | add y z _ _ hy hz =>
    obtain ⟨f, hfL, hfA, rfl⟩ := hy
    obtain ⟨g, hgL, hgA, rfl⟩ := hz
    refine ⟨f + g, L.add_mem hfL hgL, add_mem hfA hgA, ?_⟩
    rw [Defs_red_mem G (add_mem hfA hgA), Defs_red_mem G hfA, Defs_red_mem G hgA,
      ← G.res.map_add]
    rfl
  | smul c y _ hy =>
    obtain ⟨f, hfL, hfA, rfl⟩ := hy
    obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective c
    have hcA : algebraMap E F (c' : E) ∈ G.A := (G.int_iff _).2 c'.2
    have hm : algebraMap E F (c' : E) * f ∈ G.A := mul_mem hcA hfA
    refine ⟨(c' : E) • f, L.smul_mem _ hfL, ?_, ?_⟩
    · rw [Algebra.smul_def]; exact hm
    · have e1 : (c' : E) • f = algebraMap E F (c' : E) * f := Algebra.smul_def _ _
      rw [e1, Defs_red_mem G hm, Defs_red_mem G hfA, Algebra.smul_def]
      have e2 : (⟨algebraMap E F (c' : E) * f, hm⟩ : G.A) =
          ⟨algebraMap E F (c' : E), hcA⟩ * ⟨f, hfA⟩ := rfl
      rw [e2, G.res.map_mul, G.res_const (c' : E) c'.2]

theorem riemannRochSpaceReduction_of_dim_of_inclusion (hDim : RCore0_DimRed.{0}) (hModuleSystemIntoStatement : RiemannRochReductionInclusion.{0}) : RiemannRochSpaceReductionEqualChar.{0} := by
  intro E _ O F _ _ Fb _ _ hC hP G hN h D hD
  refine ⟨hModuleSystemIntoStatement E O F Fb hC hP G hN h D hD, fun hfr fb hfb => ?_⟩
  have hfinL : FiniteDimensional E (LSp D) := (G.genus_F.1 D).1
  have hfinLb : FiniteDimensional (IsLocalRing.ResidueField O) (LSp (G.redDiv2 h D)) :=
    (G.isGenus_reduction.1 _).1
  have hle : ReductionSpan G (LSp D) ≤ LSp (G.redDiv2 h D) := by
    unfold ReductionSpan
    rw [Submodule.span_le]
    rintro _ ⟨f, ⟨hfL, hfA⟩, rfl⟩
    exact hModuleSystemIntoStatement E O F Fb hC hP G hN h D hD f hfL hfA
  have hr : Module.finrank (IsLocalRing.ResidueField O) (ReductionSpan G (LSp D)) =
      Module.finrank E (LSp D) := hDim E O F Fb hC.1 G hN (LSp D) hfinL
  have heq : ReductionSpan G (LSp D) = LSp (G.redDiv2 h D) :=
    Submodule.eq_of_le_of_finrank_eq hle (hr.trans hfr)
  exact exists_red_eq_of_mem_reductionSpan G (LSp D) (heq ▸ hfb)

end K
end G
end PadicSections
