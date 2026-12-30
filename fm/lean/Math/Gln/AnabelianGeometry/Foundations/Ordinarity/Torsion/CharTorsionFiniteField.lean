import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.CharTorsion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremFiniteField

namespace PadicSections
namespace O

open PadicSections.B

def Pic0CharTorsionFiniteAlgebraic : Prop :=
  ∀ (q : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k F → {x : PicardZero k F | q • x = 0}.Finite

def Pic0TorsFiniteCharAlgebraic : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], PadicSections.V.IsAlgebraicOverFiniteField k →
    IsFunField k F → ∀ p : ℕ, p.Prime → CharP k p → Finite (Pic0Tors k F p)

theorem pic0_char_torsion_finite_algebraic_of_dlog (hB : PadicSections.V.CurveBasicProperties.{0}) (hH0 : PadicSections.V.HolomorphicFormsDimFiniteClosure₂)
    (hDH : ∀ q, DlogHolomorphic.{0} q) (hDI : ∀ q, DlogIndependent.{0} q) : Pic0CharTorsionFiniteAlgebraic := by
  intro q k F _ _ _ _ _ hq hk hF
  obtain ⟨⟨g, hg⟩, -⟩ := hB k F hF
  obtain ⟨hfd, -⟩ := hH0 k F hk hF g hg
  apply finite_torsion_of_independent_card_le q (Module.finrank k (BoundedPoleForms k F 0)) hq
  intro s x hx hind
  choose D hD using fun i => QuotientAddGroup.mk_surjective (x i)
  have hqD : ∀ i, ∃ f : F, f ≠ 0 ∧ IsDivOf k F f (q • ((D i : DegreeZeroDivisors k F) : HDiv k F)) := by
    intro i
    have h0 := hx i
    rw [← hD i, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul] at h0
    exact h0
  choose f hf0 hfD using hqD
  have hli := hDI q k F hq hF s f (fun i => (D i : HDiv k F)) (fun i => ⟨hf0 i, hfD i⟩) ?_
  · have hmem : ∀ i, dlog (k := k) (f i) ∈ BoundedPoleForms k F 0 := fun i =>
      hDH q k F hq hF (f i) (D i) (hf0 i) (hfD i)
    let v : Fin s → BoundedPoleForms k F 0 := fun i => ⟨dlog (k := k) (f i), hmem i⟩
    have hv : LinearIndependent k v := LinearIndependent.of_comp (BoundedPoleForms k F 0).subtype hli
    simpa using hv.fintype_card_le_finrank
  · intro n hn
    apply hind n
    have h1 : (∑ i, n i • D i : DegreeZeroDivisors k F) ∈ (Prin k F).addSubgroupOf (DegreeZeroDivisors k F) := by
      rw [AddSubgroup.mem_addSubgroupOf]
      simpa using hn
    rw [← QuotientAddGroup.eq_zero_iff] at h1
    simpa [hD] using h1

theorem pic0TorsFiniteCharAlgebraic_of_dlogIndependent (hB : PadicSections.V.CurveBasicProperties.{0}) (hH0 : PadicSections.V.HolomorphicFormsDimFiniteClosure₂)
    (hDH : ∀ q, DlogHolomorphic.{0} q) (hDI : ∀ q, DlogIndependent.{0} q) : Pic0TorsFiniteCharAlgebraic := by
  intro k F _ _ _ _ hk hF p hp hc
  exact Set.finite_coe_iff.mpr (pic0_char_torsion_finite_algebraic_of_dlog hB hH0 hDH hDI p k F hp hk hF)

theorem pic0_char_torsion_finite_algebraic_of_cartier (hB : PadicSections.V.CurveBasicProperties.{0}) (hH0 : PadicSections.V.HolomorphicFormsDimFiniteClosure₂)
    (hP : ∀ q, PadicSections.Z.OCaInPlace.{0} q) (hD : ∀ q, PadicSections.Z.ValueZPowUniformizer.{0} q)
    (hF : ∀ q, PadicSections.Z.FrobeniusUniformizerPowersSpan.{0} q) (hS : ∀ q, PadicSections.Z.FormPullbackInjCoprimeDeg.{0} q) :
    Pic0CharTorsionFiniteAlgebraic ∧ Pic0TorsFiniteCharAlgebraic := by
  have hDH : ∀ q, DlogHolomorphic.{0} q := fun q =>
    (PadicSections.Z.cartier_properties_of_hypotheses q (hP q) (hD q) (hF q) (hS q) (existsPrincipalDivisor_of_base q hB)).2.2.2.1
  have hDI : ∀ q, DlogIndependent.{0} q := fun q =>
    (PadicSections.Z.cartier_properties_of_hypotheses q (hP q) (hD q) (hF q) (hS q) (existsPrincipalDivisor_of_base q hB)).2.2.2.2.1
  exact ⟨pic0_char_torsion_finite_algebraic_of_dlog hB hH0 hDH hDI, pic0TorsFiniteCharAlgebraic_of_dlogIndependent hB hH0 hDH hDI⟩

end O
end PadicSections
