import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.DivisibleTorsionStructure

noncomputable section
open Classical

namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def picZeroInclusion (k F : Type) [Field k] [Field F] [Algebra k F] : PicardZero k F →+ Pic k F :=
  QuotientAddGroup.map ((Prin k F).addSubgroupOf (DegreeZeroDivisors k F)) (Prin k F) (DegreeZeroDivisors k F).subtype
    (fun x hx => by simpa [AddSubgroup.mem_addSubgroupOf] using hx)

theorem picZeroInclusion_mk (D : DegreeZeroDivisors k F) :
    picZeroInclusion k F (QuotientAddGroup.mk D) = QuotientAddGroup.mk (D : HDiv k F) := rfl

theorem picZeroInclusion_inj : Function.Injective (picZeroInclusion k F) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [picZeroInclusion_mk, QuotientAddGroup.eq_zero_iff] at hx
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact hx

theorem tors_range (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) [IsAlgClosed k] (hF : IsFunField k F)
    (l : ℕ) (hl0 : l ≠ 0) (x : Pic k F) (r : ℕ) (hx : l ^ r • x = 0) :
    ∃ x0, picZeroInclusion k F x0 = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hx
    have h1 := hDeg k F hF _ hx
    have h2 : degHom k F D = 0 := by
      have h3 : degHom k F (l ^ r • D) = 0 := h1
      rw [map_nsmul, smul_eq_zero] at h3
      exact h3.resolve_left (pow_ne_zero _ hl0)
    exact ⟨QuotientAddGroup.mk ⟨D, h2⟩, rfl⟩

end

theorem picardTorsion_basis_of_divisible_finite (hDiv : PadicSections.V.Pic0DivisibleCharZeroOrAlgOverFinite) (hFin : PadicSections.V.PicTorsionFiniteCharZeroOrAlgOverFinite) (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) : PicardTorsionBasisExists := by
  intro l _ k F _ _ _ _ hSc hF hl0
  have hlne : l ≠ 0 := fun h => hl0 (by simp [h])
  have hrange := tors_range hDeg hF l hlne
  have hdiv : ∀ (x : Pic k F) (r : ℕ), l ^ r • x = 0 → ∃ y, l • y = x := by
    intro x r hx
    obtain ⟨x0, rfl⟩ := hrange x r hx
    obtain ⟨y0, hy0⟩ := hDiv k F hSc hF l (Nat.one_le_iff_ne_zero.2 hlne) hl0 x0
    exact ⟨picZeroInclusion k F y0, by rw [← map_nsmul, hy0]⟩
  have hfin : Finite {x : Pic k F // l • x = 0} := by
    haveI := hFin k F hSc hF l (Nat.one_le_iff_ne_zero.2 hlne) hl0
    have hpre : ∀ x : {x : Pic k F // l • x = 0}, ∃ x0 : PicardZero k F, picZeroInclusion k F x0 = x.1 :=
      fun x => hrange x.1 1 (by simpa using x.2)
    choose f hf using hpre
    have hft : ∀ x, f x ∈ Pic0Tors k F l := by
      intro x
      show l • f x = 0
      apply picZeroInclusion_inj
      rw [map_nsmul, hf, map_zero]; exact x.2
    refine Finite.of_injective (fun x => (⟨f x, hft x⟩ : Pic0Tors k F l)) (fun x x' h => ?_)
    have h2 : f x = f x' := congrArg Subtype.val h
    apply Subtype.ext
    rw [← hf x, ← hf x', h2]
  obtain ⟨w, b, hker, hrng⟩ := exists_padic_hom_onto_primary_torsion (l := l) hfin hdiv
  exact ⟨⟨w, b, hker, hrng⟩⟩

end PadicSections.G.ArtinSchreierPicard
