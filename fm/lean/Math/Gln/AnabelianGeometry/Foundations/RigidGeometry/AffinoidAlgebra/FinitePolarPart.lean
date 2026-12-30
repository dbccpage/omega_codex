import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.UnitNonvanishing
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_ex_eq_of_finite_polar_part {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K]
    {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity M τ C) (k'' : FinitePadicSubfield l) (y : K) (hy : y ∈ C.A)
    (hk : ∀ j n, C.co y j n ∈ k''.1) (N : ℕ) (hN : ∀ j n, n < -(N : ℤ) → C.co y j n = 0) :
    ∃ a : F, X.ex a = y := by
  have halg : ∀ c ∈ k''.1, ∃ ω : Ω, b.j ω = c := by
    intro c hc
    haveI : FiniteDimensional ℚ_[l] k''.1 := k''.2
    have h1 : IsAlgebraic ℚ_[l] (⟨c, hc⟩ : k''.1) := Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic ℚ_[l] c := IntermediateField.isAlgebraic_iff.1 h1
    exact RingHom.mem_range.1 ((b.ok.2.2.2 c).2 h2)
  choose ω hω using fun p : PolarIndex r => halg (po (C.co y) p) (hk _ _)
  obtain ⟨ω0, hω0⟩ := halg (C.co y 0 0) (hk 0 0)
  set S : Finset (PolarIndex r) := Finset.univ ×ˢ Finset.range N with hS
  have hS0 : ∀ p ∉ S, po (C.co y) p = 0 := by
    intro p hp
    have : N ≤ p.2 := by
      by_contra h
      exact hp (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by omega)⟩)
    exact hN p.1 _ (by omega)
  refine ⟨algebraMap Ω F ω0 + ∑ p ∈ S, algebraMap Ω F (ω p) * X.fn p, ?_⟩
  apply laurent_ext_of_co_eq C.toLr
  funext j n
  have hι : C.ι = (IntegerSubring₃ k).subtype := X.pl.2.1
  have hft := (C.ft y).1.1 hy j n
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional (PolarIndex r))
    (f := fun p => po (C.co y) p * C.ι (D.a p j n)) (s := S) (fun p hp => by rw [hS0 p hp, zero_mul])
  have e := hft.unique hs
  simp only [map_add, map_sum, map_mul, X.xp.1]
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  have ec : C.toLr.co (C.c (b.j ω0)) j n = if n = 0 then C.co y 0 0 else 0 := by
    rw [C.cs, hω0]
  rw [ec]
  have ep : ∀ p ∈ S, C.toLr.co (C.c (b.j (ω p)) * X.ex (X.fn p)) j n = po (C.co y) p * C.ι (D.a p j n) := by
    intro p _
    rw [co_const_mul C.toLr, hω p, X.xp.2.1 p, hι]
    rfl
  rw [Finset.sum_congr rfl ep, ← e]
  ring
end PadicSections.G.LocalCurveModels
