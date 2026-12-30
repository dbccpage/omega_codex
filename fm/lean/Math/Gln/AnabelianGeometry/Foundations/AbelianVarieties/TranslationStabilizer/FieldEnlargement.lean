import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField

noncomputable section

open Classical

namespace PadicSections.G.ThetaSectionValuesAtFixedPoints

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem section_value_mem_of_isRationalPoint (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} {A : T.M} {f : T.M → Ω} (hn : 2 ≤ n)
    (hA : T.IsFixedOverSubfield L A) (hf : f ∈ T.Sec L n A) {Z : T.M} (hZ : T.IsFixedOverSubfield L Z) : f Z ∈ L := by
  obtain ⟨B, hB, hBs, hBn⟩ := (hS0a p K k Ω hp hU h T hT L hL).2.2.2 n A {Z} hn hA
  have hZ0 : T.ThetaTranslateProduct B Z ≠ 0 := hBn Z (by simp)
  have r := hf B hB hBs
  have hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ (f Z / T.ThetaTranslateProduct B Z) = f Z / T.ThetaTranslateProduct B Z := by
    intro σ hσ
    have e := (r.1 Z hZ0).2.2 σ hσ
    rw [hZ σ hσ] at e
    exact e.symm
  have : IsAlgClosed Ω := hU.2.2.1
  have hg : f Z / T.ThetaTranslateProduct B Z ∈ L := BaseAlgebraicClosureImage.fixed_mem L hL.1 _ hfix
  have hD : T.ThetaTranslateProduct B Z ∈ L := by
    unfold ThetaVarietyData.ThetaTranslateProduct
    exact prod_mem fun i _ => (hT.o6a L hL _ (fun σ hσ => by rw [smul_add, hZ σ hσ, hB i σ hσ])).1
  have e : f Z = f Z / T.ThetaTranslateProduct B Z * T.ThetaTranslateProduct B Z := by field_simp
  rw [e]
  exact mul_mem hg hD

theorem exists_closed_extension_isRationalPoint (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (t : T.M) :
    ∃ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' ∧ L ≤ L' ∧ T.IsFixedOverSubfield L' t := by
  obtain ⟨L1, hL1, ht⟩ := hT.o5h t
  obtain ⟨L2, hL2, hle, -⟩ := (c0_of p K k Ω hp hU).2.2.1 L L1 hL.2 hL1.2
  exact ⟨L2, hL2, le_sup_left.trans hle,
    fun σ hσ => ht σ (fun c hc => hσ c (le_sup_right.trans hle hc))⟩

end PadicSections.G.ThetaSectionValuesAtFixedPoints
