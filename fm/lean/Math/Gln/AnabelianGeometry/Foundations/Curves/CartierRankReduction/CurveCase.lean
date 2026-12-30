import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.Defs
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Part01
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CartierRankCurveReduction : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ L0 : IntermediateField K Ω, k0 K k Ω ≤ L0 → Algebra.trdeg K L0 < Cardinal.aleph0 →
  ∀ D0 ∈ RationallySpannedDivisors C L0, ∀ e : ℕ, ∃ S : Finset Ω, (0 : Ω) ∉ S ∧ (∀ c ∈ S, ∃ e' : ℕ, c ^ (p ^ e') ∈ L0) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → (∀ c ∈ S, s.w.valuation c = 1) →
      CartierImageRank Δ p e (Finsupp.mapDomain rp D0) = CartierImageRank Δ p e D0

theorem cartierRankGenericReduction_of_curveReduction (hKta : Kta) (hKtb : Ktb) (hJ8L : J8L) (hUn : CurveJacobianStatementA) (h2 : CartierRankClassInvariant)
    (hC3 : CartierRankCurveReduction) : CartierRankGenericReduction := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ h T hT π hπ a D hgen hKc e
  have hL := baseConstantField_closed_of_universal hU
  obtain ⟨D0, hD0, e0, hKv, -⟩ := hKta p K k Ω hp hU C hC h T hT π hπ a
  have hKc0 : HasThetaPullbackDatum C T π a D0 := ⟨e0, hKv⟩
  have hDD : D0 - D ∈ B.Prin Ω C.F := ((hKtb p K k Ω hp hU C hC h T hT π hπ a D0 hKc0).2 D).1 hKc
  have htr : Algebra.trdeg K ↥(k0 K k Ω ⊔ T.fl a) < Cardinal.aleph0 :=
    (PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le _ _).trans_lt (Cardinal.add_lt_aleph0 hL.2
      (lt_of_le_of_lt (hT.o5b a) (Cardinal.natCast_lt_aleph0)))
  obtain ⟨S, h0S, hSr, hS⟩ := hC3 p K k Ω hp hU C hC Δ _ le_sup_left htr D0 hD0 e
  obtain ⟨n, f, hf, hn, hf0, hfu⟩ := hUn p K k Ω hp hU h T hT a hgen S hSr h0S
  refine ⟨n, f, hf, hn, hf0, fun s u rd rp hs hRj hfs => ?_⟩
  have hW0 := hS s u rd rp hs hRj (hfu s hs hfs)
  have hP : Finsupp.mapDomain rp D0 - Finsupp.mapDomain rp D ∈ B.Prin Ω C.F := by
    rw [← Finsupp.mapDomain_sub]
    exact (hJ8L p K k Ω hp hU C hC s u rd rp hs hRj).1 _ hDD
  have hW1 := h2 p K k Ω hp hU C hC Δ e _ _ hP
  have hW2 := h2 p K k Ω hp hU C hC Δ e _ _ hDD
  rw [← hW1, hW0, hW2]

end PadicSections.G.Mv
