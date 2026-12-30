import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinTrick.EightfoldBlocks

noncomputable section

open Classical

namespace PadicSections.G.ProductProjectionMatrices

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians Matrix PadicSections.G.BlockMatrixPairing PadicSections.G.EightfoldBlockMatrices

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

section hs

variable {p : ℕ} (hHn : AdjointClosedUnderOperations) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
include hHn hp hU

theorem hs_comp {h h' h'' : ℕ} {T T' T'' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h')
    (hT'' : T''.IsThetaVariety p k h'') {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} {w : ThetaQuotientGroup T' →+ ThetaQuotientGroup T''} (hu : u ∈ HomsWithAdjoint k T T')
    (hw : w ∈ HomsWithAdjoint k T' T'') : w.comp u ∈ HomsWithAdjoint k T T'' := by
  obtain ⟨u', hu'⟩ := hu
  obtain ⟨w', hw'⟩ := hw
  exact ⟨u'.comp w', (hHn p K k Ω hp hU h h' h'' T T' T'' hT hT' hT'').2.2.2.1 u u' w w' hu' hw'⟩

theorem hs_inl {h h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') :
    jInl T T' ∈ HomsWithAdjoint k T (T.prod T') :=
  ⟨jFst T T', (hHn p K k Ω hp hU h h' h T T' T hT hT' hT).2.2.2.2.2.1⟩

theorem hs_inr {h h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') :
    jInr T T' ∈ HomsWithAdjoint k T' (T.prod T') :=
  ⟨jSnd T T', (hHn p K k Ω hp hU h h' h T T' T hT hT' hT).2.2.2.2.2.2⟩

theorem hs_fst {h h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h')
    (hP : (T.prod T').IsThetaVariety p k (h + h')) : jFst T T' ∈ HomsWithAdjoint k (T.prod T') T :=
  ⟨jInl T T', (hHn p K k Ω hp hU h (h + h') h T (T.prod T') T hT hP hT).2.1 _ _
    (hHn p K k Ω hp hU h h' h T T' T hT hT' hT).2.2.2.2.2.1⟩

theorem hs_snd {h h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h')
    (hP : (T.prod T').IsThetaVariety p k (h + h')) : jSnd T T' ∈ HomsWithAdjoint k (T.prod T') T' :=
  ⟨jInr T T', (hHn p K k Ω hp hU h' (h + h') h' T' (T.prod T') T' hT' hP hT').2.1 _ _
    (hHn p K k Ω hp hU h h' h T T' T hT hT' hT).2.2.2.2.2.2⟩

end hs

def squareProjection (T : ThetaVarietyData K Ω) (b : Bool) : ThetaQuotientGroup (T.prod T) →+ ThetaQuotientGroup T := cond b (jSnd T T) (jFst T T)
def squareInclusion (T : ThetaVarietyData K Ω) (b : Bool) : ThetaQuotientGroup T →+ ThetaQuotientGroup (T.prod T) := cond b (jInr T T) (jInl T T)

theorem hs_squareProjection {p h : ℕ} (hHn : AdjointClosedUnderOperations) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (hP : (T.prod T).IsThetaVariety p k (h + h)) (b : Bool) : squareProjection T b ∈ HomsWithAdjoint k (T.prod T) T := by
  cases b
  · exact hs_fst hHn hp hU hT hT hP
  · exact hs_snd hHn hp hU hT hT hP

theorem hs_squareInclusion {p h : ℕ} (hHn : AdjointClosedUnderOperations) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (b : Bool) : squareInclusion T b ∈ HomsWithAdjoint k T (T.prod T) := by
  cases b
  · exact hs_inl hHn hp hU hT hT
  · exact hs_inr hHn hp hU hT hT

variable {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n]

theorem hasMatrix_squareProjection (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (b : Bool) :
    Mx (tlP ι ι) ι (squareProjection T b) (sel b : Matrix n (n ⊕ n) ℚ_[l]) := by
  cases b
  · exact hasMatrix_jFst ι ι
  · exact hasMatrix_jSnd ι ι

theorem hasMatrix_squareInclusion (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (b : Bool) :
    Mx ι (tlP ι ι) (squareInclusion T b) (ins b : Matrix (n ⊕ n) n ℚ_[l]) := by
  cases b
  · exact hasMatrix_jInl ι ι
  · exact hasMatrix_jInr ι ι

end PadicSections.G.ProductProjectionMatrices
