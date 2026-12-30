import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.LatticePairingSymmetric

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)

def TwistedPullback (m n : ℕ) (B : T.M) (f : T.M → Ω) : T.M → Ω :=
  fun X => T.χx (-(m • (n • B))) X * f (m • X + B)

def EigenCommonFactor (m n : ℕ) (A t X : T.M) : Ω :=
  T.cx (m • t) ^ n * T.χx (m • t) (n • (m • X)) * T.χx (m • t) A

theorem thetaMultiplier_ne_zero (y : T.M) : T.cx y ≠ 0 := by
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.cx; split_ifs
  · exact Units.ne_zero _
  · exact one_ne_zero

theorem eigenCommonFactor_ne_zero (m n : ℕ) (A t X : T.M) : EigenCommonFactor T m n A t X ≠ 0 := by
  unfold EigenCommonFactor
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (thetaMultiplier_ne_zero T _)) (latticePairing_ne_zero T _ _))
    (latticePairing_ne_zero T _ _)

end

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ} (T : ThetaVarietyData K Ω)

theorem twistedPullback_mem_sections (hPp : MultiplicationByIntegerProperty) (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (n m : ℕ) (A B : T.M) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hA : T.IsFixedOverSubfield L A) (hB : T.IsFixedOverSubfield L B) (hmn : m • (n • B) ∈ T.Λ) (f : T.M → Ω)
    (hf : f ∈ T.Sec L n A) : TwistedPullback T m n B f ∈ T.Sec L (m ^ 2 * n) (m • A) := by
  have hS := (hS0c p K k Ω hp hU h T hT L hL).1
  have h1 := (hS n A B f hn hA hB hf).1
  have hAB : T.IsFixedOverSubfield L (A + n • B) := fun σ hσ => by
    rw [smul_add, hA σ hσ, fixedPoint_nsmul T L B n hB σ hσ]
  have h2 := (hPp p K k Ω hp hU h T hT).2 L n (A + n • B) (fun X => f (X + B)) m hL hn hAB h1 hm
  have hn2 : 2 ≤ m ^ 2 * n := by
    have : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
    nlinarith
  have hAB2 : T.IsFixedOverSubfield L (m • (A + n • B)) := fixedPoint_nsmul T L _ m hAB
  have hy : T.IsFixedOverSubfield L (-(m • (n • B))) := fun σ hσ => by
    rw [smul_neg, fixedPoint_nsmul T L _ m (fixedPoint_nsmul T L B n hB) σ hσ]
  obtain ⟨-, h3, -, -⟩ := hS (m ^ 2 * n) (m • (A + n • B)) 0 (fun X => f (m • X + B)) hn2 hAB2
    (fun σ _ => smul_zero σ) (by simpa using h2)
  have h4 := h3 (-(m • (n • B))) (T.Λ.neg_mem hmn) hy
  have e : m • (A + n • B) + -(m • (n • B)) = m • A := by rw [smul_add]; abel
  rw [e] at h4
  exact h4

theorem twistedPullback_add_eq_eigenvalue_mul (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (n m : ℕ) (A B : T.M) (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield L A)
    (hB : T.IsFixedOverSubfield L B) (hmn : m • (n • B) ∈ T.Λ) (f : T.M → Ω) (hf : f ∈ T.Sec L n A)
    (t : T.M) (ht : m • t ∈ T.Λ) (X : T.M) :
    TwistedPullback T m n B f (X + t) =
      (T.χx (-(m • (n • B))) t * T.χx (m • t) (n • B)) * EigenCommonFactor T m n A t X *
        TwistedPullback T m n B f X := by
  have hS := (hS0c p K k Ω hp hU h T hT L hL).1
  have h4 := (hS n A B f hn hA hB hf).2.2.2 (m • X + B) (m • t) ht
  unfold TwistedPullback EigenCommonFactor
  have e : m • (X + t) + B = m • X + B + m • t := by rw [smul_add]; abel
  rw [e, h4, latticePairing_add_right T (T.Λ.neg_mem hmn), smul_add, latticePairing_add_right T ht,
    latticePairing_add_right T ht]
  ring

theorem eq_zero_of_twistedPullback_eq_zero (hS0c : S0c) (hDv : Dv) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (n m : ℕ) (A B : T.M) (hn : 2 ≤ n) (hpm : ¬ p ∣ m)
    (hA : T.IsFixedOverSubfield L A) (hB : T.IsFixedOverSubfield L B) (f : T.M → Ω) (hf : f ∈ T.Sec L n A)
    (h0 : TwistedPullback T m n B f = 0) : f = 0 := by
  have hS := (hS0c p K k Ω hp hU h T hT L hL).1
  have h4 := (hS n A B f hn hA hB hf).2.2.2
  obtain ⟨hdiv, -, -⟩ := hDv p K k Ω hp hU h T hT m hpm
  funext Z
  obtain ⟨Y, hY⟩ := hdiv (Z - B)
  have hy : Z - B - m • Y ∈ T.Λ := by
    have := T.Λ.neg_mem hY; rwa [neg_sub] at this
  have e : Z = m • Y + B + (Z - B - m • Y) := by abel
  have hz := congrFun h0 Y
  unfold TwistedPullback at hz
  simp only [Pi.zero_apply] at hz
  have hfY : f (m • Y + B) = 0 := (mul_eq_zero.1 hz).resolve_left (latticePairing_ne_zero T _ _)
  rw [e, h4 _ _ hy, hfY, mul_zero]
  rfl

end

end PadicSections.G.Mv
