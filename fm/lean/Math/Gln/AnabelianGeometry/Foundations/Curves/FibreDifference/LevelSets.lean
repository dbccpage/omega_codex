import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Defs
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.NetStatement
import Gln.AnabelianGeometry.Foundations.Curves.Nets.Members

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

variable (k' F') in
def DegreeZeroClasses₂ : AddSubgroup (Pic k' F') := (DegreeZeroDivisors k' F').map (QuotientAddGroup.mk' (Prin k' F'))

def NetTransferHypotheses (p l n : ℕ) (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F)
    (Z B₀ : HDiv k F) (g : F) (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ l.Prime ∧ l ≠ p ∧ (∃ a : ℕ, n = l ^ a) ∧ p < n ∧
  SaCoreField p k F ∧ SaCoreField p k' F' ∧ TIn p l n be mp ∧
  IsDivOf k F y (Z - B₀) ∧ 0 ≤ Z ∧ (∀ V, Z V = 0 ∨ B₀ V = 0) ∧ (∀ V, B₀ V = 0 ∨ B₀ V = 1) ∧
  B₀ ≠ 0 ∧
  (IsReducedEffectiveDivisor₂ W ∧ (∀ V, B₀ V = 0 ∨ W V = 0) ∧ Function.Surjective φ ∧
    LinearIndependent k ![(1 : F), y, g] ∧ InL (B₀ + W) y ∧ InL (B₀ + W) g ∧
    (∀ s, N.Red s ↔ HasReducedMember y g (B₀ + W) s) ∧
    (∀ x s, N.RedX x s ↔ HasReducedResidualMember y g (B₀ + W) (φ x) s) ∧
    (∀ x s, s ≠ 0 → (N.l x s = 0 ↔ ∃ D, IsNetMember y g (B₀ + W) s D ∧ 1 ≤ D (φ x))) ∧
    (∀ x s, (B₀ + W) (φ x) = 0 → (N.l x s = 0 ↔
      (φ x).1.valuation (algebraMap k F (s 0) + algebraMap k F (s 1) * y + algebraMap k F (s 2) * g) < 1)) ∧
    {c : k | ¬ N.Red ![-c, 1, 0]}.Finite)

def NetMapDegreeZero₂ : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
    ∀ s, E3t n mp y g s ∈ DegreeZeroClasses₂ k' F'

def NetMapLocusClosed : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
    ∀ c ∈ DegreeZeroClasses₂ k' F', ∃ T : Set (MvPolynomial (Fin 3) k), ∀ s, N.Red s →
      (ClassHasNoGoodReducedPair p l n (c + E3t n mp y g s) ↔ ∀ h ∈ T, MvPolynomial.eval s h = 0)

def SaE3Stab : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
    {de : Pic k' F' | de ∈ DegreeZeroClasses₂ k' F' ∧ ∀ c ∈ DegreeZeroClasses₂ k' F', ClassHasNoGoodReducedPair p l n c → ClassHasNoGoodReducedPair p l n (c + de)}.Finite

def SaE3Vals : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
    ∃ (q : MvPolynomial (Fin 3) k) (Sg : Set (Pic k' F')), q ≠ 0 ∧ Sg.Finite ∧
      ∀ s, MvPolynomial.eval s q ≠ 0 → E3t n mp y g s ∈ Sg

def SaE3Quot : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetTransferHypotheses p l n be mp y Z B₀ g W N φ →
    ∀ c c' : k, c ≠ c' → N.Red ![-c, 1, 0] → N.Red ![-c', 1, 0] →
      E3t n mp y g ![-c, 1, 0] = E3t n mp y g ![-c', 1, 0] →
      ∃ D : HDiv k F, IsDivOf k F ((y - algebraMap k F c) / (y - algebraMap k F c')) D ∧
        ∃ h : (D, (0 : HDiv k F)) ∈ WGa k F n, mp ⟨_, h⟩ = 0

theorem sa_coreEq_of (p l n : ℕ) (hN1 : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], NetExistsOddChar k F p)
    (hA : NetLevelSubgroupLemma) (h0 : NetMapDegreeZero₂) (hC : NetMapLocusClosed) (hS : SaE3Stab) (hV : SaE3Vals) (hQ : SaE3Quot) :
    FibreDifferenceInKernel p l n := by
  intro k F k' F' _ _ _ _ _ _ be mp hp hp2 hl hlp hn hpn hF hF' hT y Z B₀ hy hZ hZB hB hB0
  have hB' : IsReducedEffectiveDivisor₂ B₀ := ⟨fun V => by rcases hB V with h | h <;> simp [h],
    fun V => by rcases hB V with h | h <;> simp [h]⟩
  obtain ⟨g, W, N, φ, hN⟩ := hN1 k F hF.2.2.2 hF.1 hF.2.1 hp hp2 y Z B₀ hy hZ hZB hB' hB0
  have hI : NetTransferHypotheses p l n be mp y Z B₀ g W N φ :=
    ⟨hp, hp2, hl, hlp, hn, hpn, hF, hF', hT, hy, hZ, hZB, hB, hB0, hN⟩
  haveI : Infinite k := @IsAlgClosed.instInfinite k _ hF.1
  obtain ⟨c, c', hcc, hr, hr', ht⟩ := hA k (Pic k' F') (DegreeZeroClasses₂ k' F') (ClassHasNoGoodReducedPair p l n) (E3t n mp y g) N
    (h0 p l n k F k' F' be mp y Z B₀ g W N φ hI) (hC p l n k F k' F' be mp y Z B₀ g W N φ hI)
    (hS p l n k F k' F' be mp y Z B₀ g W N φ hI) (hV p l n k F k' F' be mp y Z B₀ g W N φ hI)
    hN.2.2.2.2.2.2.2.2.2.2
  exact ⟨c, c', hcc, hQ p l n k F k' F' be mp y Z B₀ g W N φ hI c c' hcc hr hr' ht⟩

end G
end PadicSections

end
