import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLimit.Stages


namespace PadicSections
namespace Y

open B

def SmallnessPrimeToP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ y : ℕ → HPlace (AlgebraicClosure k) FY,
      (∀ i (a : FYk), algebraMap FYk FY a ∈ (y i).1 ↔ a ∈ (pts i).1) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ClassDivisibilityAlongSubsequence p k FY act q y τ' φ →
      ∃ N : ℕ, 1 ≤ N ∧ Nat.Coprime N p ∧ ∀ (g : ℕ) (Qs : Fin g → HPlace (AlgebraicClosure k) FY)
        (Qb : Fin g → HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp)
        (ta : Fin g → FY), NonspecialLocalFrame Gp Qs Qb ta →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY,
          (D : HDiv (AlgebraicClosure k) FY) =
            N • (Finsupp.single (HPlace.push τ' (y (φ i))) 1 - Finsupp.single (y (φ i)) 1) →
          IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) ε

def LimitParameterAlgebraicPrimeToP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ y : ℕ → HPlace (AlgebraicClosure k) FY,
      (∀ i (a : FYk), algebraMap FYk FY a ∈ (y i).1 ↔ a ∈ (pts i).1) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (u : FY)
      (T : ℂ_[p]) (N g : ℕ) (Qs : Fin g → HPlace (AlgebraicClosure k) FY)
      (Qb : Fin g → HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp)
      (ta : Fin g → FY),
      u ∈ Gp.discRing2 W → IsUnif W (Gp.red u) → (∀ i, Gp.RedAt (y (ψ i)) W) → ‖T‖ < 1 →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop,
        ∃ c : AlgebraicClosure k, V.IsFunctionValueAtPlace (y (ψ i)) u c ∧ ‖jp c - T‖ < ε) →
      1 ≤ N → Nat.Coprime N p → NonspecialLocalFrame Gp Qs Qb ta → (∀ a, Qb a ≠ W) →
      (∀ (a : Fin g) (P : HPlace (AlgebraicClosure k) FY), Gp.RedAt P W →
        ¬ Gp.RedAt (HPlace.push τ' P) (Qb a)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY,
        (D : HDiv (AlgebraicClosure k) FY) =
          N • (Finsupp.single (HPlace.push τ' (y (ψ i))) 1 - Finsupp.single (y (ψ i)) 1) →
        IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) ε) →
      ∃ c₀ : AlgebraicClosure k, jp c₀ = T

theorem padicLimitOfPoints_of_primeToP (hSub : SubsequenceInOneDisc) (hFE : LocalFrameOffDiscExists) (hSm : SmallnessPrimeToP)
    (hNE : LimitParameterAlgebraicPrimeToP) (hN : DiscPairLimitPlace) : PadicLimitOfPoints := by
  intro p _ k _ _ FYk FY _ _ _ _ _ act δ q m pts jp Fbp _ _ Gp h0 hND hU hδ hNH y hy τ' hτ' hfree
    hdisc φ hφ hyp
  have hH : PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' :=
    ⟨h0, hND, hU, hδ, hNH, hτ', hfree, hdisc⟩
  obtain ⟨W, u, χ, T, hu, huU, hχ, hW, hT, hconv⟩ :=
    hSub p k FYk FY act δ q m pts jp Fbp Gp τ' hH y hy φ hφ
  obtain ⟨g, Qs, Qb, ta, hfr, hW1, hW2⟩ := hFE p k FYk FY act δ q m pts jp Fbp Gp τ' hH W
  obtain ⟨N, hN1, hNp, hsmA⟩ := hSm p k FYk FY act δ q m pts jp Fbp Gp τ' hH y hy φ hφ hyp
  have hsm := hsmA g Qs Qb ta hfr
  have hsm' : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY,
      (D : HDiv (AlgebraicClosure k) FY) =
        N • (Finsupp.single (HPlace.push τ' (y ((φ ∘ χ) i))) 1 - Finsupp.single (y ((φ ∘ χ) i)) 1) →
      IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) ε :=
    fun ε hε => hχ.tendsto_atTop.eventually (hsm ε hε)
  obtain ⟨c₀, hc₀⟩ := hNE p k FYk FY act δ q m pts jp Fbp Gp τ' hH y hy (φ ∘ χ) (hφ.comp hχ) W u T
    N g Qs Qb ta hu huU hW hT hconv hN1 hNp hfr hW1 hW2 hsm'
  obtain ⟨Q, u', hu', hu'U, hQW, hQ0, hconv', hprin⟩ := hN p k FYk FY act δ q m pts jp Fbp Gp τ' hH
    y hy (φ ∘ χ) (hφ.comp hχ) W u T N g Qs Qb ta c₀ hu huU hW hT hconv hN1 hfr hW1 hW2 hsm' hc₀
  exact ⟨Q, W, u', χ, N, hu', hu'U, hQW, hQ0, hχ, hW, hconv', hN1, hprin⟩

end Y
end PadicSections
