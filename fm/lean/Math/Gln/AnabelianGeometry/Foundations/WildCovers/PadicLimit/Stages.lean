import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLimit.Conclusion


namespace PadicSections
namespace Y

open B

def PadicLimitHypotheses (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (FYk FY : Type) [Field FYk] [Field FY]
    [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY) : Prop :=
  NumberFieldCoverData p k FYk FY act δ q m pts ∧ Gp.NoDefect ∧
  (∃ U : Subgroup (AbsGaloisGroup k), IsOpen (U : Set (AbsGaloisGroup k)) ∧
    ∀ γ ∈ U, (∀ z : AlgebraicClosure k, ‖jp (γ z)‖ = ‖jp z‖) →
      ∀ f : FY, f ∈ Gp.A ↔ (act γ).σ f ∈ Gp.A) ∧
  (∀ f : FY, f ∈ Gp.A ↔ δ.σ f ∈ Gp.A) ∧ IsNonHyperelliptic (AlgebraicClosure k) FY ∧
  τ'.σ = δ.σ ^ (q ^ (m - 1)) ∧ (∀ Q : HPlace (AlgebraicClosure k) FY, HPlace.push τ' Q ≠ Q) ∧
  (∀ (Q : HPlace (AlgebraicClosure k) FY)
    (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp),
      Gp.RedAt Q W → ¬ Gp.RedAt (HPlace.push τ' Q) W)

def ClassDivisibilityAlongSubsequence (p : ℕ) (k : Type) [Field k] (FY : Type) [Field FY] [Algebra (AlgebraicClosure k) FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q : ℕ)
    (y : ℕ → HPlace (AlgebraicClosure k) FY) (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (φ : ℕ → ℕ) :
    Prop :=
  ∀ a : ℕ, ∃ i₀, ∀ i, i₀ ≤ i →
    ∃ b : PicardZero (AlgebraicClosure k) FY,
      (∀ γ : AbsGaloisGroup k, (∀ x ∈ Pic0Tors (AlgebraicClosure k) FY p,
          PicardZero.push placeDegreeAutInvariant_holds (act γ) x = x) →
        PicardZero.push placeDegreeAutInvariant_holds (act γ) b = b) ∧
      ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY, (D : HDiv (AlgebraicClosure k) FY) =
          Finsupp.single (HPlace.push τ' (y (φ i))) 1 - Finsupp.single (y (φ i)) 1 →
        p ^ a • b = q • (QuotientAddGroup.mk D : PicardZero (AlgebraicClosure k) FY)

def NonspecialLocalFrame {k : Type} [Field k] {FY : Type} [Field FY] [Algebra (AlgebraicClosure k) FY]
    {p : ℕ} [Fact p.Prime] {jp : AlgebraicClosure k →+* ℂ_[p]} {Fbp : Type} [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp) {g : ℕ}
    (Qs : Fin g → HPlace (AlgebraicClosure k) FY)
    (Qb : Fin g → HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp)
    (ta : Fin g → FY) : Prop :=
  Gp.genus = g ∧ (∀ a, Gp.RedAt (Qs a) (Qb a)) ∧ Function.Injective Qb ∧
    Module.finrank (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp))
      (LSp (K := IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) (F := Fbp)
        (∑ a, Finsupp.single (Qb a) 1)) = 1 ∧
    ∀ a, V.IsFunctionValueAtPlace (Qs a) (ta a) 0 ∧ ta a ∈ Gp.discRing2 (Qb a) ∧ IsUnif (Qb a) (Gp.red (ta a))

def IsDiscDivisorDifference {k : Type} [Field k] {FY : Type} [Field FY] [Algebra (AlgebraicClosure k) FY] {p : ℕ}
    [Fact p.Prime] {jp : AlgebraicClosure k →+* ℂ_[p]} {Fbp : Type} [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp) {g : ℕ}
    (Qs : Fin g → HPlace (AlgebraicClosure k) FY)
    (Qb : Fin g → HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp)
    (ta : Fin g → FY) (x : PicardZero (AlgebraicClosure k) FY) (ε : ℝ) : Prop :=
  ∃ R : Fin g → HPlace (AlgebraicClosure k) FY, (∀ a, Gp.RedAt (R a) (Qb a)) ∧
    (∃ hD : (∑ a, Finsupp.single (R a) (1 : ℤ) - ∑ a, Finsupp.single (Qs a) 1) ∈
        DegreeZeroDivisors (AlgebraicClosure k) FY,
      (QuotientAddGroup.mk ⟨_, hD⟩ : PicardZero (AlgebraicClosure k) FY) = x) ∧
    ∀ a, ∃ c : AlgebraicClosure k, V.IsFunctionValueAtPlace (R a) (ta a) c ∧ ‖jp c‖ ≤ ε

def LocalFrameOffDiscExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (jp : AlgebraicClosure k →+* ℂ_[p]) (Fbp : Type) [Field Fbp]
    [Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp]
    (Gp : V.GoodRed (AlgebraicClosure k) ((PadicComplexInt p).comap jp) FY Fbp)
    (τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY),
    PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' →
    ∀ W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp,
      ∃ (g : ℕ) (Qs : Fin g → HPlace (AlgebraicClosure k) FY)
        (Qb : Fin g → HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp)
        (ta : Fin g → FY), NonspecialLocalFrame Gp Qs Qb ta ∧ (∀ a, Qb a ≠ W) ∧
        ∀ (a : Fin g) (P : HPlace (AlgebraicClosure k) FY), Gp.RedAt P W →
          ¬ Gp.RedAt (HPlace.push τ' P) (Qb a)

def SubsequenceInOneDisc : Prop :=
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
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp) (u : FY)
        (χ : ℕ → ℕ) (T : ℂ_[p]),
        u ∈ Gp.discRing2 W ∧ IsUnif W (Gp.red u) ∧ StrictMono χ ∧
        (∀ i, Gp.RedAt (y (φ (χ i))) W) ∧ ‖T‖ < 1 ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop,
          ∃ c : AlgebraicClosure k, V.IsFunctionValueAtPlace (y (φ (χ i))) u c ∧ ‖jp c - T‖ < ε

def ClassDifferenceMultipleTendsToZero : Prop :=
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
      ∃ N : ℕ, 1 ≤ N ∧ ∀ (g : ℕ) (Qs : Fin g → HPlace (AlgebraicClosure k) FY)
        (Qb : Fin g → HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) Fbp)
        (ta : Fin g → FY), NonspecialLocalFrame Gp Qs Qb ta →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY,
          (D : HDiv (AlgebraicClosure k) FY) =
            N • (Finsupp.single (HPlace.push τ' (y (φ i))) 1 - Finsupp.single (y (φ i)) 1) →
          IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) ε

def LimitParameterAlgebraic : Prop :=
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
      1 ≤ N → NonspecialLocalFrame Gp Qs Qb ta → (∀ a, Qb a ≠ W) →
      (∀ (a : Fin g) (P : HPlace (AlgebraicClosure k) FY), Gp.RedAt P W →
        ¬ Gp.RedAt (HPlace.push τ' P) (Qb a)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY,
        (D : HDiv (AlgebraicClosure k) FY) =
          N • (Finsupp.single (HPlace.push τ' (y (ψ i))) 1 - Finsupp.single (y (ψ i)) 1) →
        IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) ε) →
      ∃ c₀ : AlgebraicClosure k, jp c₀ = T

def DiscPairLimitPlace : Prop :=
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
      (ta : Fin g → FY) (c₀ : AlgebraicClosure k),
      u ∈ Gp.discRing2 W → IsUnif W (Gp.red u) → (∀ i, Gp.RedAt (y (ψ i)) W) → ‖T‖ < 1 →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop,
        ∃ c : AlgebraicClosure k, V.IsFunctionValueAtPlace (y (ψ i)) u c ∧ ‖jp c - T‖ < ε) →
      1 ≤ N → NonspecialLocalFrame Gp Qs Qb ta → (∀ a, Qb a ≠ W) →
      (∀ (a : Fin g) (P : HPlace (AlgebraicClosure k) FY), Gp.RedAt P W →
        ¬ Gp.RedAt (HPlace.push τ' P) (Qb a)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY,
        (D : HDiv (AlgebraicClosure k) FY) =
          N • (Finsupp.single (HPlace.push τ' (y (ψ i))) 1 - Finsupp.single (y (ψ i)) 1) →
        IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) ε) →
      jp c₀ = T →
      ∃ (Q : HPlace (AlgebraicClosure k) FY) (u' : FY),
        u' ∈ Gp.discRing2 W ∧ IsUnif W (Gp.red u') ∧ Gp.RedAt Q W ∧ V.IsFunctionValueAtPlace Q u' 0 ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop,
          ∃ c : AlgebraicClosure k, V.IsFunctionValueAtPlace (y (ψ i)) u' c ∧ ‖jp c‖ < ε) ∧
        N • (Finsupp.single (HPlace.push τ' Q) (1 : ℤ) - Finsupp.single Q 1) ∈
          Prin (AlgebraicClosure k) FY

theorem padicLimitOfPoints_of_noExtension (hSub : SubsequenceInOneDisc) (hFE : LocalFrameOffDiscExists) (hSm : ClassDifferenceMultipleTendsToZero)
    (hNE : LimitParameterAlgebraic) (hN : DiscPairLimitPlace) : PadicLimitOfPoints := by
  intro p _ k _ _ FYk FY _ _ _ _ _ act δ q m pts jp Fbp _ _ Gp h0 hND hU hδ hNH y hy τ' hτ' hfree
    hdisc φ hφ hyp
  have hH : PadicLimitHypotheses p k FYk FY act δ q m pts jp Fbp Gp τ' :=
    ⟨h0, hND, hU, hδ, hNH, hτ', hfree, hdisc⟩
  obtain ⟨W, u, χ, T, hu, huU, hχ, hW, hT, hconv⟩ :=
    hSub p k FYk FY act δ q m pts jp Fbp Gp τ' hH y hy φ hφ
  obtain ⟨g, Qs, Qb, ta, hfr, hW1, hW2⟩ := hFE p k FYk FY act δ q m pts jp Fbp Gp τ' hH W
  obtain ⟨N, hN1, hsmA⟩ := hSm p k FYk FY act δ q m pts jp Fbp Gp τ' hH y hy φ hφ hyp
  have hsm := hsmA g Qs Qb ta hfr
  have hsm' : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY,
      (D : HDiv (AlgebraicClosure k) FY) =
        N • (Finsupp.single (HPlace.push τ' (y ((φ ∘ χ) i))) 1 - Finsupp.single (y ((φ ∘ χ) i)) 1) →
      IsDiscDivisorDifference Gp Qs Qb ta (QuotientAddGroup.mk D) ε :=
    fun ε hε => hχ.tendsto_atTop.eventually (hsm ε hε)
  obtain ⟨c₀, hc₀⟩ := hNE p k FYk FY act δ q m pts jp Fbp Gp τ' hH y hy (φ ∘ χ) (hφ.comp hχ) W u T
    N g Qs Qb ta hu huU hW hT hconv hN1 hfr hW1 hW2 hsm'
  obtain ⟨Q, u', hu', hu'U, hQW, hQ0, hconv', hprin⟩ := hN p k FYk FY act δ q m pts jp Fbp Gp τ' hH
    y hy (φ ∘ χ) (hφ.comp hχ) W u T N g Qs Qb ta c₀ hu huU hW hT hconv hN1 hfr hW1 hW2 hsm' hc₀
  exact ⟨Q, W, u', χ, N, hu', hu'U, hQW, hQ0, hχ, hW, hconv', hN1, hprin⟩

end Y
end PadicSections
