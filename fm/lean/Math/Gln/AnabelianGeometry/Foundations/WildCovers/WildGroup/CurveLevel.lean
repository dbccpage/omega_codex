import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.Main
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.KummerData
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.CoverAndWildPlace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.Statements

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

noncomputable def KroneckerSquareCharpoly {q : ℕ} [Fact q.Prime] {h : ℕ} (A : Matrix (Fin h) (Fin h) ℤ_[q]) :
    Polynomial ℤ_[q] :=
  (Matrix.kroneckerMap (· * ·) A A).charpoly

def WildCurveConditions (p q h d : ℕ) [Fact p.Prime] [Fact q.Prime] (g : S5Geo2 q h d)
    (FZC : Type) [Field FZC] [Algebra ℂ_[q] FZC] (fm : (Fin h → ℤ_[q]) → ℕ → FZC)
    (zpl : (Fin h → ℤ_[q]) → Fin d → HPlace ℂ_[q] FZC) (zt : Fin d → ℂ_[q]) (ℓ : ℕ)
    (e : Fin h → ℤ_[q]) : Prop :=
  ∃ c0 : ℕ, ∀ M₁ : ℕ, ∃ m : ℕ, M₁ ≤ m ∧ ∃ (k : Type) (_ : Field k) (_ : NumberField k)
    (FYk FY : Type) (_ : Field FYk) (_ : Field FY) (_ : Algebra k FYk)
    (_ : Algebra (AlgebraicClosure k) FY) (_ : Algebra FYk FY)
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (pts : ℕ → HPlace k FYk),
    NumberFieldCoverWithPoints p k FYk FY act δ q m pts ∧
    ∀ (gY : ℕ) (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin gY × Bool → ℤ_[p]))
      (ρ : AbsGaloisGroup k →* Matrix (Fin gY × Bool) (Fin gY × Bool) ℤ_[p])
      (Dt : Matrix (Fin gY × Bool) (Fin gY × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ),
      CutTate p gY k FY act δ φ ρ Dt χ →
      ∃ (m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k))
        (κ : Fin d → (P →* (PadicAlgCl p)ˣ)) (b : Fin d → ℂ_[q]) (K2μ : Subfield ℂ_[q])
        (r : Fin ((KroneckerSquareCharpoly (g.A ℓ)).natDegree + 1) → ℤ),
        (∀ i, V.IsFunctionValueAtPlace (zpl e i) (fm e m) (b i)) ∧
        g.K2 e ≤ K2μ ∧ K2μ ≤ g.E e m ∧
        (∀ s, ((r s : ℤ_[q]) - (KroneckerSquareCharpoly (g.A ℓ)).coeff s) ∈ Ideal.span {(q : ℤ_[q]) ^ m}) ∧
        KummerTrivialProductIsPower (q ^ m) κ b (g.E e m) ∧
        ReciprocityAtZeros (q ^ m) g.M0 b (fun i => g.a e i (zt i)) (g.K2 e) (g.E e m) ∧
        KummerClassOfPowerAnnihilated (q ^ m) _ (g.ps ℓ) r K2μ (g.E e m) ∧ PrincipalUnitCohomologyBound (q ^ m) c0 (g.K2 e) K2μ ∧
        1 ≤ m0 ∧ m0 ≤ m ∧ Dt ^ (q ^ m) = 1 ∧ (∀ γ, Dt * ρ γ = ρ γ * Dt) ∧
        IsPrimitiveRoot ζ (q ^ m) ∧
        DeckEigenspaceLevelDimension q m m0 d Dt ζ ∧ DeckEigenspaceReduction ρ q m m0 Dt ζ P d κ ∧ WildGroupTrivialOnLowLevels ρ q m m0 Dt ζ P ∧
        WildGroupKummerCharacters ρ χ q m P d κ ∧ ActsAsScalarOnPrimitivePart ρ χ q m Dt ζ

def PadicLogConvergesAdditive : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], ∃ Lg : ℂ_[q] → ℂ_[q], IsPadicLogOnPrincipalUnits Lg ∧
    ∀ a b : ℂ_[q], ‖a - 1‖ < 1 → ‖b - 1‖ < 1 → Lg (a * b) = Lg a + Lg b

def IsometryCommutesWithPadicLog : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (ψ : ℂ_[q] ≃+* ℂ_[q]) (Lg : ℂ_[q] → ℂ_[q]), (∀ z, ‖ψ z‖ = ‖z‖) →
    IsPadicLogOnPrincipalUnits Lg → ∀ a : ℂ_[q], ‖a - 1‖ < 1 → Lg (ψ a) = ψ (Lg a)

def PadicLogBoundedOnDiscretelyValuedField : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (Lg : ℂ_[q] → ℂ_[q]) (K2 : Subfield ℂ_[q]), IsPadicLogOnPrincipalUnits Lg →
    (∃ π ∈ K2, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ x ∈ K2, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k) →
    ∃ c3 : ℤ, ∀ γ ∈ K2, ‖γ - 1‖ < 1 → ‖Lg γ‖ ≤ (q : ℝ) ^ c3

def NatNormIsPrimeInvPower : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (M : ℕ), 0 < M → ∃ v : ℕ, ‖(M : ℂ_[q])‖ = (q : ℝ) ^ (-(v : ℤ))

theorem wildData_of_wildCurveConditions (hLS : PadicLogConvergesAdditive) (hLE : IsometryCommutesWithPadicLog) (hLB : PadicLogBoundedOnDiscretelyValuedField)
    (hNN : NatNormIsPrimeInvPower) (p q h d : ℕ) [Fact p.Prime] [Fact q.Prime] (g : S5Geo2 q h d)
    (FZC : Type) [Field FZC] [Algebra ℂ_[q] FZC] (fm : (Fin h → ℤ_[q]) → ℕ → FZC)
    (zpl : (Fin h → ℤ_[q]) → Fin d → HPlace ℂ_[q] FZC) (zt : Fin d → ℂ_[q]) (ℓ : ℕ)
    (e : Fin h → ℤ_[q]) (x : Fin d → ℂ_[q]) (hd : 4 ≤ d)
    (hx : ∀ I : Finset (Fin d), I.card = 4 → LinearIndependent ℚ_[q] (fun i : I => x i))
    (hqp : q ≠ p) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : (p : ZMod q) = -1)
    (hM0 : 0 < g.M0) (hψn : ∀ z, ‖g.ps ℓ z‖ = ‖z‖) (hψK : ∀ z ∈ g.K2 e, g.ps ℓ z ∈ g.K2 e)
    (hK2 : ∃ π ∈ g.K2 e, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ y ∈ g.K2 e, y ≠ 0 → ∃ k : ℤ, ‖y‖ = ‖π‖ ^ k)
    (apply_eq_root_pow_mul : KummerPrincipalUnitLogarithmOnDisc g) (hzt : ∀ i, ‖zt i‖ ≤ g.ρ ∧ zt i ∈ g.K2 e)
    (hxf : ∀ i, x i = ∑ s ∈ Finset.range ((KroneckerSquareCharpoly (g.A ℓ)).natDegree + 1),
      PadicIntToPadicComplex₇ ((KroneckerSquareCharpoly (g.A ℓ)).coeff s) * (g.ps ℓ ^ s) (PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g.u i) (zt i)))
    (hCF : WildCurveConditions p q h d g FZC fm zpl zt ℓ e) :
    ∀ M₁ : ℕ, ∃ m : ℕ, M₁ ≤ m ∧ ∃ (k : Type) (_ : Field k) (_ : NumberField k)
      (FYk FY : Type) (_ : Field FYk) (_ : Field FY) (_ : Algebra k FYk)
      (_ : Algebra (AlgebraicClosure k) FY) (_ : Algebra FYk FY)
      (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY)
      (pts : ℕ → HPlace k FYk),
      NumberFieldCoverWithPoints p k FYk FY act δ q m pts ∧
      ∀ (gY : ℕ) (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin gY × Bool → ℤ_[p]))
        (ρ : AbsGaloisGroup k →* Matrix (Fin gY × Bool) (Fin gY × Bool) ℤ_[p])
        (Dt : Matrix (Fin gY × Bool) (Fin gY × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ),
        CutTate p gY k FY act δ φ ρ Dt χ →
        ∃ (m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k))
          (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
          (w : ZMod (q ^ m) → Fin d → (Fin gY × Bool → PadicAlgCl p)),
          WildOut p gY k ρ χ q m m0 Dt ζ P d κ w := by
  obtain ⟨Lg, hLg, hadd⟩ := hLS q
  obtain ⟨c3, hc3⟩ := hLB q Lg (g.K2 e) hLg hK2
  obtain ⟨v, hv⟩ := hNN q g.M0 hM0
  have hLP : IsBoundedEquivariantLog Lg (g.ps ℓ) (g.K2 e) c3 := ⟨hadd, hLE q (g.ps ℓ) Lg hψn hLg, hc3⟩
  have hLa : ∀ i, Lg (g.a e i (zt i)) =
      (g.M0 : ℂ_[q]) * (PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g.u i) (zt i)) :=
    fun i => (apply_eq_root_pow_mul e i (zt i) (hzt i).1 (hzt i).2).2.2 Lg hLg
  have hxf' : ∀ i, x i = ∑ s : Fin ((KroneckerSquareCharpoly (g.A ℓ)).natDegree + 1),
      PadicIntToPadicComplex₇ ((KroneckerSquareCharpoly (g.A ℓ)).coeff s) * (g.ps ℓ ^ (s : ℕ)) (PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g.u i) (zt i)) := by
    intro i
    rw [hxf i, Finset.sum_range (fun s => PadicIntToPadicComplex₇ ((KroneckerSquareCharpoly (g.A ℓ)).coeff s) *
      (g.ps ℓ ^ s) (PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g.u i) (zt i)))]
  obtain ⟨c0, hCF'⟩ := hCF
  obtain ⟨M₂, hM₂⟩ := wildCharacterTheorem_holds p q d x hd hx hqp hp2 g.M0 v _ c0 c3 (g.K2 e) (g.ps ℓ)
    (fun s => (KroneckerSquareCharpoly (g.A ℓ)).coeff s) Lg (fun i => g.a e i (zt i))
    (fun i => PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g.u i) (zt i)) hv hψn hψK hLP hLa hxf'
  intro M₁
  obtain ⟨m, hm, k, _, _, FYk, FY, _, _, _, _, _, act, δ, pts, hY, hT⟩ := hCF' (max M₁ M₂)
  refine ⟨m, le_trans (le_max_left _ _) hm, k, inferInstance, inferInstance, FYk, FY,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, act, δ, pts, hY, ?_⟩
  intro gY φ ρ Dt χ hTa
  obtain ⟨m0, ζ, P, κ, b, K2μ, r, -, h1, h2, hr, hcuspsGenInertia, hRec, hPsi, hH1, hm0, hm0m, hDt1, hDt2,
    hζ, hE, hRed, hLow, hG, hS⟩ := hT gY φ ρ Dt χ hTa
  obtain ⟨w, hw⟩ := hM₂ m (le_trans (le_max_right _ _) hm) gY k ρ χ m0 Dt ζ P κ b K2μ (g.E e m) r
    h1 h2 hr hcuspsGenInertia hRec hPsi hH1 hq2 hm0 hm0m hpq hDt1 hDt2 hζ hE hRed hLow hG hS
  exact ⟨m0, ζ, P, κ, w, hw⟩

end Y
end PadicSections
