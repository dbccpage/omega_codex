import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.CurveLevel

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

def HasPrimitiveScalarLogarithm {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m : ℕ)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p) : Prop :=
  ∃ (h₀ : AbsGaloisGroup k) (A₀ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]), IsFirstOrderLogarithm ρ h₀ A₀ ∧
    ∃ c : ℤ_[p], c ≠ 0 ∧ ∀ u, L9_ext u ∈ PrimitiveEigenspaceSum q m Dt ζ → A₀ *ᵥ u = c • u

def HasPrimitiveScalarElement {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m : ℕ)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p) : Prop :=
  ∃ h : AbsGaloisGroup k, (∃ M, ρ h = 1 + (p : ℤ_[p]) • M) ∧
    ∃ al : PadicAlgCl p, al ≠ 1 ∧ ∀ v ∈ PrimitiveEigenspaceSum q m Dt ζ, PadicAlgClMatrix (ρ h) *ᵥ v = al • v

def PrimitiveScalarLogOfScalar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m : ℕ)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p),
    p ≠ 2 → HasPrimitiveScalarElement ρ q m Dt ζ → HasPrimitiveScalarLogarithm ρ q m Dt ζ

def ConclusionOfPrimitiveScalarLog : Prop :=
  ∀ (p q d : ℕ) [Fact p.Prime] [Fact q.Prime] (x : Fin d → ℂ_[q]), 4 ≤ d →
    (∀ I : Finset (Fin d), I.card = 4 → LinearIndependent ℚ_[q] (fun i : I => x i)) → q ≠ p →
    p ≠ 2 → ∀ (M0 v D c0 : ℕ) (c3 : ℤ) (K2 : Subfield ℂ_[q]) (ψ : ℂ_[q] ≃+* ℂ_[q])
      (rq : Fin D → ℤ_[q]) (Lg : ℂ_[q] → ℂ_[q]) (a la : Fin d → ℂ_[q]),
    ‖(M0 : ℂ_[q])‖ = (q : ℝ) ^ (-(v : ℤ)) → (∀ z, ‖ψ z‖ = ‖z‖) → (∀ z ∈ K2, ψ z ∈ K2) →
    IsBoundedEquivariantLog Lg ψ K2 c3 → (∀ i, Lg (a i) = (M0 : ℂ_[q]) * la i) →
    (∀ i, x i = ∑ s : Fin D, PadicIntToPadicComplex₇ (rq s) * (ψ ^ (s : ℕ)) (la i)) →
    ∃ M₁ : ℕ, ∀ m, M₁ ≤ m → ∀ (g : ℕ) (k : Type) [Field k]
      (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
      (m0 : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p)
      (P : Subgroup (AbsGaloisGroup k)) (κ : Fin d → (P →* (PadicAlgCl p)ˣ)) (b : Fin d → ℂ_[q])
      (K2μ Em : Subfield ℂ_[q]) (r : Fin D → ℤ),
      K2 ≤ K2μ → K2μ ≤ Em → (∀ s, ((r s : ℤ_[q]) - rq s) ∈ Ideal.span {(q : ℤ_[q]) ^ m}) →
      KummerTrivialProductIsPower (q ^ m) κ b Em → ReciprocityAtZeros (q ^ m) M0 b a K2 Em →
      KummerClassOfPowerAnnihilated (q ^ m) D ψ r K2μ Em → PrincipalUnitCohomologyBound (q ^ m) c0 K2 K2μ →
      q ≠ 2 → 1 ≤ m0 → m0 ≤ m → (p : ZMod q) = -1 → Dt ^ (q ^ m) = 1 →
      (∀ γ, Dt * ρ γ = ρ γ * Dt) → IsPrimitiveRoot ζ (q ^ m) →
      DeckEigenspaceLevelDimension q m m0 d Dt ζ → DeckEigenspaceReduction ρ q m m0 Dt ζ P d κ → WildGroupTrivialOnLowLevels ρ q m m0 Dt ζ P →
      WildGroupKummerCharacters ρ χ q m P d κ → HasPrimitiveScalarLogarithm ρ q m Dt ζ →
      ∃ w, WildOut p g k ρ χ q m m0 Dt ζ P d κ w


theorem conclusionOfPrimitiveScalarLog_holds : ConclusionOfPrimitiveScalarLog := by
  intro p q d _ _ x hd hx hqp hp2 M0 v D c0 c3 K2 ψ rq Lg a la hM0 hψn hψK hLg hLa hxf
  obtain ⟨M₁, hM₁⟩ := wildDataFromFourIndependence_holds p q d x ((c0 : ℤ) + c3 + v) hd hx hqp
  refine ⟨M₁, fun m hm g k _ ρ χ m0 Dt ζ P κ b K2μ Em r h1 h2 hr hT hR hP hH hq2 hm0 hm0m hpq
    hDt1 hDt2 hζ hE hRed hLow hG hS => ?_⟩
  obtain ⟨w, hw1, hw2, hw3, hw4, hw5⟩ := deck_eigenspace_lines p g k ρ q m m0 Dt ζ P d κ (Fact.out : q.Prime)
    hm0 hm0m hDt1 hDt2 hζ hE hRed
  obtain ⟨hfin, hcop, hχ, hκ⟩ := hG
  obtain ⟨h₀, A₀, hA, c, hc, hcs⟩ := hS
  have hle := primitiveSubmodule_le_primitiveEigenspaceSum (Fact.out : q.Prime) (le_trans hm0 hm0m) hm0m hw1
  have hL : WildEigenlines p g k ρ χ q m m0 Dt ζ P d κ w :=
    ⟨Fact.out, hq2, hqp, hm0, hm0m, hpq, hDt1, hDt2, hζ, hw1, hw2, hw3, hw4, hw5, hLow, hκ,
      hfin, hcop, hχ, h₀, A₀, hA, c, hc, fun u hu => hcs u (hle hu)⟩
  have hK : CharacterKummerBound q κ x ((m : ℤ) - ((c0 : ℤ) + c3 + v)) :=
    kummerBound_from_reciprocity P (PadicAlgCl p)ˣ q d m M0 v D c0 c3 κ b a la x K2 K2μ Em ψ r rq Lg h1 h2 hψn hψK
      hM0 hT hR hP hH hLg hLa hr hxf
  exact ⟨w, hM₁ m hm g k ρ χ m0 Dt ζ P κ w hL hK⟩

def WildCurveConditionsNoWeilPairing (p q h d : ℕ) [Fact p.Prime] [Fact q.Prime] (g : S5Geo2 q h d)
    (zt : Fin d → ℂ_[q]) (ℓ : ℕ)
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
        g.K2 e ≤ K2μ ∧ K2μ ≤ g.E e m ∧
        (∀ s, ((r s : ℤ_[q]) - (KroneckerSquareCharpoly (g.A ℓ)).coeff s) ∈ Ideal.span {(q : ℤ_[q]) ^ m}) ∧
        KummerTrivialProductIsPower (q ^ m) κ b (g.E e m) ∧
        ReciprocityAtZeros (q ^ m) g.M0 b (fun i => g.a e i (zt i)) (g.K2 e) (g.E e m) ∧
        KummerClassOfPowerAnnihilated (q ^ m) _ (g.ps ℓ) r K2μ (g.E e m) ∧ PrincipalUnitCohomologyBound (q ^ m) c0 (g.K2 e) K2μ ∧
        1 ≤ m0 ∧ m0 ≤ m ∧ Dt ^ (q ^ m) = 1 ∧ (∀ γ, Dt * ρ γ = ρ γ * Dt) ∧
        IsPrimitiveRoot ζ (q ^ m) ∧
        DeckEigenspaceLevelDimension q m m0 d Dt ζ ∧ DeckEigenspaceReduction ρ q m m0 Dt ζ P d κ ∧ WildGroupTrivialOnLowLevels ρ q m m0 Dt ζ P ∧
        WildGroupKummerCharacters ρ χ q m P d κ ∧ HasPrimitiveScalarElement ρ q m Dt ζ


theorem wildData_of_wildCurveConditionsNoWeilPairing (hSS2 : PrimitiveScalarLogOfScalar) (hLS : PadicLogConvergesAdditive) (hLE : IsometryCommutesWithPadicLog) (hLB : PadicLogBoundedOnDiscretelyValuedField)
    (hNN : NatNormIsPrimeInvPower) (p q h d : ℕ) [Fact p.Prime] [Fact q.Prime] (g : S5Geo2 q h d)
    (zt : Fin d → ℂ_[q]) (ℓ : ℕ) (e : Fin h → ℤ_[q]) (x : Fin d → ℂ_[q]) (hd : 4 ≤ d)
    (hx : ∀ I : Finset (Fin d), I.card = 4 → LinearIndependent ℚ_[q] (fun i : I => x i))
    (hqp : q ≠ p) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : (p : ZMod q) = -1)
    (hM0 : 0 < g.M0) (hψn : ∀ z, ‖g.ps ℓ z‖ = ‖z‖) (hψK : ∀ z ∈ g.K2 e, g.ps ℓ z ∈ g.K2 e)
    (hK2 : ∃ π ∈ g.K2 e, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ y ∈ g.K2 e, y ≠ 0 → ∃ k : ℤ, ‖y‖ = ‖π‖ ^ k)
    (apply_eq_root_pow_mul : KummerPrincipalUnitLogarithmOnDisc g) (hzt : ∀ i, ‖zt i‖ ≤ g.ρ ∧ zt i ∈ g.K2 e)
    (hxf : ∀ i, x i = ∑ s ∈ Finset.range ((KroneckerSquareCharpoly (g.A ℓ)).natDegree + 1),
      PadicIntToPadicComplex₇ ((KroneckerSquareCharpoly (g.A ℓ)).coeff s) * (g.ps ℓ ^ s) (PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g.u i) (zt i)))
    (hCF : WildCurveConditionsNoWeilPairing p q h d g zt ℓ e) :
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
  obtain ⟨M₂, hM₂⟩ := conclusionOfPrimitiveScalarLog_holds p q d x hd hx hqp hp2 g.M0 v _ c0 c3 (g.K2 e) (g.ps ℓ)
    (fun s => (KroneckerSquareCharpoly (g.A ℓ)).coeff s) Lg (fun i => g.a e i (zt i))
    (fun i => PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g.u i) (zt i)) hv hψn hψK hLP hLa hxf'
  intro M₁
  obtain ⟨m, hm, k, _, _, FYk, FY, _, _, _, _, _, act, δ, pts, hY, hT⟩ := hCF' (max M₁ M₂)
  refine ⟨m, le_trans (le_max_left _ _) hm, k, inferInstance, inferInstance, FYk, FY,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, act, δ, pts, hY, ?_⟩
  intro gY φ ρ Dt χ hTa
  obtain ⟨m0, ζ, P, κ, b, K2μ, r, h1, h2, hr, hcuspsGenInertia, hRec, hPsi, hH1, hm0, hm0m, hDt1, hDt2,
    hζ, hE, hRed, hLow, hG, hS⟩ := hT gY φ ρ Dt χ hTa
  obtain ⟨w, hw⟩ := hM₂ m (le_trans (le_max_right _ _) hm) gY k ρ χ m0 Dt ζ P κ b K2μ (g.E e m) r
    h1 h2 hr hcuspsGenInertia hRec hPsi hH1 hq2 hm0 hm0m hpq hDt1 hDt2 hζ hE hRed hLow hG (hSS2 p gY k ρ q m Dt ζ hp2 hS)
  exact ⟨m0, ζ, P, κ, w, hw⟩


end Y
end PadicSections
