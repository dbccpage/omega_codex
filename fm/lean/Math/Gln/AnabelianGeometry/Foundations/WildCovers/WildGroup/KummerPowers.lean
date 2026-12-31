import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.CurveLevelWeak
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.WeakScalarAction
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLogarithm.Series
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLogarithm.Equality
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLogarithm.Bound
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLogarithm.NormOfNaturals


open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

def KummerTrivialProductIsPowerScaled {q : ℕ} [Fact q.Prime] {P M : Type} [Group P] [CommGroup M] {d : ℕ} (N N0 : ℕ)
    (κ : Fin d → P →* M) (b : Fin d → ℂ_[q]) (Em : Subfield ℂ_[q]) : Prop :=
  ∀ n : Fin d → ℤ, (∀ σ, CharacterPowerProduct κ n σ = 1) → ∃ β ∈ Em, β ^ N = ∏ i, b i ^ ((N0 : ℤ) * n i)

def PrincipalUnitsPowStable : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (a : ℂ_[q]) (N : ℕ), ‖a - 1‖ < 1 → ‖a ^ N - 1‖ < 1

def IndependenceStableUnderNatMul : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (d : ℕ) (x : Fin d → ℂ_[q]) (N0 : ℕ), 0 < N0 →
    ∀ I : Finset (Fin d), LinearIndependent ℚ_[q] (fun i : I => x i) →
      LinearIndependent ℚ_[q] (fun i : I => (N0 : ℂ_[q]) * x i)

def WildCurveConditionsKummerPowers (p q h d : ℕ) [Fact p.Prime] [Fact q.Prime] (g : S5Geo2 q h d)
    (zt : Fin d → ℂ_[q]) (ℓ : ℕ)
    (e : Fin h → ℤ_[q]) : Prop :=
  ∃ c0 N0 : ℕ, 0 < N0 ∧ ∀ M₁ : ℕ, ∃ m : ℕ, M₁ ≤ m ∧ ∃ (k : Type) (_ : Field k) (_ : NumberField k)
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
        KummerTrivialProductIsPowerScaled (q ^ m) N0 κ b (g.E e m) ∧
        ReciprocityAtZeros (q ^ m) g.M0 b (fun i => g.a e i (zt i)) (g.K2 e) (g.E e m) ∧
        KummerClassOfPowerAnnihilated (q ^ m) _ (g.ps ℓ) r K2μ (g.E e m) ∧ PrincipalUnitCohomologyBound (q ^ m) c0 (g.K2 e) K2μ ∧
        1 ≤ m0 ∧ m0 ≤ m ∧ Dt ^ (q ^ m) = 1 ∧ (∀ γ, Dt * ρ γ = ρ γ * Dt) ∧
        IsPrimitiveRoot ζ (q ^ m) ∧
        DeckEigenspaceLevelDimension q m m0 d Dt ζ ∧ DeckEigenspaceReduction ρ q m m0 Dt ζ P d κ ∧ WildGroupTrivialOnLowLevels ρ q m m0 Dt ζ P ∧
        WildGroupKummerCharacters ρ χ q m P d κ ∧ HasPrimitiveScalarElement ρ q m Dt ζ



theorem padicLog_pow_of_additive {q : ℕ} [Fact q.Prime] (hPP : PrincipalUnitsPowStable) {Lg : ℂ_[q] → ℂ_[q]}
    (hadd : ∀ a b : ℂ_[q], ‖a - 1‖ < 1 → ‖b - 1‖ < 1 → Lg (a * b) = Lg a + Lg b)
    (a : ℂ_[q]) (ha : ‖a - 1‖ < 1) : ∀ N : ℕ, Lg (a ^ N) = (N : ℂ_[q]) * Lg a := by
  have h1 : Lg 1 = 0 := by
    have h2 := hadd 1 1 (by simp) (by simp)
    rw [mul_one] at h2
    calc Lg 1 = (Lg 1 + Lg 1) - Lg 1 := by ring
      _ = 0 := by rw [← h2]; ring
  intro N
  induction N with
  | zero => simp [h1]
  | succ N ih =>
    rw [pow_succ, hadd _ _ (hPP q a N ha) ha, ih]
    push_cast
    ring

theorem wildData_of_wildCurveConditionsKummerPowers (hPP : PrincipalUnitsPowStable) (hIS : IndependenceStableUnderNatMul)
    (p q h d : ℕ) [Fact p.Prime] [Fact q.Prime] (g : S5Geo2 q h d)
    (zt : Fin d → ℂ_[q]) (ℓ : ℕ) (e : Fin h → ℤ_[q]) (x : Fin d → ℂ_[q]) (hd : 4 ≤ d)
    (hx : ∀ I : Finset (Fin d), I.card = 4 → LinearIndependent ℚ_[q] (fun i : I => x i))
    (hqp : q ≠ p) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : (p : ZMod q) = -1)
    (hM0 : 0 < g.M0) (hψn : ∀ z, ‖g.ps ℓ z‖ = ‖z‖) (hψK : ∀ z ∈ g.K2 e, g.ps ℓ z ∈ g.K2 e)
    (hK2 : ∃ π ∈ g.K2 e, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ y ∈ g.K2 e, y ≠ 0 → ∃ k : ℤ, ‖y‖ = ‖π‖ ^ k)
    (apply_eq_root_pow_mul : KummerPrincipalUnitLogarithmOnDisc g) (hzt : ∀ i, ‖zt i‖ ≤ g.ρ ∧ zt i ∈ g.K2 e)
    (hxf : ∀ i, x i = ∑ s ∈ Finset.range ((KroneckerSquareCharpoly (g.A ℓ)).natDegree + 1),
      PadicIntToPadicComplex₇ ((KroneckerSquareCharpoly (g.A ℓ)).coeff s) * (g.ps ℓ ^ s) (PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g.u i) (zt i)))
    (hCF : WildCurveConditionsKummerPowers p q h d g zt ℓ e) :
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
  obtain ⟨Lg, hLg, hadd⟩ := padicLogConvergesAdditive_holds q
  obtain ⟨c3, hc3⟩ := padicLogBoundedOnDiscreteSubfield_holds q Lg (g.K2 e) hLg hK2
  obtain ⟨v, hv⟩ := natNormIsPrimeInvPower_holds q g.M0 hM0
  have hLP : IsBoundedEquivariantLog Lg (g.ps ℓ) (g.K2 e) c3 := ⟨hadd, isometryCommutesWithPadicLog_holds q (g.ps ℓ) Lg hψn hLg, hc3⟩
  obtain ⟨c0, N0, hN0, hCF'⟩ := hCF
  set la : Fin d → ℂ_[q] := fun i => PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g.u i) (zt i) with hla
  have hLa : ∀ i, Lg (g.a e i (zt i) ^ N0) = (g.M0 : ℂ_[q]) * ((N0 : ℂ_[q]) * la i) := by
    intro i
    have hk := apply_eq_root_pow_mul e i (zt i) (hzt i).1 (hzt i).2
    rw [padicLog_pow_of_additive hPP hadd _ hk.2.1 N0, hk.2.2 Lg hLg]
    simp only [hla]
    unfold PadicIntVectorToPadicComplex
    ring
  have hxf' : ∀ i, (N0 : ℂ_[q]) * x i = ∑ s : Fin ((KroneckerSquareCharpoly (g.A ℓ)).natDegree + 1),
      PadicIntToPadicComplex₇ ((KroneckerSquareCharpoly (g.A ℓ)).coeff s) * (g.ps ℓ ^ (s : ℕ)) ((N0 : ℂ_[q]) * la i) := by
    intro i
    rw [hxf i, Finset.sum_range (fun s => PadicIntToPadicComplex₇ ((KroneckerSquareCharpoly (g.A ℓ)).coeff s) *
      (g.ps ℓ ^ s) (la i)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_natCast]
    ring
  have hx' : ∀ I : Finset (Fin d), I.card = 4 →
      LinearIndependent ℚ_[q] (fun i : I => (N0 : ℂ_[q]) * x i) :=
    fun I hI => hIS q d x N0 hN0 I (hx I hI)
  obtain ⟨M₂, hM₂⟩ := conclusionOfPrimitiveScalarLog_holds p q d (fun i => (N0 : ℂ_[q]) * x i) hd hx' hqp hp2 g.M0 v _ c0 c3
    (g.K2 e) (g.ps ℓ) (fun s => (KroneckerSquareCharpoly (g.A ℓ)).coeff s) Lg (fun i => g.a e i (zt i) ^ N0)
    (fun i => (N0 : ℂ_[q]) * la i) hv hψn hψK hLP hLa hxf'
  intro M₁
  obtain ⟨m, hm, k, _, _, FYk, FY, _, _, _, _, _, act, δ, pts, hY, hT⟩ := hCF' (max M₁ M₂)
  refine ⟨m, le_trans (le_max_left _ _) hm, k, inferInstance, inferInstance, FYk, FY,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, act, δ, pts, hY, ?_⟩
  intro gY φ ρ Dt χ hTa
  obtain ⟨m0, ζ, P, κ, b, K2μ, r, h1, h2, hr, hcuspsGenInertia, hRec, hPsi, hH1, hm0, hm0m, hDt1, hDt2,
    hζ, hE, hRed, hLow, hG, hS⟩ := hT gY φ ρ Dt χ hTa
  have htrivialProdPower : KummerTrivialProductIsPower (q ^ m) κ (fun i => b i ^ N0) (g.E e m) := by
    intro n hn
    obtain ⟨β, hβ, hβN⟩ := hcuspsGenInertia n hn
    refine ⟨β, hβ, ?_⟩
    rw [hβN]
    refine Finset.prod_congr rfl fun i _ => ?_
    show b i ^ ((N0 : ℤ) * n i) = (b i ^ N0) ^ n i
    rw [_root_.zpow_mul, zpow_natCast]
  have hRec' : ReciprocityAtZeros (q ^ m) g.M0 (fun i => b i ^ N0) (fun i => g.a e i (zt i) ^ N0)
      (g.K2 e) (g.E e m) := by
    intro i
    obtain ⟨hb, haK, ha1, β, hβ, hβe⟩ := hRec i
    refine ⟨pow_ne_zero _ hb, pow_mem haK _, hPP q _ N0 ha1, β ^ N0, pow_mem hβ _, ?_⟩
    rw [← pow_mul, mul_comm N0 g.M0, pow_mul, hβe, mul_pow, ← pow_mul, ← pow_mul, mul_comm N0]
  obtain ⟨w, hw⟩ := hM₂ m (le_trans (le_max_right _ _) hm) gY k ρ χ m0 Dt ζ P κ
    (fun i => b i ^ N0) K2μ (g.E e m) r h1 h2 hr htrivialProdPower hRec' hPsi hH1 hq2 hm0 hm0m hpq hDt1 hDt2
    hζ hE hRed hLow hG (primitiveScalarLogOfScalar_holds p gY k ρ q m Dt ζ hp2 hS)
  exact ⟨m0, ζ, P, κ, w, hw⟩

end Y
end PadicSections
