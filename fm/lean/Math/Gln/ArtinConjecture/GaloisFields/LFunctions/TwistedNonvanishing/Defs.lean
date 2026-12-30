import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.TwistedNonvanishingTowers₂
open DworkFamily.St ArtinGalois.FieldTowers

variable {k : Fld} [NumberField k] [IsCMField k]

def TwistedPartialEulerProduct (Tw : Tower k) (Sig : Finset (RamanujanSelberg.Pl k)) (φd : ArtinGalois.Pair.Dat k) (t : Tw.Dat) (u : ℂ) : ℂ :=
  Complex.exp (∑' p : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ, if p.1.1 ∈ Sig then 0 else
    ArtinGalois.Pair.ps (t p.1) (p.2 + 1) * φd p.1.1 (p.2 + 1) /
      ((p.2 + 1 : ℂ) * ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ ((p.2 + 1 : ℂ) * (1 / 2 + u))))

def ComplexGammaProduct (μ : Multiset ℂ) (u : ℂ) : ℂ :=
  (μ.map fun m => 2 * (2 * Real.pi : ℂ) ^ (-(1 / 2 + u + m)) * Complex.Gamma (1 / 2 + u + m)).prod

structure GoodnessConstants where
  C₀ : ℕ
  d : ℕ
  CM : ℕ → ℝ
  Gs : Finset (Multiset ℂ)
  J₀ : ℕ
  ϑB : ℝ

def Good (Tw : Tower k) (Sig : Finset (RamanujanSelberg.Pl k)) (φd : ArtinGalois.Pair.Dat k) (c : GoodnessConstants) (e : ℕ) (t : Tw.Dat) : Prop :=
  ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ u : ℂ, 1 < u.re → G u = TwistedPartialEulerProduct Tw Sig φd t u) ∧
    (∀ M : ℕ, 1 ≤ M → ∀ u : ℂ, -(M : ℝ) ≤ u.re →
      ‖G u‖ ≤ c.CM M * (Tw.X e * (1 + ‖u‖) ^ Tw.N) ^ (c.C₀ * M)) ∧
    ∃ (Q : ℝ) (μ : Multiset ℂ) (J : ℕ) (α : Fin J → ℂ) (qq : Fin J → ℕ), μ ∈ c.Gs ∧ 0 < Q ∧ J ≤ c.J₀ ∧
      (∀ i, ∃ (p : ℕ) (j : ℕ), p.Prime ∧ 1 ≤ j ∧ qq i = p ^ j ∧
        ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ Sig) ∧ (p : 𝓞 k) ∈ w.asIdeal) ∧
      0 < c.ϑB ∧ (∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-c.ϑB)) ∧
      ∃ θ : ℝ, ∀ y : ℝ, (Complex.exp (-(θ * Complex.I)) * ((Q : ℂ) ^ (y * Complex.I) *
        ComplexGammaProduct μ (y * Complex.I) * (∏ i, (1 - α i * (qq i : ℂ) ^ (-(y * Complex.I)))⁻¹) * G (y * Complex.I))).im = 0

def OftenGood (Sig : Finset (RamanujanSelberg.Pl k)) (φd : ArtinGalois.Pair.Dat k) (C₀ d : ℕ) : Prop :=
  ∀ N₀ : ℕ, ∃ N ≥ N₀, Odd N ∧ ∀ g₀ : ℕ, ∃ Tw : Tower k, Tw.N = N ∧ g₀ ≤ Tw.Gap ∧ ∃ c : GoodnessConstants, c.C₀ = C₀ ∧ c.d = d ∧
    ∃ δ > (0 : ℝ), ∃ x₀ : ℝ, ∀ x ≥ x₀, ∃ e : ℕ, x ≤ e ∧ (e : ℝ) ≤ 2 * x ∧
      δ * (Tw.Floor e).ncard ≤ {t ∈ Tw.Floor e | Good Tw Sig φd c e t}.ncard

structure Twist (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L] (hS : Setting k k' L K) where
  B : RamanujanSelberg.Form K
  sph : ArtinGalois.Aut.Sph B.φ
  Sig : Finset (RamanujanSelberg.Pl k)
  ramB : letI := ArtinGalois.alg (hS.le1.trans hS.le2); ∀ w : RamanujanSelberg.Pl K, (¬ ∃ a, RamanujanSelberg.Sat w B.φ a) → ∀ v : RamanujanSelberg.Pl k,
    w.asIdeal.under (𝓞 k) = v.asIdeal → v ∈ Sig
  ramL : letI := ArtinGalois.alg ((hS.le1.trans hS.le2).trans hS.le3); ∀ P : RamanujanSelberg.Pl L, P.asIdeal.ramificationIdx (𝓞 k) ≠ 1 →
    ∀ v : RamanujanSelberg.Pl k, P.asIdeal.under (𝓞 k) = v.asIdeal → v ∈ Sig
  conj : ∀ v ∈ Sig, ∀ v', UnitaryTraceFormula.IsConjugatePlace v v' → v' ∈ Sig

def Twist.φd {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : Twist k k' L K hS) : ArtinGalois.Pair.Dat k :=
  letI := ArtinGalois.alg (hS.le1.trans hS.le2); ArtinGalois.Pair.ind k (ArtinGalois.Pair.cuspFormDatum T.B)

def Twist.d {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : Twist k k' L K hS) : ℕ :=
  letI := ArtinGalois.alg (hS.le1.trans hS.le2); Module.finrank k K * T.B.n

def GoodOfWeakBaseChange : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower k), BaseField k → T.d < Tw.N →
  ∃ c : GoodnessConstants, c.C₀ = T.d * Module.finrank ℚ k ∧ c.d = T.d ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t ∈ Tw.Floor e,
    WeakBCDat (hS.le1.trans hS.le2) t → (∀ (M : Fld) [NumberField M] (hM : k ≤ M), ALayer k' L M → WeakBCDat hM t) →
      Good Tw T.Sig T.φd c e t

def OftenGoodOfHypothesis : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K), BaseField k → H k k' L K (hS.le1.trans hS.le2) → ∀ T : Twist k k' L K hS,
    OftenGood T.Sig T.φd (T.d * Module.finrank ℚ k) T.d

def SumWeakBaseChangeLemma : Prop := ∀ (k' L K : Fld) [NumberField k'] [NumberField K] [NumberField L] (h1 : k' ≤ K) (h2 : K ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg (h1.trans h2); IsGalois k' L) →
  ∀ τ : RamanujanSelberg.RealIsobaricSum k', ArtinGalois.Pair.IsSum τ → ∀ SK : RamanujanSelberg.RealIsobaricSum K, ArtinGalois.Pair.IsSum SK →
  (letI := ArtinGalois.alg h1; ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum SK) (ArtinGalois.Pair.res K (ArtinGalois.Pair.isobaricSumDatum τ))) →
  (∀ (M : Fld) [NumberField M] (hM : k' ≤ M), ALayer k' L M →
    ∃ SM : RamanujanSelberg.RealIsobaricSum M, ArtinGalois.Pair.IsSum SM ∧
      letI := ArtinGalois.alg hM; ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum SM) (ArtinGalois.Pair.res M (ArtinGalois.Pair.isobaricSumDatum τ))) →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (u : RamanujanSelberg.Pl k') (m : ℕ) (V : LocalCorrespondence.WD (LocalCorrespondence.lf u) m),
    (letI := ArtinGalois.alg (h1.trans h2); ∀ P : RamanujanSelberg.Pl L, P.asIdeal.under (𝓞 k') = u.asIdeal →
      P.asIdeal.ramificationIdx (𝓞 k') = 1) →
    ArtinGalois.Aut.IsobaricHasFiniteParameter r u τ V → (∃ χ : Fin m → LocalCorrespondence.WD (LocalCorrespondence.lf u) 1, LocalCorrespondence.WD.IsSum χ 0 V) →
    letI := ArtinGalois.alg h1; ∀ (u' : RamanujanSelberg.Pl K) (j : LocalCorrespondence.Ext (LocalCorrespondence.lf u) (LocalCorrespondence.lf u')), u'.asIdeal.under (𝓞 k') = u.asIdeal →
      j.Over → ∃ V' : LocalCorrespondence.WD (LocalCorrespondence.lf u') m, LocalCorrespondence.WD.IsRes j V V' ∧ ArtinGalois.Aut.IsobaricHasFiniteParameter r u' SK V'

def GoodEnlarge : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower k) (Sig Sig' : Finset (RamanujanSelberg.Pl k)) (c : GoodnessConstants),
  T.Sig ⊆ Sig → Sig ⊆ Sig' → (∀ v ∈ Sig', ∀ v', UnitaryTraceFormula.IsConjugatePlace v v' → v' ∈ Sig') →
  ∃ c' : GoodnessConstants, c'.C₀ = c.C₀ ∧ c'.d = c.d ∧ ∀ e, ∀ t ∈ Tw.Floor e, Good Tw Sig T.φd c e t → Good Tw Sig' T.φd c' e t
end ArtinGalois.TwistedNonvanishingTowers₂
