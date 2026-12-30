import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingCompactSupport
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitSteps
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def InertFoldingCoprime : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (j : ℤ) (C' : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (ωP : Q.x.Kˣ →* ℂˣ), σ'.Generic → HasExponentsBelowHalf σ' → σ'.IsCentralCharacter ωP →
    ∀ pa pb : Polynomial ℂ, GamFlat G Q σ' pa pb → ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹,
      ∃ (A B : Polynomial ℂ) (d : ℕ), B ≠ 0 ∧ IsCoprime A (B * Polynomial.X ^ d) ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re < C →
          Q.InertDualZetaIntegral (m + 1) (r' + 1) (Q.InertWhittakerOfTestFunction Φ) W' s * B.eval ((Q.x.q : ℂ) ^ (-s)) * ((Q.x.q : ℂ) ^ (-s)) ^ d =
            A.eval ((Q.x.q : ℂ) ^ (-s))) ∧
        ∀ s : ℂ, C' < s.re →
          pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * Q.InertUnfoldedZetaIntegral (m + 1) (r' + 1) Φ W' s * B.eval ((Q.x.q : ℂ) ^ (-s)) *
              ((Q.x.q : ℂ) ^ (-s)) ^ d =
            Q.inertProportionalityFactor c j lam ωP s * A.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s)))

def SplitFoldingCoprime : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
    ∃ (c : Fin 3 → kˣ) (C' : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
      σ₁.IsCentralCharacter ω₁ → σ₂.IsCentralCharacter ω₂ →
    ∀ pa pb : Polynomial ℂ, GamFlatS G Q σ₁ σ₂ pa pb → ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ,
      ∃ (A B : Polynomial ℂ) (d : ℕ), B ≠ 0 ∧ IsCoprime A (B * Polynomial.X ^ d) ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re < C →
          Q.SplitDualZetaIntegral₂ (m + 1) (r' + 1) (Q.SplitWhittakerOfTestFunction Φ) W₁ W₂ s * B.eval ((Q.x.q : ℂ) ^ (-s)) * ((Q.x.q : ℂ) ^ (-s)) ^ d =
            A.eval ((Q.x.q : ℂ) ^ (-s))) ∧
        ∀ s : ℂ, C' < s.re →
          pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * Q.SplitUnfoldedZetaIntegral (m + 1) (r' + 1) Φ W₁ W₂ s * B.eval ((Q.x.q : ℂ) ^ (-s)) *
              ((Q.x.q : ℂ) ^ (-s)) ^ d =
            Q.splitProportionalityFactor c ω₁ ω₂ s * A.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s)))

def TestAvgISt : Prop := ∀ (G : Glob F k) (Q : QL G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ),
  Q.Test ω Φ → ∀ (L : ℕ) (lv : ℕ → ℕ), Q.Test ω (Q.natPhi (m + 1) (r' + 1) lv
    (fun s' => ∫ z in {z : Fin (r' + 1) → Q.x.K | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ L},
      (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ) * Φ (Q.act s' (Q.nUp (m + 1) (r' + 1) (r' + 1) z)) ∂Measure.pi fun _ => Q.Dx.dx))
def TestAvgSSt : Prop := ∀ (G : Glob F k) (Q : QS G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ),
  Q.Test ω Φ → ∀ (L : ℕ) (lv : ℕ → ℕ), Q.Test ω (Q.natPhi (m + 1) (r' + 1) lv (Q.latAvg (m + 1) r' L Φ))

def InertLocalIdentityWithLevel (G : Glob F k) (m r' : ℕ) : Prop :=
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (j : ℤ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : Fam Q m Φ), Q.Test ω Φ →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (ωP : Q.x.Kˣ →* ℂˣ), σ'.Generic → HasExponentsBelowHalf σ' → σ'.IsCentralCharacter ωP →
    ∀ pa pb : Polynomial ℂ, GamFlat G Q σ' pa pb →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
      (∀ (a₁ p : Q.x.G (r' + 1)), p.val ∈ V → (∀ i, p.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a₁) →
      (∀ o (g p : Q.x.G (m + 1)), (∃ p' : Q.x.G (r' + 1), p'.val ∈ V ∧ (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧
        p.val = Q.ul (m + 1) p'.val) → E.W o (g * p) = E.W o g ∧ ∀ s, Φ (Q.act s p.val) = Φ s) →
    ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, SpecialD Q.Dx V W' →
      ∃ ha hb : Polynomial ℂ, hb ≠ 0 ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * rankinSelbergGamma Q.Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) *
          hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) ∧
        ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W' s) J ∧
          pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * J * hb.eval ((Q.x.q : ℂ) ^ (-s)) =
            Q.inertProportionalityFactor c j lam ωP s * ha.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s)))

def SplitLocalIdentityWithLevel (G : Glob F k) (m r' : ℕ) : Prop :=
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ), Q.Test ω Φ →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
      σ₁.IsCentralCharacter ω₁ → σ₂.IsCentralCharacter ω₂ →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
      (∀ (a₁ a₂ p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ j, p₁.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
        (∀ j, p₂.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
        Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂) →
    ∀ pa pb : Polynomial ℂ, GamFlatS G Q σ₁ σ₂ pa pb →
      (∀ o (g₁ g₂ : Q.x.G (m + 1)) (p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ i, p₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ i, p₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ h₁ h₂ : Q.x.G (m + 1), h₁.val = upperLeftBlockEmbed (m + 1) p₁.val → h₂.val = upperLeftBlockEmbed (m + 1) p₂.val →
          E.W₁ o (g₁ * h₁) = E.W₁ o g₁ ∧ E.W₂ o (g₂ * h₂) = E.W₂ o g₂ ∧
          ∀ s, Φ (upperLeftBlockEmbed (m + 1) p₁.val⁻¹ * s * upperLeftBlockEmbed (m + 1) p₂.val) = Φ s)) →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, SpecialD Q.D V W₁ → SpecialD Q.D V W₂ →
      ∃ ha hb : Polynomial ℂ, hb ≠ 0 ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * (rankinSelbergGamma Q.D (E.τ₁ o) σ₁ (1 / 2 + s) *
            rankinSelbergGamma Q.Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) * hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) ∧
        ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ s) J ∧
          pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * J * hb.eval ((Q.x.q : ℂ) ^ (-s)) =
            Q.splitProportionalityFactor c ω₁ ω₂ s * ha.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s)))

def TestAvg : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  TestAvgISt (F := F) (k := k) ∧ TestAvgSSt (F := F) (k := k)
def X3c : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  X3foldSt' (F := F) (k := k) → X3contSt (F := F) (k := k) → InertFoldingCoprime (F := F) (k := k)
def LocalIdentityWithLevelAllPlaces : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertRootExchangeUnfolding (F := F) (k := k) → InertFoldingCoprime (F := F) (k := k) → InertGammaMeanFormula (F := F) (k := k) →
  SplitRootExchangeUnfolding (F := F) (k := k) → SplitFoldingCoprime (F := F) (k := k) → SplitGammaMeanFormula (F := F) (k := k) →
  TestAvgISt (F := F) (k := k) → TestAvgSSt (F := F) (k := k) →
  ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 → InertLocalIdentityWithLevel G m r' ∧ SplitLocalIdentityWithLevel G m r'
end ArtinGalois.EllipticWhittakerLocal
