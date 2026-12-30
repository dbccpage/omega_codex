import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.PointwiseUnfolding
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.Iteration
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def IsUnitaryCharacter₂ {K : Type} [Field K] (ω : Kˣ →* ℂˣ) : Prop := ∀ z : Kˣ, ‖((ω z : ℂˣ) : ℂ)‖ = 1

def InertUnfoldingQuadraticLatticeGrowth : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (j : ℤ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → IsUnitaryCharacter₂ ω →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (ωP : Q.x.Kˣ →* ℂˣ), σ'.Generic → HasExponentsBelowHalf σ' → σ'.IsCentralCharacter ωP →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
      (∀ (a₁ p : Q.x.G (r' + 1)), p.val ∈ V → (∀ i, p.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a₁) →
    ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, SpecialD Q.Dx V W' →
      ∃ L₀ : ℕ, ∀ lv : ℕ → ℕ → ℕ, (∀ L, 2 * L + L₀ ≤ lv L 0 ∧ ∀ i, 2 * lv L i + 2 * L + L₀ ≤ lv L (i + 1)) →
        ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W' s) J ∧
        Tendsto (fun L : ℕ => Q.InertUnfoldedZetaIntegral (m + 1) (r' + 1) (Q.natPhi (m + 1) (r' + 1) (lv L) (Q.TwistedColumnLatticeAverage (m + 1) r' L Φ)) W' s)
          atTop (𝓝 (J / Q.inertProportionalityFactor c j lam ωP s))

def SplitUnfoldingQuadraticLatticeGrowth : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr →
    IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → IsUnitaryCharacter₂ ω →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
      σ₁.IsCentralCharacter ω₁ → σ₂.IsCentralCharacter ω₂ →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
      (∀ (a₁ a₂ p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
        (∀ i, p₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        (∀ i, p₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂) →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, SpecialD Q.D V W₁ → SpecialD Q.D V W₂ →
      ∃ L₀ : ℕ, ∀ lv : ℕ → ℕ → ℕ, (∀ L, 2 * L + L₀ ≤ lv L 0 ∧ ∀ i, 2 * lv L i + 2 * L + L₀ ≤ lv L (i + 1)) → ∀ s : ℂ, M₀ ≤ s.re →
        ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ s) J ∧
          Tendsto (fun L : ℕ => Q.SplitUnfoldedZetaIntegral (m + 1) (r' + 1) (Q.natPhi (m + 1) (r' + 1) (lv L) (Q.latAvg (m + 1) r' L Φ)) W₁ W₂ s)
            atTop (𝓝 (J / Q.splitProportionalityFactor c ω₁ ω₂ s))

def SplitIterationQuadraticLatticeGrowth : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
    ∃ (c : kˣ) (L₀ : ℕ), ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (lev : ℕ), Q.Test ω Φ →
    (∀ (s g₁ g₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ i j, ‖g₁ i j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) i j‖ ≤ (Q.x.q : ℝ) ^ (-(lev : ℤ))) → (∀ i j, ‖g₂ i j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) i j‖ ≤ (Q.x.q : ℝ) ^ (-(lev : ℤ))) →
      Φ (g₁⁻¹ * s * g₂) = Φ s) →
    ∀ lv : ℕ → ℕ, lev + L₀ ≤ lv 0 → (∀ i, 2 * lv i + lev + L₀ ≤ lv (i + 1)) → ∀ g₁ g₂ : Q.x.G (r' + 1),
      Q.OrS (m + 1) (r' + 1) Φ g₁.val g₂.val =
        ((‖algebraMap k Q.x.K c‖ * ‖algebraMap k Q.x.K (G.c.σ c)‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) ^ (((m + 1 : ℂ) - (r' + 1) - 1) / 2) *
        ∫ b : QL.Tri (r' + 1) → Q.x.K,
          Q.SplitPartialOrbitalIntegral (m + 1) (r' + 1) (Q.natPhi (m + 1) (r' + 1) lv Φ) (Q.uT b * g₁.val) g₂.val (Q.eLastS (r' + 1)) *
            conj (Q.splitUnipotentCharacter b) ∂Measure.pi fun _ => Q.splitQuotientMeasure

def SplitUnfoldingUnitary : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
    ∃ (c : Fin 3 → kˣ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → IsUnitaryCharacter₂ ω →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
      σ₁.IsCentralCharacter ω₁ → σ₂.IsCentralCharacter ω₂ →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, ∀ s : ℂ, M₀ ≤ s.re →
      ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ s) J ∧
        Integrable (fun z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) =>
          Q.SplitOrbitalZetaIntegral (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) W₁ W₂ s * (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ)) ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)) ∧
        J = Q.splitProportionalityFactor c ω₁ ω₂ s * ∫ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K),
          Q.SplitOrbitalZetaIntegral (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) W₁ W₂ s * (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))

def SplitFubiniUnitary : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QS G), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
  ∃ M₀ : ℝ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → IsUnitaryCharacter₂ ω →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, ∀ (L : ℕ) (s : ℂ), M₀ ≤ s.re →
      Q.SplitOrbitalZetaIntegral (m + 1) (r' + 1) (Q.latAvg (m + 1) r' L Φ) W₁ W₂ s =
        ∫ z in {z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) | ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ L ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ L}, Q.SplitOrbitalZetaIntegral (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) W₁ W₂ s * (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))

def SplitAbsConvergenceUnitary : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QS G), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
  ∃ M₀ : ℝ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → IsUnitaryCharacter₂ ω →
    ∀ (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
    ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, ∀ s : ℂ, M₀ ≤ s.re →
      (∫⁻ z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K), ∑' μ₁ : Fin (r' + 1) → ℤ, ∑' μ₂ : Fin (r' + 1) → ℤ,
        ∫⁻ k₁ : RamanujanSelberg.KO Q.x.v (r' + 1), ∫⁻ k₂ : RamanujanSelberg.KO Q.x.v (r' + 1),
          (‖∏ i : Fin (r' + 1), ((Q.x.q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₁ i) * ∏ i : Fin (r' + 1), ((Q.x.q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₂ i)‖₊ : ENNReal) *
          (∫⁻ p, (‖Q.SplitOrbitalIntegrand (m + 1) (r' + 1)
            (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) z.2) Φ) (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val) p‖₊ : ENNReal)
            ∂Q.SplitOrbitalMeasure (m + 1) (r' + 1)) *
          (‖LocalCorrespondence.ev W₁ (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val)‖₊ : ENNReal) * (‖LocalCorrespondence.ev W₂ (diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val)‖₊ : ENNReal) *
          ENNReal.ofReal ((‖(diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val).det‖ * ‖(diagonal (fun i => (Q.D.ϖ ^ μ₂ i).val) * k₂.1.val).det‖) ^ (s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2))
          ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1)
        ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) < ⊤

def InertLocalIdentityUnitary (G : Glob F k) (m r' : ℕ) : Prop :=
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (j : ℤ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : Fam Q m Φ), Q.Test ω Φ → IsUniformInertFamily E → IsUnitaryCharacter₂ ω →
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

def SplitLocalIdentityUnitary (G : Glob F k) (m r' : ℕ) : Prop :=
  ∀ (Q : QS G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ), Q.Test ω Φ → IsUniformSplitFamily E → IsUnitaryCharacter₂ ω →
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

def SplitAbsConvergenceOfGaugeBound : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], WGaugeUSt → SplitAbsConvergenceUnitary (F := F) (k := k)
def SplitFubiniOfAbsConvergence : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitAbsConvergenceUnitary (F := F) (k := k) → SplitFubiniUnitary (F := F) (k := k)
def SplitUnfoldingOfAbsConvergence : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitAbsConvergenceUnitary (F := F) (k := k) → SplitPointwiseUnfolding (F := F) (k := k) → SplitUnfoldingUnitary (F := F) (k := k)
def SplitUnfoldingQuadraticGrowthOfParts : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitIterationQuadraticLatticeGrowth (F := F) (k := k) → SplitUnfoldingUnitary (F := F) (k := k) → SplitFubiniUnitary (F := F) (k := k) →
  SplitUnfoldingQuadraticLatticeGrowth (F := F) (k := k)
def LocalIdentitiesUnitaryOfParts : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertUnfoldingQuadraticLatticeGrowth (F := F) (k := k) → InertFoldingCoprime (F := F) (k := k) → InertMeanIdentityLatticeLevels (F := F) (k := k) →
  SplitUnfoldingQuadraticLatticeGrowth (F := F) (k := k) → SplitFoldingCoprime (F := F) (k := k) → SplitMeanIdentityLatticeLevels (F := F) (k := k) →
  TestAvgISt (F := F) (k := k) → TestAvgSSt (F := F) (k := k) →
  ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 → InertLocalIdentityUnitary G m r' ∧ SplitLocalIdentityUnitary G m r'
end ArtinGalois.EllipticWhittakerLocal
