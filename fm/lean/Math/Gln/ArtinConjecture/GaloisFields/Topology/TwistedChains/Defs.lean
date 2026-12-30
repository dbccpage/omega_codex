import Gln.ArtinConjecture.GaloisFields.Statements.TwistedChains.TwistedLatticeIndependence
import Gln.ArtinConjecture.GaloisFields.Topology.ChainIndependence.SmallRemainder
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.HadamardGeneralField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedSlabComparison
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

def HomChgTw : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (b : FiniteAdelicGeneralLinear₂ K N), X.Std →
  (∀ u ∈ X.U, ∀ w : RamanujanSelberg.Pl K, cpt w (b⁻¹ * u * b) ∈ RamanujanSelberg.KO w N) →
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (c e : ℝ) (ch ch' : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
    0 < c → c < c₀ → 0 < e → e < c₀ → c < 1 / (2 * N) → e < 1 / (2 * N) →
    IsFundT X b o c ch → (∀ σ ∈ ch.support, SmallT X b σ) →
    X.IsFund o e ch' → (∀ σ ∈ ch'.support, ArtinGalois.SmallTriangulationOrientation.Small X σ) →
    ∃ (c₁ : ℝ) (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
      c₁ < 1 / (2 * N) ∧
      (∀ τ ∈ P.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2) ∧
      (∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.FactorFourRemainder.Small4 X σ ∧
        ∀ i, X.Short c₁ (σ i)) ∧
      ∀ f : (Fin (Fintype.card X.ι) → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
        ∑ σ ∈ ch.support, (ch σ : ℂ) * f σ = ∑ σ ∈ ch'.support, (ch' σ : ℂ) * f σ +
          ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1),
            (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) +
          ∑ σ ∈ R.support, (R σ : ℂ) * f σ

def LatCmp : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (b : FiniteAdelicGeneralLinear₂ K N),
  ∃ m : ℕ, 0 < m ∧ ∀ (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin N → K), Setup.InLat (a * b) v → Setup.InLat a ((m : K) • v)

def SmallTwistedCoverOfRelZero : Prop := HomChgTw → LatCmp → ArtinGalois.TwistedCoverLabelling.TwistedCoverLabelSmallConst

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem twistedNormalizedLength_eq (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (z : X.Z) (hz : z.1 ∈ X.cone) (v : Fin N → K) :
    twistedNormalizedLength X b z v = X.scaleFreeLength z v * Setup.adet b ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) := by
  unfold twistedNormalizedLength Setup.scaleFreeLength Setup.m
  rw [ArtinGaloisProofs.z6quo.adelicDet_mul₄, ← mul_assoc,
    Real.mul_rpow (mul_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hz) (ArtinGaloisProofs.z6quo.adelicDet_pos₃ _)).le (ArtinGaloisProofs.z6quo.adelicDet_pos₃ b).le]
  ring

theorem kap_pos (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) : 0 < Setup.adet b ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) :=
  Real.rpow_pos_of_pos (ArtinGaloisProofs.z6quo.adelicDet_pos₃ b) _

theorem smallT_iff (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) {d : ℕ} (σ : Fin d → X.Z) (hσ : ∀ i, (σ i).1 ∈ X.cone) :
    SmallT X b σ ↔ ArtinGalois.SmallTriangulationOrientation.Small X σ := by
  unfold SmallT ArtinGalois.SmallTriangulationOrientation.Small
  have hk := kap_pos X b
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun v => ?_
  rw [twistedNormalizedLength_eq X b _ (hσ i), twistedNormalizedLength_eq X b _ (hσ j), ← mul_assoc]
  exact mul_le_mul_iff_of_pos_right hk

end ArtinGaloisProofs.TwistedSlabComparison
