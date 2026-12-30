import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.Defs
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TriangularCharacterEigenvectors
import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.SeparatingRootCounts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WeakTransferTowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries

def InfiniteTypeCharacterPullback : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (m : (F →+* ℂ) → ℤ) (t : (F →+* ℂ) → ℝ) (y : E), y ≠ 0 →
  Hk.ac (fun σ : E →+* ℂ => m (σ.comp (algebraMap F E))) (fun σ : E →+* ℂ => t (σ.comp (algebraMap F E))) y = Hk.ac m t (Algebra.norm F y)
def NormGeneratesPrimePower : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (w : Pl E) (ρ : 𝓞 E) (n : ℕ), w.asIdeal ^ n = Ideal.span {ρ} →
  ∃ ν : 𝓞 F, (ν : F) = Algebra.norm F (ρ : E) ∧ Ideal.span {ν} = (w.under (𝓞 F)).asIdeal ^ (w.asIdeal.inertiaDeg (𝓞 F) * n)
def UnramifiedCharacterLiftsExist : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (V : Finset (Pl F)) (fd : Pl F → ℕ), (∀ u ∈ V, 0 < fd u) →
  ∃ κ : Pl F → ℂ, ComplexPlaces.Fre V fd κ ∧ ∀ N : ℕ, ∃ (μ : Form F) (μ' : Form E), (∀ u, Sat u μ.φ {κ u ^ N}) ∧ ∀ w, Sat w μ'.φ {characterBaseChange E κ w ^ N}
def PlacesOverPrimeDegreesMultiply : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (p : ℕ) (V : Finset (Pl F)) (V' : Finset (Pl E)) fd fd', WhittakerExponentBound.OvP p V fd → WhittakerExponentBound.OvP p V' fd' →
  ∀ w, (w ∈ V' ↔ w.under (𝓞 F) ∈ V) ∧ (w ∈ V' → fd' w = fd (w.under (𝓞 F)) * w.asIdeal.inertiaDeg (𝓞 F))
def TwistedWeakInductionPoleOrder : Prop := ∀ (F E : Type) [Field F] [NumberField F] [TrivialFieldCondition F] [AdeleTopologyProperties F] [Field E] [NumberField E] [TrivialFieldCondition E] [AdeleTopologyProperties E] [Algebra F E] (p : ℕ) (V : Finset (Pl F)) (V' : Finset (Pl E)) fd fd' (c : Pl F → ℂ) (μ : Form F) (μ' : Form E)
  (e : Form E) (Y : RealIsobaricSum F) (o : Pl E → ℂ → ℤ) (o' : Fin Y.r → Pl F → ℂ → ℤ), WhittakerExponentBound.OvP p V fd → WhittakerExponentBound.OvP p V' fd' → (∀ u, c u ≠ 0) → (∀ u, Sat u μ.φ {c u}) → (∀ w, Sat w μ'.φ {characterBaseChange E c w}) → Eigen e → IsWeakInduction e Y →
  (∀ w ∈ V', HasRationalZetaIntegral w e (o w)) → (∀ i, ∀ u ∈ V, HasRationalZetaIntegral u (Y.f i) (o' i u)) →
  ∀ z ≠ 0, ∑ i, ∑ u ∈ V, o' i u (z ^ fd u * (q u ^ Y.x i : ℝ) / c u) = ∑ w ∈ V', o w (z ^ fd' w / characterBaseChange E c w)

end GeneralLinearForms.WeakTransferTowers
