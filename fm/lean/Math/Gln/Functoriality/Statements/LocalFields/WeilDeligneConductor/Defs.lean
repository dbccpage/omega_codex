import Gln.Functoriality.Statements.Statements.LocalLanglands.Conductors
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.Statements.LocalFields.ArtinConductor.Defs
import Gln.Functoriality.Statements.PadicGroups.NewVector.Defs
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
noncomputable section
namespace WeilDeligneDictionary
variable {x : LF} {n : ℕ}
structure Glue (M : LocalFieldModel x) (N : Fld) (L : IntermediateField x.K x.Kb) : Prop where
  lev : EpsilonArtinConductor.Lev M.pt N
  fd : FiniteDimensional x.K L
  gal : IsGalois x.K L
  fix : ∀ w : x.W, (∀ u ∈ L, w.1.1 u = u) ↔ (M.θ w : CharactersWithLocalConditions.G) ∈ Gal N
  mem : ∀ z : N, M.ι z ∈ L
  dense : ∀ u ∈ L, closureAbs x u ≤ 1 → ∀ δ : ℝ, 0 < δ → ∃ z : 𝓞 N, closureAbs x (u - M.ι ((z : N) : Qb)) < δ
def GaloisExtensionModelsExist : Prop := ∀ (x : LF) (L : IntermediateField x.K x.Kb), FiniteDimensional x.K L → IsGalois x.K L → ∃ M N, Glue M N L
def Rst {L : IntermediateField x.K x.Kb} (σ : L ≃ₐ[x.K] L) (w : x.W) : Prop := ∀ z : L, (σ z : x.Kb) = w.1.1 z
def RamificationGroupCompatibility : Prop := ∀ (x : LF) (M : LocalFieldModel x) N L, Glue M N L → (∀ w, ∃ σ : L ≃ₐ[x.K] L, Rst σ w) ∧
  (∀ σ ∈ ramGroup L 0, ∃ w, deg w = 0 ∧ Rst σ w) ∧ (∀ i, ramGroup L i ⊆ ramGroup L 0) ∧
  ∀ i w (σ : L ≃ₐ[x.K] L), deg w = 0 → Rst σ w → (σ ∈ ramGroup L i ↔ EpsilonArtinConductor.InRam N M.pt.P i (M.θ w))
def ramSum (V : WD x n) (L : IntermediateField x.K x.Kb) : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (ramGroup L i) : ℚ) / Nat.card (ramGroup L 0) * (n - Module.finrank ℂ (ramFix V L i))
def ArtinConductorSumComparison : Prop := ∀ (x : LF) (M : LocalFieldModel x) N L n (V : WD x n), Glue M N L → Through V L → EpsilonArtinConductor.Fac M.pt N (M.ch V.tr) ∧
  EpsilonArtinConductor.artin M.pt N (M.ch V.tr) = (ramSum V L : ℂ) ∧ 0 ≤ ramSum V L ∧ (ramSum V L = 0 ↔ V.inv = ⊤)
def InertiaThroughFiniteExtension : Prop := ∀ (x : LF) n (V : WD x n), ∃ L, Through V L
def EpsilonAdditiveCharacterChange : Prop := ∀ (p : WeilDeligneTheory.Pt) ψ n θ (a : ℤ), WeilDeligneTheory.GoodPsi p ψ → WeilDeligneTheory.IsCh p.k p.P n θ →
  EpsilonArtinConductor.HasEpsilonExponent₅ p θ ((a : ℝ) + n * (WeilDeligneTheory.nPsi p (WeilDeligneTheory.psi p) : ℝ)) → ∃ c : ℂ, c ≠ 0 ∧ ∀ s : ℂ,
    WeilDeligneTheory.deligneEpsilon p ψ (WeilDeligneTheory.sd p ψ) (θ * WeilDeligneTheory.nrm p.k p.P s) = c * (p.q : ℂ) ^ (-((a + n * WeilDeligneTheory.nPsi p ψ) * s))
def InertiaInvariantsDeterminant : Prop := ∀ (x : LF) n (V : WD x n) Φ, deg Φ = -1 → Module.finrank ℂ V.inertiaInvariantsKerMonodromy ≤ Module.finrank ℂ V.inv ∧
  (V.inv = ⊤ → Module.finrank ℂ V.inertiaInvariantsKerMonodromy = Module.finrank ℂ V.inv → V.N = 0) ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ s : ℂ,
    detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inv / detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inertiaInvariantsKerMonodromy =
      c * (x.q : ℂ) ^ (-((Module.finrank ℂ V.inv - Module.finrank ℂ V.inertiaInvariantsKerMonodromy : ℂ) * s))
def AdditiveCharacterLevelComparison : Prop := ∀ (x : LF) (M : LocalFieldModel x) (ψ : AddChar x.K Circle), Continuous ψ → ψ ≠ 1 →
  IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → ψ a = 1} (level ψ) ∧ level ψ = WeilDeligneTheory.nPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c ψ)
def CondFun : Prop := (∀ (x : LF) n (V : WD x n), (cond V = 0 ↔ V.Unr)) ∧ ∀ a ε r, IsLocalLanglandsData a ε r → ∀ x (D : Ms x) n (V : WD x n) Φ,
  deg Φ = -1 → IsCond V (cond V) ∧ V.eps ε Φ D.ψ (1 / 2) ≠ 0 ∧
    ∀ s, V.eps ε Φ D.ψ s = V.eps ε Φ D.ψ (1 / 2) * (x.q : ℂ) ^ ((cond V + n * level D.ψ) * (1 / 2 - s))
def NewOne : Prop := ∀ (p : WeilDeligneTheory.Pt) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 1) p.v)) (ψ : AddChar p.K Circle) P Pd (c : ℂ) (a : ℕ), ρ.Good → Continuous ψ → SymplecticTransfer.Unram p.v ψ →
  c ≠ 0 → AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ (LocalCoefficients.chr p 1) ψ P Pd (fun s => c * LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs p.v s ^ (a : ℤ)) →
  ∀ (l : ℕ) y, y ≠ 0 → ((∀ g ∈ GenericNewVector.KOne p.v 1 l, ρ.π g y = y) ↔ a ≤ l)
end WeilDeligneDictionary
