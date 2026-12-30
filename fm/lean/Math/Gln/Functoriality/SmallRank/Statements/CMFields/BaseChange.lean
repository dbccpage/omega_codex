import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NonInvariantTypes
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section
variable {F K : Fld} [NumberField F] [NumberField K]
def IsExactInductionWithConstants (h : F ≤ K) (τ : CF K) (A : Isob F) (c : AutomorphicTensorProduct.Pl F → ℂ) : Prop := τ.f.Unitary ∧ AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h {τ} A ∧ ExactInductionAtSplit h {τ} A ∧
  (∀ v, c v ≠ 0) ∧ (∀ᶠ v in cofinite, c v = 1) ∧ (∀ v, SplitIn h v → c v = 1) ∧
  (∀ v (χ : Chr (ptV F v)), Continuous χ → MeromorphicEq (fun s => ∏ w ∈ ov h v, gam (localComponentClass τ.f w) (ch (cN h w χ)) (ψv w) s)
     fun s => c v * (A.map fun π => gam (localComponentClass π.f v) (ch χ) (ψv v) s).prod) ∧
  ∀ (χ : Hecke F) (x y : ℂ → ℂ) (x' y' : CF F → ℂ → ℂ), UH χ →
    RankinSelbergTheory.Gam τ.f ((Hecke.one K).cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ)) x y →
    (∀ π ∈ A, RankinSelbergTheory.Gam π.f ((Hecke.one F).cusp.tw χ) (x' π) (y' π)) →
    ∀ s, (∏ᶠ v, c v) * x s * (A.map fun π => y' π s).prod = (A.map fun π => x' π s).prod * y s
end
def ForAllExtensions (P : ∀ (F K : Fld) [NumberField F] [NumberField K], F ≤ K → Prop) : Prop :=
  ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), P F K h
def SplitPlacesInExtension : Prop := ForAllExtensions fun F K _ _ h => (∀ v w, w ∈ ov h v ↔ und h w = v) ∧
  (∀ v, SplitIn h v → ∀ w, und h w = v → fd h w = 1 ∧ ∃ e, IsSplitCompletionIso (incl h) v w e) ∧
  (∀ w, SymplecticTransfer.qv w = SymplecticTransfer.qv (und h w) ^ fd h w ∧ ∀ z, cN h w (nu (ptV F (und h w)) z) = nu (ptV K w) z) ∧
  ∀ [IsCMField K] (X : Finset (AutomorphicTensorProduct.Pl F)), ∃ U : Finset (AutomorphicTensorProduct.Pl F), U.Nonempty ∧ Disjoint U X ∧ (∀ v ∈ U, SplitIn h v) ∧
    ∀ w, und h w ∈ U → Split w ∧ und h (cv w) ∈ U
def G1g : Prop := ForAllExtensions fun _ _ _ _ h => ∀ τ A, τ.f.Unitary → AutomorphicTensorProduct.Unit A → IsWeakAutomorphicInduction h {τ} A → ExactInductionAtSplit h {τ} A → ∃ c, IsExactInductionWithConstants h τ A c
def BaseChangeLocalFactors : Prop := ForAllExtensions fun F K _ _ h => ∀ (τ : CF K) (A : Isob F) c (a : CF F), IsExactInductionWithConstants h τ A c → a.f.Unitary →
  ∀ u, SplitIn h u ∨ (a.f.loc u).Sph →
  ∀ (P Pd : ∀ w : AutomorphicTensorProduct.Pl K, Cl (ptV K w) → Polynomial ℂ) (ε : ∀ w : AutomorphicTensorProduct.Pl K, Cl (ptV K w) → ℂ → ℂ)
    (Q Qd : CF F → Polynomial ℂ) (ε' : CF F → ℂ → ℂ),
  (∀ w ∈ ov h u, ∀ d ∈ CyclicBaseChange₃.BaseChangeLocalDatum h a w, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.f.loc w) d.out.2 (ψv w) (P w d) (Pd w d) (ε w d)) →
  (∀ σ ∈ A, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (σ.f.loc u) (a.f.loc u) (ψv u) (Q σ) (Qd σ) (ε' σ)) → ∀ z,
    ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => evq w (P w d) z).prod = (A.map fun σ => evq u (Q σ) z).prod ∧
    ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => evq w (Pd w d) z).prod = (A.map fun σ => evq u (Qd σ) z).prod ∧
    ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => ε w d z).prod = c u ^ a.rk * (A.map fun σ => ε' σ z).prod
def BaseChangeArchimedeanFactor : Prop := ForAllExtensions fun F K _ _ h => ∀ (n : ℕ) (hn : 0 < n) (τ τ₀ : Cusp K (Fin n)) (A A₀ : Isob F) c c₀ (a : CF F) g g₀,
  IsExactInductionWithConstants h (cf τ hn) A c → IsExactInductionWithConstants h (cf τ₀ hn) A₀ c₀ → a.f.Unitary → RankinSelbergTheory.SameInf τ τ₀ → IsIsobaricArchimedeanGamma A {a} g → IsIsobaricArchimedeanGamma A₀ {a} g₀ →
  MeromorphicEq (fun s => (∏ᶠ v, c₀ v) ^ a.rk * g s) fun s => (∏ᶠ v, c v) ^ a.rk * g₀ s
end TotallyRealFunctoriality
