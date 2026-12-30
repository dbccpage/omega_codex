import Gln.Functoriality.SmallRank.Statements.Ramanujan.SymmetricExteriorSquareAsai
open NumberField IsDedekindDomain Filter Complex
open scoped Classical Topology
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
def AsaiPoleAll : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (σ : K ≃ₐ[F] K), Module.finrank F K = 2 → σ ≠ 1 → ∀ (f : Form K) (b : Pl K → Multiset ℂ), (∀ᶠ w in cofinite, Sat w f.φ (b w)) →
  ∀ᶠ S : Finset (Pl F) in atTop, ∃ (L L' : ℂ → ℂ) (x : ℝ), Euler (asaiLocalFactor 1 b) S x L ∧ Euler (asaiLocalFactor (-1) b) S x L' ∧
    (∀ s : ℂ, s.re ≠ 1 → AnalyticAt ℂ L s ∧ AnalyticAt ℂ L' s) ∧
    Share L L' fun t => ∀ᶠ w : Pl K in cofinite, ∀ w' : Pl K,
      (∀ x, x ∈ w'.asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* K) x ∈ w.asIdeal) →
      b w' = (b w).map fun z => (q w : ℂ) ^ (t * I) / z
def SignPole : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ (f χ : Form F) (a : Pl F → Multiset ℂ) (c : Pl F → ℂ), χ.n = 1 →
  (∀ᶠ v in cofinite, Sat v f.φ (a v) ∧ Sat v χ.φ {c v} ∧ ∀ z ∈ a v, ‖z‖ = 1) → ∃ ε : ℤ,
    Tendsto (fun s : ℝ => (∑' v, c v * ((a v).map (· ^ 2)).sum * (q v ^ (-s) : ℝ)) / (Real.log (s - 1)⁻¹ : ℝ)) (𝓝[>] 1) (𝓝 (ε : ℂ)) ∧
    (Odd f.n → ε ≠ -1) ∧ ∀ᶠ S : Finset (Pl F) in atTop, ∃ L L' : ℂ → ℂ, MeromorphicOn L Set.univ ∧ MeromorphicOn L' Set.univ ∧
      Euler (fun v X => inverseEulerFactor (exteriorSquareProducts (a v)) (c v * X)) S 1 L ∧ Euler (fun v X => inverseEulerFactor (sym2 (a v)) (c v * X)) S 1 L' ∧
      meromorphicOrderAt L 1 = (if ε = -1 then -1 else 0 : ℤ) ∧ meromorphicOrderAt L' 1 = (if ε = 1 then -1 else 0 : ℤ)
end CyclicBaseChange
