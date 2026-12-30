import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalCoefficients (chr)
variable {x : Pt} {n m : ℕ}
def MeromorphicEq (f g : ℂ → ℂ) : Prop := f =ᶠ[codiscrete ℂ] g
def rankinSelbergGammaFactor {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} (ρ : Rp (GLv (Fin n) v)) (ρ' : Rp (GLv (Fin m) v))
    (ψ : AddChar (AdelicSymplecticBasics.Fv K v) Circle) (s : ℂ) : ℂ :=
  let t := Classical.epsilon fun t : Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ) => HasPairLAndEpsilonFactors ρ ρ' ψ t.1 t.2.1 t.2.2
  t.2.2 s * evq v t.1 s / evq v t.2.1 (1 - s)
def gam (a b : Cl x) (ψ : AddChar x.K Circle) : ℂ → ℂ := rankinSelbergGammaFactor a.out.2 b.out.2 ψ
def multisetGammaFactor (S T : Multiset (Cl x)) (ψ : AddChar x.K Circle) (s : ℂ) : ℂ :=
  (S.map fun a => (T.map fun b => gam a b ψ s).prod).prod
abbrev Chr (x : Pt) : Type := x.Kˣ →* ℂˣ
abbrev nu (x : Pt) (z : ℂ) : Chr x := WeilDeligneTheory.E.om x z
def tw (χ : Chr x) (a : Cl x) : Cl x := cl (twC a.out.2 (χ.comp Matrix.GeneralLinearGroup.det))
def ch (χ : Chr x) : Cl x := cl (chr x χ)
def cc (a : Cl x) : Chr x := Classical.epsilon (IsLocalCentralCharacter a.out.2)
def ccM (S : Multiset (Cl x)) : Chr x := (S.map cc).prod
def rk (S : Multiset (Cl x)) : ℕ := (S.map dm).sum
def AllCuspidal (S : Multiset (Cl x)) : Prop := ∀ a ∈ S, Cu a
def PS (S : Multiset (Cl x)) : Prop := ∀ a ∈ S, dm a = 1
def ip (S T : Multiset (Cl x)) : ℕ := (S.map fun a => T.count a).sum
def FF (S T : Multiset (Cl x)) (s : ℂ) : ℕ := ip (S.map (tw (nu x s))) (T.map mirrorClass)
def Mono (x : Pt) (g : ℂ → ℂ) (f : ℤ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ MeromorphicEq g fun s => c * (SymplecticTransfer.qv x.v : ℂ) ^ (-(f * s))
def GammaFactorDependsOnSupports : Prop := ∀ (x : Pt) (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) ψ, 0 < n → 0 < m →
  GoodPsi x ψ → ρ.Good → ρ'.Good → Generic ρ ψ → Generic ρ' ψ →
  (∀ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → ∀ s, rankinSelbergGammaFactor ρ ρ' ψ s = ε s * evq x.v P s / evq x.v Pd (1 - s)) ∧
  gam (cl ρ) (cl ρ') ψ = rankinSelbergGammaFactor ρ ρ' ψ ∧ MeromorphicEq (rankinSelbergGammaFactor ρ ρ' ψ) (multisetGammaFactor (supp (cl ρ)) (supp (cl ρ')) ψ)
def GamOps : Prop := ∀ (x : Pt) ψ (a b : Cl x), GoodPsi x ψ → 0 < dm a → 0 < dm b → IsGenericClass ψ a → IsGenericClass ψ b →
  MeromorphicEq (gam a b ψ) (gam b a ψ) ∧ (∀ χ : Chr x, Continuous χ → MeromorphicEq (gam (tw χ a) b ψ) (gam a (tw χ b) ψ)) ∧
  (∀ z, MeromorphicEq (gam (tw (nu x z) a) b ψ) fun s => gam a b ψ (s + z)) ∧
  MeromorphicOn (gam a b ψ) Set.univ ∧ ∀ s, meromorphicOrderAt (gam a b ψ) s ≠ ⊤
def DivLoc : Prop := ∀ (x : Pt) ψ (S T : Multiset (Cl x)), GoodPsi x ψ → AllCuspidal S → AllCuspidal T →
  (∀ s, meromorphicOrderAt (multisetGammaFactor S T ψ) s = ((FF S T s : ℤ) - (FF S T (s - 1) : ℤ) : ℤ)) ∧
  (∃ B : ℝ, ∀ s, FF S T s ≠ 0 → |s.re| ≤ B) ∧ ((∀ s, FF S T s = 0) → ∃ f, Mono x (multisetGammaFactor S T ψ) f) ∧
  ∃ N, ∀ μ : Chr x, Continuous μ → N ≤ cond x μ → ∀ s, FF (S.map (tw μ)) T s = 0
def LFactorDividesSupportProduct : Prop := ∀ (x : Pt) (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) ψ P Pd ε, 0 < n → 0 < m →
  GoodPsi x ψ → ρ.Good → ρ'.Good → Generic ρ ψ → Generic ρ' ψ → HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → ∀ s,
  (evq x.v P s = 0 → FF (supp (cl ρ)) (supp (cl ρ')) s ≠ 0) ∧
  (evq x.v Pd (1 - s) = 0 → FF (supp (cl ρ)) (supp (cl ρ')) (s - 1) ≠ 0)
def Lvl (ρ : Rp (GLv (Fin n) x.v)) (ψ : AddChar x.K Circle) (k : ℕ) : Prop := ∃ Λ y, WhF ρ ψ Λ ∧ Λ y ≠ 0 ∧
  ∀ g : GLv (Fin n) x.v, (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(k + 1 : ℤ))) → ρ.π g y = y
def LevelBoundedByConductor : Prop := ∀ (x : Pt) ψ (m : ℕ), GoodPsi x ψ → 0 < m → (∀ f : ℤ, ∃ k, ∀ ρ : Rp (GLv (Fin m) x.v), ρ.Good →
  Generic ρ ψ → Mono x (rankinSelbergGammaFactor ρ (chr x 1) ψ) f → Lvl ρ ψ k ∧ Lvl ρ ψ⁻¹ k) ∧
  ∃ f₀ : ℤ, ∀ (ρ : Rp (GLv (Fin m) x.v)) f, ρ.Good → Generic ρ ψ → Mono x (rankinSelbergGammaFactor ρ (chr x 1) ψ) f → f₀ ≤ f
def GammaStabilityUniformLevel : Prop := ∀ (x : Pt) ψ (m k : ℕ), GoodPsi x ψ → 0 < m → ∃ N, ∀ μ : Chr x, Continuous μ → Even (cond x μ) →
  N ≤ cond x μ → ∀ (π π₀ : Rp (GLv (Fin (m + 1)) x.v)) (ρ ρ₀ : Rp (GLv (Fin m) x.v)) ω ω', π.Good → π₀.Good → ρ.Good →
  ρ₀.Good → Lvl π ψ k → Lvl π₀ ψ k → Lvl ρ ψ⁻¹ k → Lvl ρ₀ ψ⁻¹ k → IsLocalCentralCharacter π ω → IsLocalCentralCharacter π₀ ω → IsLocalCentralCharacter ρ ω' → IsLocalCentralCharacter ρ₀ ω' →
  MeromorphicEq (rankinSelbergGammaFactor (twC π (μ.comp Matrix.GeneralLinearGroup.det)) ρ ψ) (rankinSelbergGammaFactor (twC π₀ (μ.comp Matrix.GeneralLinearGroup.det)) ρ₀ ψ)
def UniformPairGammaStability : Prop := ∀ (x : Pt) ψ (S S₀ : Multiset (Cl x)) (M : ℕ) (g : ℂ → ℂ), GoodPsi x ψ → AllCuspidal S → AllCuspidal S₀ →
  rk S = rk S₀ → ccM S = ccM S₀ → ∃ N, ∀ μ : Chr x, Continuous μ → Even (cond x μ) → N ≤ cond x μ →
  ∀ T : Multiset (Cl x), AllCuspidal T → rk T ≤ M → (∃ c z : ℂ, MeromorphicEq (multisetGammaFactor T {ch 1} ψ) fun s => c * g (s + z)) →
  MeromorphicEq (multisetGammaFactor (S.map (tw μ)) T ψ) (multisetGammaFactor (S₀.map (tw μ)) T ψ) ∧ ∀ s, FF (S.map (tw μ)) T s = 0
end BaseChangeAndInduction
