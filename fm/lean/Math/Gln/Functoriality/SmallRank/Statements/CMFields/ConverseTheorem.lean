import Gln.Functoriality.SmallRank.Statements.CMFields.Halving
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (supp)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
section arch
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def IsDiagonalAtInfinity (t : RankinSelbergTheory.ArchimedeanGL₃ K n) : Prop := (∀ w, (t.1 w).val.IsDiag) ∧ ∀ w, (t.2 w).val.IsDiag
def gau (A M : ℕ) (t : RankinSelbergTheory.ArchimedeanGL₃ K (n + 1)) : ℝ :=
  (∏ w, ∏ i : Fin n, ‖(t.1 w).val i.castSucc i.castSucc / (t.1 w).val i.succ i.succ‖ ^ A *
    (1 + ‖(t.1 w).val i.castSucc i.castSucc / (t.1 w).val i.succ i.succ‖) ^ M) *
  ∏ w, ∏ i : Fin n, ‖(t.2 w).val i.castSucc i.castSucc / (t.2 w).val i.succ i.succ‖ ^ A *
    (1 + ‖(t.2 w).val i.castSucc i.castSucc / (t.2 w).val i.succ i.succ‖) ^ M
structure WhittakerFamily (ω : Hecke K) (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ K (n + 1) → ℂ)) : Prop where
  rt : ∀ W ∈ 𝒲, ∀ g, SymplecticTransfer.rt g W ∈ 𝒲
  cont : ∀ W ∈ 𝒲, Continuous W
  wh : ∀ W ∈ 𝒲, ∀ u, IsArchimedeanUnitriangular u → ∀ g, W (u * g) = RankinSelbergTheory.cb true u * W g
  cen : ∀ W ∈ 𝒲, ∀ (z : IdeleGroup₃ K) g, W ((scA (ι := Fin (n + 1)) z).1 * g) = ω.χ (z.1, 1) * W g
  ne : ∃ W ∈ 𝒲, W 1 ≠ 0
  bd : ∀ W ∈ 𝒲, ∃ A : ℕ, ∀ M : ℕ, ∃ (C : ℝ) (B : ℕ), ∀ t g, IsDiagonalAtInfinity t → ‖W (t * g)‖ * gau A M t ≤ C * UnitaryConverseTheorem.hI (K := K) (g, 1) ^ B
def dualWhittakerArchimedean (W : RankinSelbergTheory.ArchimedeanGL₃ K n → ℂ) (g : RankinSelbergTheory.ArchimedeanGL₃ K n) : ℂ := W (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K) * RankinSelbergTheory.iT ((g, 1) : RankinSelbergTheory.G K n)).1
def sgI (K : Type) [Field K] [NumberField K] (n : ℕ) : RankinSelbergTheory.ArchimedeanGL₃ K n := (rationalToAdelicGL₄ K (Fin n) ((-1) ^ n)).1
def Cont (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K n)) (α : ℝ) (W : RankinSelbergTheory.ArchimedeanGL₃ K (n + 1) → ℂ) (w : RankinSelbergTheory.ArchimedeanGL₃ K n → ℂ) (M : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ M {s | α < s.re} ∧ (∀ a b : ℝ, α < a → ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
    ‖M s‖ ≤ C * (1 + |s.im|) ^ N) ∧ ∃ x₁ : ℝ, ∀ s : ℂ, x₁ < s.re →
    Integrable (fun h => W (RankinSelbergTheory.archimedeanEmbedding n.le_succ h) * w h * (RankinSelbergTheory.adI h : ℂ) ^ (s - 1 / 2)) ν ∧
    M s = ∫ h, W (RankinSelbergTheory.archimedeanEmbedding n.le_succ h) * w h * (RankinSelbergTheory.adI h : ℂ) ^ (s - 1 / 2) ∂ν
def ArchFE (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ K (n + 1) → ℂ)) (ρ : Cusp K (Fin n)) (α : ℝ) (g : ℂ → ℂ) : Prop :=
  ∃ w : RankinSelbergTheory.ArchimedeanGL₃ K n → ℂ, Continuous w ∧ w ≠ 0 ∧ RankinSelbergTheory.Fac false ρ w ∧ ∀ ν, RankinSelbergTheory.IsSec ν → ∀ W ∈ 𝒲, ∃ M Md : ℂ → ℂ,
    Cont ν α W w M ∧ Cont ν α (dualWhittakerArchimedean W) (fun h => dualWhittakerArchimedean w (sgI K n * h)) Md ∧
    ∀ s : ℂ, α < s.re → s.re < 1 - α → Md (1 - s) = g s * M s
end arch
section
variable {k : Fld} [NumberField k] {n : ℕ}
def TwS (S : Finset (AutomorphicTensorProduct.Pl k)) (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (ρ : Cusp k (Fin n)) (l : AutomorphicTensorProduct.Pl k → ℂ) : Prop :=
  ρ.Unitary ∧ ∀ u ∈ S, (t u).In (ρ.loc u) (l u)
def IsNiceForAllTwists {S : Finset (AutomorphicTensorProduct.Pl k)} (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (φ : CD S (n + 1)) (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ))
    (x₀ : ℝ) : Prop := ∃ (c : ℂ) (f : AutomorphicTensorProduct.Pl k → ℤ), c ≠ 0 ∧ ∀ ρ l, TwS S t ρ l → ∃ (α : ℝ) (g E Ed : ℂ → ℂ),
  0 ≤ α ∧ α < 1 / 2 ∧ ArchFE 𝒲 ρ α g ∧ Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly Ed ∧
  ∀ P Pd ε, φ.LE ρ P Pd ε → (∀ s : ℂ, x₀ ≤ s.re →
      HasProd (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹) (E s) ∧
      HasProd (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) (Ed s)) ∧
    ∀ s : ℂ, α < s.re → s.re < 1 - α → E s = c * (∏ u ∈ S, (l u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u) * g s *
      (∏ᶠ v : {v // v ∉ S}, ((φ.D v).map fun a => ε v a s).prod) * Ed (1 - s)
end
def ConverseTheoremSupercuspidalTwists : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (S : Finset (AutomorphicTensorProduct.Pl k)) (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (φ : CD S (n + 1))
  (ω : Hecke k) (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)) (x₀ : ℝ), 2 ≤ n → S.Nonempty → UH ω →
  (∀ v ∉ S, IrrM (ψv v) (φ.D v) ∧ ccM ((φ.D v).bind supp) = lch ω v) → WhittakerFamily ω 𝒲 → IsNiceForAllTwists t φ 𝒲 x₀ →
  ∃ A : Isob k, rank A = n + 1 ∧ ∀ v ∉ S, isobaricSupport A v = (φ.D v).bind supp ∧ (UnrS (φ.D v) → SphI A v)
end TotallyRealFunctoriality
