import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Cochains
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable (F : Model 𝔈 K) (N : ℕ)

abbrev EntryDisc : Disc p (Fin F.a) (Fin F.a → 𝔈.X) := 𝔈.disc _
abbrev MatrixDisc : Disc p (F.Idx N) (F.Idx N → 𝔈.X) := 𝔈.disc _
abbrev dimY : ℤ := Fintype.card (F.Idx N)
def lA (σ : Emb p K) : Hol (EntryDisc F) := Hol.mk _ (F.l σ)

def AlexanderSpanierDeRhamCochain.circ (s : Bool) (Ψ : Kˣ → ℂ_[p]) (r : ℝ) : AlexanderSpanierDeRhamCochain p (Hol (EntryDisc F)) :=
  AlexanderSpanierDeRhamCochain.tube (spec (EntryDisc F)) (fun i => lA F (F.emb (s, i))) (cpt (EntryDisc F) ∘ fun k : K => 𝔈.pt s (F.repr k)) (ext0 Ψ) *
    AlexanderSpanierDeRhamCochain.prod fun i => AlexanderSpanierDeRhamCochain.radialCocycle r (lA F (F.emb (s, i)))

variable {N}
def entry (i j : Fin N) : Hol (EntryDisc F) →ₐ[ℂ_[p]] Hol (MatrixDisc F N) := Hol.pull _ _ fun x b => x (b, i, j)
def twoSidedMulPullback (g h : GL (Fin N) K) : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Hol (MatrixDisc F N) := Hol.pull _ _ (𝔈.lin (F.mulMat g.1 h.1))
variable (N)
def lY (σ : Emb p K) : Matrix (Fin N) (Fin N) (Hol (MatrixDisc F N)) := .of fun i j => entry F i j (lA F σ)
def InvertibleLocus : Set (Pt p (Hol (MatrixDisc F N))) := {x ∈ spec (MatrixDisc F N) | ∀ σ, x (lY F N σ).det ≠ 0}
def Tri : Set (Pt p (Hol (MatrixDisc F N))) := {x | ∀ i : F.Idx N, i.2.2 < i.2.1 → x (Hol.coord _ i 1) = 0}
def AlexanderSpanierDeRhamCochain.upperEntriesTopClass : AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N)) := AlexanderSpanierDeRhamCochain.prod fun i : {i : F.Idx N // i.2.1 < i.2.2} => AlexanderSpanierDeRhamCochain.top (1 / 2) (Hol.coord _ i.1 1)

variable {N} (𝒱 : Weight N)
def high : ℤ := 𝒱.shift + (Finset.univ.sup 𝒱.hw : ℕ)

variable (p) in
def coPoly (u v : 𝒱.d) : MvPolynomial (Fin N × Fin N) ℂ_[p] := Classical.epsilon fun P => ∀ g : GL (Fin N) ℂ_[p],
  MvPolynomial.eval (fun i => g i.1 i.2) P = 𝒱.ρ (g⁻¹).1 u v * g.1.det ^ Finset.univ.sup 𝒱.hw

def tensorMatrixCoeff (u v : Emb p K → 𝒱.d) : Hol (MatrixDisc F N) := ∏ σ, MvPolynomial.aeval (fun i => lY F N σ i.1 i.2) (coPoly p 𝒱 (u σ) (v σ))

def denom (w : Emb p K → ℤ) : Hol (MatrixDisc F N) := ∏ σ, (lY F N σ).det ^ (w σ + high 𝒱).toNat

def vec (w : Emb p K → ℤ) (φ : AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N))) (u v : Emb p K → 𝒱.d) : M p (F.Idx N) :=
  Classical.epsilon fun α => ∀ᶠ ε in 𝓝[>] 0, polar (MatrixDisc F N) (AlexanderSpanierDeRhamCochain.var (tensorMatrixCoeff F 𝒱 u v) * AlexanderSpanierDeRhamCochain.inv ε (denom F 𝒱 w) * φ) = α

def AllPos (m : ℤ) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : Prop := IsAlg χ ∧ ∀ σ, 1 ≤ m + integerWeights χ σ
def prime (χ : Kˣ →ₜ* ℂ_[p]ˣ) : Kˣ →ₜ* ℂ_[p]ˣ := χ * algHom fun _ => high 𝒱
def weightFactorial (s : Bool) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : ℕ := ∏ i, 𝒱.fact (integerWeights χ (F.emb (s, i)))
end ArtinSoluble.L.BerkovichSpaces
