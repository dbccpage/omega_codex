import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.MatrixSpace
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {ι : Type} [Fintype ι]

structure IsResidue (Δ : MvPolynomial ι ℂ_[p]) (res : ℕ → MvPolynomial ι ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p]) : Prop where
  zero : res 0 = 0
  mul : ∀ m f, res (m + 1) (Δ * f) = res m f
  der : ∀ m f i, res m (MvPolynomial.pderiv i f) = m * res (m + 1) (MvPolynomial.pderiv i Δ * f)
  bound : ∃ C : ℝ, ∀ m e, ‖res m (MvPolynomial.monomial e 1)‖ ≤ C ^ m
  vanish : ∃ d, ∀ m (e : ι →₀ ℕ), d * m < e.degree → res m (MvPolynomial.monomial e 1) = 0

structure IsClass (Δ : MvPolynomial ι ℂ_[p]) (δ : ℝ) (κ : AlexanderSpanierDeRhamCochain p (MvPolynomial ι ℂ_[p])) : Prop where
  pos : 0 < δ
  cocycle : deRhamComplex.Cocycle .univ (Fintype.card ι) κ
  out : ∀ (x : Pt p (MvPolynomial ι ℂ_[p])) i, 1 < x (.X i) → κ ∈ deRhamComplex.null x
  near : ∀ x : Pt p (MvPolynomial ι ℂ_[p]), x Δ < δ → κ ∈ deRhamComplex.null x

def blocks (f : ι → MvPolynomial (Fin N × Fin N) ℂ_[p]) : MvPolynomial (ι × Fin N × Fin N) ℂ_[p] :=
  ∏ b, MvPolynomial.rename (b, ·) (f b)

variable (p N) in
abbrev genericDet : MvPolynomial (Fin N × Fin N) ℂ_[p] := (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ_[p]).det

variable (F : Model 𝔈 K) (N) (s : Bool)

def zY (i : F.Idx N) : Hol (MatrixDisc F N) := lY F N (F.emb (s, i.1)) i.2.1 i.2.2

def chart (t : ℂ_[p]) : MvPolynomial (F.Idx N) ℂ_[p] →ₐ[ℂ_[p]] Hol (MatrixDisc F N) := MvPolynomial.aeval fun i => t • zY N F s i

end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
