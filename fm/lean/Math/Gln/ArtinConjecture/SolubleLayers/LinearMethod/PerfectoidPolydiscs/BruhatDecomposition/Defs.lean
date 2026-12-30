import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeltaOperator
noncomputable section
open Filter Topology
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S I : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω : Geo p} {N : ℕ}
variable (𝔅 : FarguesFontaineRing Λ)

def ClosedCond (Z : Set (Pt p R)) (P : ∀ Ω : Geo p, (R →ₐ[ℂ_[p]] Ω) → Prop) : Prop :=
  ∃ A, IsClosed A ∧ ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → (Pt.of φ ∈ A ↔ P Ω φ)

structure Coprime (M : ℝ) (b c : 𝔅.B Ω) : Prop where
  mem : b ∈ 𝔅.W Ω
  le : ‖b‖ ≤ M
  solve : ∀ x ∈ 𝔅.W Ω ^ (F.a + 1), ∃ v ∈ 𝔅.W Ω ^ F.a, ‖v‖ ≤ M * ‖x‖ ∧ ∃ r ∈ 𝔅.W Ω, b * v - x = c * r
  cancel : ∀ j x, ∀ r ∈ 𝔅.W Ω ^ (j + 1), b * x = c * r → ∃ r' ∈ 𝔅.W Ω ^ j, x = c * r'

def geoFibre (e : S →ₐ[ℂ_[p]] R) (Z : Set (Pt p R)) (φ : S →ₐ[ℂ_[p]] Ω) : Set (Pt p (R ⊗[ℂ_[p]] Ω)) :=
  times Z {.of (.id ℂ_[p] Ω)} ∩ {x | ∀ s, x (e s ⊗ₜ 1 - 1 ⊗ₜ φ s) = 0}

structure IsPath (Z : Set (Pt p R)) (c : Hol (EntryDisc F) →ₐ[ℂ_[p]] R) (u : Kˣ) (Κ : Set (AlexanderSpanierDeRhamCochain p R))
    (D : Set (Pt p (R ⊗[ℂ_[p]] Hol Λ.B1.D))) (b : Hol Λ.B1.D →ₐ[ℂ_[p]] R) : Prop where
  proper : IsProper includeLeft D Z
  maps : Set.MapsTo (Pt.comap includeRight) D (spec Λ.B1.D)
  start : Set.MapsTo (Pt.comap (productMap (.id _ _) b)) Z D
  stop : Set.MapsTo (Pt.comap (productMap (.id _ _) (b.comp (dilationPullback Λ u)))) Z D
  coprime : ∃ M, ∀ (Ω : Geo p) (φ : R ⊗[ℂ_[p]] Hol Λ.B1.D →ₐ[ℂ_[p]] Ω), .of φ ∈ D →
    Coprime 𝔅 M (𝔅.one (φ.comp includeRight)) (𝔅.ent ((φ.comp includeLeft).comp c))
  homotopy : ∀ V, OpenIn V Z → ∀ k ω, deRhamComplex.Closed (above includeLeft D V) k ω → ∃ (ι : Type) (_ : Fintype ι) (ψ κ : ι → AlexanderSpanierDeRhamCochain p R),
    (∀ i, deRhamComplex.Closed V (k - 1) (ψ i) ∧ deRhamComplex.Cocycle Z 1 (κ i) ∧ κ i ∈ Κ) ∧
    deRhamComplex.Exact V k (AlexanderSpanierDeRhamCochain.map (productMap (.id _ _) (b.comp (dilationPullback Λ u))) ω - AlexanderSpanierDeRhamCochain.map (productMap (.id _ _) b) ω - ∑ i, ψ i * κ i)

variable (F R I) in
structure Cell where
  c : Hol (EntryDisc F) →ₐ[ℂ_[p]] R
  v : I → Hol (EntryDisc F) →ₐ[ℂ_[p]] R
  sgn : I → Bool
  tr : AddChar (I → K) (R →ₐ[ℂ_[p]] R)
  θ : Kˣ →* R →ₐ[ℂ_[p]] R
  E : ∀ Ω : Geo p, (R →ₐ[ℂ_[p]] Ω) → (R →ₐ[ℂ_[p]] Ω) → Prop
  equiv : ∀ Ω, Equivalence (E Ω)
  same : ∀ {Ω φ ψ}, E Ω φ ψ → ψ.comp c = φ.comp c
  tr_c : ∀ k, (tr k).comp c = c
  θ_c : ∀ u, (θ u).comp c = c
  θ_tr : ∀ u k, ∃ k', (θ u).comp (tr k) = (tr k').comp (θ u)

structure Cell.IsCellOnStratum (C : Cell F R I) (Z : Set (Pt p R)) : Prop where
  space : IsSpace Z
  c_maps : Set.MapsTo (Pt.comap C.c) Z (spec _)
  v_maps : ∀ i, Set.MapsTo (Pt.comap (C.v i)) Z (spec _)
  c_ne : ∀ {Ω : Geo p} (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → 𝔅.ent (φ.comp C.c) ≠ 0
  closed : ClosedCond (times Z Z) fun Ω φ => C.E Ω (φ.comp includeLeft) (φ.comp includeRight)
  cont : ∀ V ⊆ Z, IsCompact V → ∀ s, ∀ ε > 0, ∀ᶠ k in 𝓝 0, ∀ x ∈ V, x (C.tr k s - s) < ε
  tr : ∀ {Ω : Geo p} (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → ∀ k, .of (φ.comp (C.tr k)) ∈ Z ∧ C.E Ω φ (φ.comp (C.tr k)) ∧
    ∀ i, 𝔅.ent ((φ.comp (C.tr k)).comp (C.v i)) = 𝔅.ent (φ.comp (C.v i)) + k i • 𝔅.ent (φ.comp C.c)
  θ : ∀ {Ω : Geo p} (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → ∀ u, .of (φ.comp (C.θ u)) ∈ Z ∧ C.E Ω φ (φ.comp (C.θ u)) ∧
    ∀ i, 𝔅.ent ((φ.comp (C.θ u)).comp (C.v i)) = (bif C.sgn i then u else u⁻¹).1 • 𝔅.ent (φ.comp (C.v i))
  inj : ∀ {Ω : Geo p} (φ ψ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → .of ψ ∈ Z → C.E Ω φ ψ →
    (∀ i, 𝔅.ent (φ.comp (C.v i)) = 𝔅.ent (ψ.comp (C.v i))) → φ = ψ
  lift : ∀ {Ω : Geo p} (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → ∀ v : I → 𝔅.B Ω, (∀ i, v i ∈ 𝔅.W Ω ^ F.a) →
    (∀ i j, C.sgn i = false → C.sgn j = true → ∃ r ∈ 𝔅.W Ω ^ F.a,
      v i * v j - 𝔅.ent (φ.comp (C.v i)) * 𝔅.ent (φ.comp (C.v j)) = 𝔅.ent (φ.comp C.c) * r) →
    ∃ ψ : R →ₐ[ℂ_[p]] Ω, .of ψ ∈ Z ∧ C.E Ω φ ψ ∧ ∀ i, 𝔅.ent (ψ.comp (C.v i)) = v i
  bdd : ∀ V ⊆ Z, IsCompact V → ∀ M : ℝ, ∃ V' ⊆ Z, IsCompact V' ∧ ∀ {Ω : Geo p} (φ ψ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ V → .of ψ ∈ Z →
    C.E Ω φ ψ → (∀ i, ‖𝔅.ent (ψ.comp (C.v i))‖ ≤ M * ‖𝔅.ent (ψ.comp C.c)‖) → .of ψ ∈ V'

variable (F) in
def Van (P : Fin N → Fin N → Prop) : Set (Pt p (Hol (MatrixDisc F N))) := {x | ∀ i : F.Idx N, P i.2.1 i.2.2 → x (Hol.coord _ i 1) = 0}

variable (F) in
def Str (i k : Fin N) : Set (Pt p (Hol (MatrixDisc F N))) :=
  Van F (fun r s => s < r ∧ (s < k ∨ s = k ∧ i < r)) \ Van F fun r s => r = i ∧ s = k

structure IsStrat (act : GL (Fin N) K → GL (Fin N) K → R →ₐ[ℂ_[p]] R) (pr : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] R) (Z : Set (Pt p R)) : Prop where
  space : IsSpace Z
  one : act 1 1 = .id _ _
  comp : ∀ g h g' h', (act g h).comp (act g' h') = act (g' * g) (h * h')
  maps : ∀ P : Fin N → Fin N → Prop, (∀ r s r' s', r ≤ r' → s' ≤ s → P r s → P r' s') → ∀ g h : GL (Fin N) K,
    g.1.BlockTriangular id → h.1.BlockTriangular id → Set.MapsTo (Pt.comap (act g h)) (above pr Z (Van F P)) (above pr Z (Van F P))
  cell : ∀ i k, k < i → ∃ C : Cell F R ({r // r < i} ⊕ {s // k < s}), C.IsCellOnStratum 𝔅 (above pr Z (Str F i k)) ∧ C.sgn = Sum.isRight ∧
    (∀ u, C.θ u = act (BerkovichSpaces.diag (Pi.mulSingle i u)) (BerkovichSpaces.diag (Pi.mulSingle k u⁻¹))) ∧
    ∀ t, ∃ g h, Multivectors.Upper g 1 ∧ Multivectors.Upper h 1 ∧ C.tr t = act g h
end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
