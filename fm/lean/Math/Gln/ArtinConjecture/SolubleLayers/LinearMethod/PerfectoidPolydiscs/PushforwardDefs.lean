import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeltaOperator
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ}

abbrev vol (s : Bool) (d : Fin N → Kˣ) : ℂ_[p] := Multivectors.borel (1 : Fin N → Kˣ →* ℂ_[p]ˣ) s d
def blockProd (u : LegIndex F N → Kˣ) (k : Fin N) : Kˣ := ∏ i, u (k, i)
def AreUnits {J : Type} (u : J → Kˣ) : Prop := ∀ j, ‖(u j : K)‖ = 1
def torusFn (ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ) (t : Fin N → Kˣ) : ℂ_[p] := ∏ k, unitFn (ε k) (t k)

def FarguesFontaineRing.IsStd (t : Fin N → Kˣ) (z : Pt p (Hol (MatrixLegDisc Λ N))) : Prop := ∀ (Ω : Geo p) (φ : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω), .of φ = z →
  ∀ k, 𝔅.mat (φ.comp (prY Λ N)) k k = (t k : K) • ∏ i, 𝔅.legs (φ.comp (prP Λ N)) (k, i)

variable (U V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N)))))
abbrev FarguesFontaineRing.TriangularPart : Set (Pt p (Hol (MatrixLegDisc Λ N))) := above (prY Λ N) (𝔅.X .univ V) (Tri F N)

def FarguesFontaineRing.IsStdFn (Ψ : (Fin N → Kˣ) → ℂ_[p]) (f : Pt p (Hol (MatrixLegDisc Λ N)) → ℂ_[p]) : Prop := (Set.range f).Finite ∧
  ∀ z ∈ 𝔅.TriangularPart V, ∀ᶠ z' in 𝓝 z, f z' = ∑ᶠ (t) (_ : 𝔅.IsStd t z), Ψ t

def FarguesFontaineRing.std (Ψ : (Fin N → Kˣ) → ℂ_[p]) : AlexanderSpanierDeRhamCochain p (Hol (MatrixLegDisc Λ N)) :=
  AlexanderSpanierDeRhamCochain.step (Classical.epsilon (𝔅.IsStdFn V Ψ)) * AlexanderSpanierDeRhamCochain.map (prY Λ N) (AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N)

variable (Λ) in
def AlexanderSpanierDeRhamCochain.beta (ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ) (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) (σ : LegIndex F N → Emb p K) (u : LegIndex F N → Kˣ) (o : LegIndex F N ↪ ℕ) (t : ℝ) :
    AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ (LegIndex F N))) := AlexanderSpanierDeRhamCochain.map (monomialPullback Λ u⁻¹ 1) (AlexanderSpanierDeRhamCochain.loops Λ (fun j => ε j.1 * ϑ) σ o t)

structure IsEigenclassSheet (ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ) (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) (β : AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ (LegIndex F N)))) : Prop where
  smooth : IsLocallyConstant ϑ
  isOpen : OpenIn U (spec _)
  le : U ⊆ V
  apart : V ⊆ Apart Λ _
  compact : IsCompact V
  stable : ∀ u, AreUnits u → Pt.comap (monomialPullback Λ u 1) '' V = V
  reg : ∀ x ∈ V, ∀ j σ, x (legAt Λ j (lE Λ σ)) ≠ 0
  mem_iff : ∀ u w, ∀ x ∈ U, x.comap (monomialPullback Λ u w) ∈ U ↔ AreUnits u ∧ w = 1
  closed : deRhamComplex.Closed U (Fintype.card (LegIndex F N)) β
  null : deRhamComplex.NullOn (spec _ \ U) β
  eigen : ∀ u, AreUnits u → deRhamComplex.Exact U (Fintype.card (LegIndex F N)) ((∏ j, ((ε j.1 * ϑ) (u j) : ℂ_[p])) • AlexanderSpanierDeRhamCochain.map (monomialPullback Λ u 1) β - β)

def FarguesFontaineRing.IsPush (T : Set (Pt p (Hol (MatrixDisc F N)))) (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) (β : AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ (LegIndex F N)))) (e : AlexanderSpanierDeRhamCochain p (Hol (MatrixLegDisc Λ N)))
    (h : AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N))) : Prop := ∃ h', deRhamComplex.Closed (InvertibleLocus F N ∩ T) (dimY F N) h' ∧ deRhamComplex.Exact (InvertibleLocus F N ∩ T) (dimY F N) (h - h') ∧
  deRhamComplex.NullOn ((InvertibleLocus F N ∩ T) \ Pt.comap (prY Λ N) '' 𝔅.X .univ U) h' ∧
  ∀ c : ℂ_[p]ˣ, deRhamComplex.Exact (above (prY Λ N) (𝔅.X (ϑ ⁻¹' {c}) U) T) (dimY F N) (AlexanderSpanierDeRhamCochain.map (prP Λ N) β * e - (c : ℂ_[p]) • AlexanderSpanierDeRhamCochain.map (prY Λ N) h')

structure FarguesFontaineRing.IsEigen (ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ) (e : AlexanderSpanierDeRhamCochain p (Hol (MatrixLegDisc Λ N))) : Prop where
  closed : deRhamComplex.Closed (𝔅.X .univ V) (dimSubLegCount F N) e
  eigen : ∀ u, AreUnits u → deRhamComplex.Exact (𝔅.X .univ V) (dimSubLegCount F N) (AlexanderSpanierDeRhamCochain.map (actLegFactor Λ u 1) e - (∏ j, (ε j.1 (u j) : ℂ_[p])) • e)

structure FarguesFontaineRing.IsFamily (e : Set (Pt p (Hol (LegDisc Λ (LegIndex F N)))) → AlexanderSpanierDeRhamCochain p (Hol (MatrixLegDisc Λ N))) : Prop where
  closed : ∀ V ⊆ Apart Λ _, IsCompact V → deRhamComplex.Closed (𝔅.X .univ V) (dimSubLegCount F N) (e V)
  compat : ∀ V ⊆ Apart Λ _, IsCompact V → ∀ V' ⊆ V, IsCompact V' → deRhamComplex.Exact (𝔅.X .univ V') (dimSubLegCount F N) (e V - e V')
  hecke : ∀ u, ∃ x : GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p], ∀ V ⊆ Apart Λ _, IsCompact V → deRhamComplex.Exact (𝔅.X .univ V) (dimSubLegCount F N)
    (e V - x.sum fun g a => a • AlexanderSpanierDeRhamCochain.map (actMatrixFactor Λ g.1⁻¹ g.2) (AlexanderSpanierDeRhamCochain.map (actLegFactor Λ u 1) (e (Pt.comap (monomialPullback Λ u 1) '' V))))
end ArtinSoluble.L.BerkovichSpaces
