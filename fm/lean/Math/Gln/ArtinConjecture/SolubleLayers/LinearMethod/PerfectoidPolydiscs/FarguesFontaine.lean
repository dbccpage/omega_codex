import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.MatrixSpace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.LegSpace
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K}

structure IsSec {ι X B : Type} [Fintype ι] [AddCommGroup X] [NormedCommRing B] [Algebra K B] (D : Disc p ι X) (smul : K → X → X)
    {Ω : Geo p} (s : (Hol D →ₐ[ℂ_[p]] Ω) → B) (W : Submodule K B) : Prop where
  bij : Set.BijOn s {φ | .of φ ∈ spec D} W
  add : ∀ φ : Hol (D.prod D) →ₐ[ℂ_[p]] Ω, .of φ ∈ spec (D.prod D) →
    s (φ.comp (Hol.pull _ D fun x => x.1 + x.2)) = s (φ.comp (Hol.pull _ D Prod.fst)) + s (φ.comp (Hol.pull _ D Prod.snd))
  smul : ∀ φ : Hol D →ₐ[ℂ_[p]] Ω, .of φ ∈ spec D → ∀ k, s (φ.comp (Hol.pull D D (smul k))) = k • s φ

structure FarguesFontaineRing (Λ : Legs F) where
  B : Geo p → Type
  [ring : ∀ Ω, NormedCommRing (B Ω)]
  [algebra : ∀ Ω, NormedAlgebra K (B Ω)]
  [ultra : ∀ Ω, IsUltrametricDist (B Ω)]
  [normMul : ∀ Ω, NormMulClass (B Ω)]
  [normOne : ∀ Ω, NormOneClass (B Ω)]
  W : ∀ Ω, Submodule K (B Ω)
  one : ∀ {Ω : Geo p}, (Hol Λ.B1.D →ₐ[ℂ_[p]] Ω) → B Ω
  ent : ∀ {Ω : Geo p}, (Hol (EntryDisc F) →ₐ[ℂ_[p]] Ω) → B Ω
  isSec_one : ∀ Ω, IsSec Λ.B1.D (fun (k : K) y => k • y) (one (Ω := Ω)) (W Ω)
  isSec_ent : ∀ Ω, IsSec (EntryDisc F) (fun k : K => 𝔈.lin (.of fun i i' => F.repr (k * F.b i') i)) (ent (Ω := Ω)) (W Ω ^ F.a)
  ent_prod : ∀ {Ω : Geo p} (φ : Hol (LegDisc Λ (Fin F.a)) →ₐ[ℂ_[p]] Ω), .of φ ∈ spec (LegDisc Λ (Fin F.a)) →
    ent (φ.comp (Hol.pull _ (EntryDisc F) Λ.prod)) = ∏ j, one (φ.comp (legAt Λ j))
  l : ∀ Ω, Emb p K → B Ω →+* Ω
  l_const : ∀ Ω σ (k : K), l Ω σ (algebraMap K _ k) = algebraMap ℂ_[p] Ω (cEmb σ k)
  l_one : ∀ {Ω : Geo p} σ (φ : Hol Λ.B1.D →ₐ[ℂ_[p]] Ω), .of φ ∈ spec Λ.B1.D → l Ω σ (one φ) = φ (lE Λ σ)
  l_ent : ∀ {Ω : Geo p} σ (φ : Hol (EntryDisc F) →ₐ[ℂ_[p]] Ω), .of φ ∈ spec (EntryDisc F) → Λ.c σ • l Ω σ (ent φ) = φ (lA F σ)
  bdd_one : ∀ M : ℝ, ∃ ρ < 1, ∀ {Ω : Geo p} (φ : Hol Λ.B1.D →ₐ[ℂ_[p]] Ω), .of φ ∈ spec Λ.B1.D → ‖one φ‖ ≤ M → .of φ ∈ ball Λ.B1.D ρ
  bdd_ent : ∀ M : ℝ, ∃ ρ < 1, ∀ {Ω : Geo p} (φ : Hol (EntryDisc F) →ₐ[ℂ_[p]] Ω), .of φ ∈ spec (EntryDisc F) → ‖ent φ‖ ≤ M → .of φ ∈ ball (EntryDisc F) ρ
  cont : ∀ (R I J : Type) [CommRing R] [Algebra ℂ_[p] R] (y : I → Hol Λ.B1.D →ₐ[ℂ_[p]] R) (x : J → Hol (EntryDisc F) →ₐ[ℂ_[p]] R)
    (P : MvPolynomial (I ⊕ J) K) (Z : Set (Pt p R)), (∀ i, Set.MapsTo (Pt.comap (y i)) Z (spec Λ.B1.D)) →
    (∀ j, Set.MapsTo (Pt.comap (x j)) Z (spec (EntryDisc F))) → ∃ n : Pt p R → ℝ, ContinuousOn n Z ∧ ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z →
      n (.of φ) = ‖MvPolynomial.aeval (Sum.elim (fun i => one (φ.comp (y i))) fun j => ent (φ.comp (x j))) P‖
  div : ∀ (R I J : Type) [CommRing R] [Algebra ℂ_[p] R] (y : I → Hol Λ.B1.D →ₐ[ℂ_[p]] R) (x : J → Hol (EntryDisc F) →ₐ[ℂ_[p]] R)
    (P : MvPolynomial (I ⊕ J) K) (Z : Set (Pt p R)), (∀ i, Set.MapsTo (Pt.comap (y i)) Z (spec Λ.B1.D)) →
    (∀ j, Set.MapsTo (Pt.comap (x j)) Z (spec (EntryDisc F))) → IsCompact Z → ∀ i, (∀ z ∈ Z, z (y i (Hol.coord _ 0 1)) ≠ 0) → ∃ f : Pt p R → ℝ,
      (∀ n : ℕ, ∀ ε > 0, ∃ (a : R) (k : ℕ), ∀ z ∈ Z, |(z a / z (y i (Hol.coord _ 0 1)) ^ k) ^ p ^ n - f z| ≤ ε) ∧
      ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → ∀ j, ∀ c ∈ W Ω ^ (j + 1),
        c = MvPolynomial.aeval (Sum.elim (fun i => one (φ.comp (y i))) fun j => ent (φ.comp (x j))) P →
        (f (.of φ) = 0 ↔ ∃ r ∈ W Ω ^ j, c = one (φ.comp (y i)) * r)
  factor : ∀ Ω j, ∀ c ∈ W Ω ^ (j + 1), ∃ y : Fin (j + 1) → B Ω, (∀ i, y i ∈ W Ω) ∧ ∏ i, y i = c
  eval : ∀ M₀ > 0, ∃ M : ℕ → ℝ, ∀ Ω, ∀ y ∈ W Ω, M₀⁻¹ ≤ ‖y‖ → ‖y‖ ≤ M₀ → ∃ θ : MulRingSeminorm (B Ω), θ y = 0 ∧ ∀ j,
    (∀ c ∈ W Ω ^ j, θ c ≤ M j * ‖c‖) ∧ (∀ c ∈ W Ω ^ (j + 1), ∃ r ∈ W Ω ^ j, ‖c - y * r‖ ≤ M j * θ c) ∧
    ∀ b c, θ b ≠ 0 → ∃ v ∈ W Ω ^ (j + 1), θ (c - b * v) = 0
attribute [instance] FarguesFontaineRing.ring FarguesFontaineRing.algebra FarguesFontaineRing.ultra FarguesFontaineRing.normMul FarguesFontaineRing.normOne

variable (F) in
abbrev LegIndex (N : ℕ) : Type := Fin N × Fin F.a
variable (F) in
abbrev dimSubLegCount (N : ℕ) : ℤ := dimY F N - Fintype.card (LegIndex F N)

variable (Λ : Legs F) (N : ℕ)
abbrev MatrixLegDisc : Disc p (F.Idx N ⊕ LegIndex F N) ((F.Idx N → 𝔈.X) × (LegIndex F N → Λ.B1.X)) := (MatrixDisc F N).prod (LegDisc Λ (LegIndex F N))
def prY : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Hol (MatrixLegDisc Λ N) := Hol.pull _ _ Prod.fst
def prP : Hol (LegDisc Λ (LegIndex F N)) →ₐ[ℂ_[p]] Hol (MatrixLegDisc Λ N) := Hol.pull _ _ Prod.snd
variable {N}
def actMatrixFactor (g h : GL (Fin N) K) : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Hol (MatrixLegDisc Λ N) := Hol.pull _ _ (Prod.map (𝔈.lin (F.mulMat g.1 h.1)) id)
def actLegFactor (u : LegIndex F N → Kˣ) (w : Equiv.Perm (LegIndex F N)) : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Hol (MatrixLegDisc Λ N) :=
  Hol.pull _ _ (Prod.map id fun y j => (u j : K) • y (w j))

namespace FarguesFontaineRing
variable {Λ} (𝔅 : FarguesFontaineRing Λ) {Ω : Geo p}
def mat (φ : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Ω) : Matrix (Fin N) (Fin N) (𝔅.B Ω) := .of fun i j => 𝔅.ent (φ.comp (entry F i j))
def legs {J : Type} [Fintype J] (φ : Hol (LegDisc Λ J) →ₐ[ℂ_[p]] Ω) (j : J) : 𝔅.B Ω := 𝔅.one (φ.comp (legAt Λ j))

def X (A : Set Kˣ) (V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))) : Set (Pt p (Hol (MatrixLegDisc Λ N))) :=
  {z ∈ above (prP Λ N) (spec (MatrixLegDisc Λ N)) V | ∃ ν ∈ A, ∀ (Ω : Geo p) (φ : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω), .of φ = z →
    (𝔅.mat (φ.comp (prY Λ N))).det = (ν : K) • ∏ j, 𝔅.legs (φ.comp (prP Λ N)) j}
end FarguesFontaineRing
end ArtinSoluble.L.BerkovichSpaces
