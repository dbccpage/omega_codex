import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
noncomputable section
open Filter Topology Function IsLocalRing
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}

def logNorm (u : K) : ℚ_[p] := P.padicLogarithm (Algebra.norm ℚ_[p] u)

variable (𝔈) in
def ex (x : ℚ_[p]) : ℂ_[p] := ((𝔈.e (.ofAdd x) : PadicAlgCl p) : ℂ_[p])

variable (K) in
structure Pt where
  n : ℕ
  η : ℤ_[p]ˣ
  χ : Kˣ →ₜ* ℂ_[p]ˣ

variable (𝔈) in
structure IsFar (j : ℕ) (x : Pt K) : Prop where
  even : Even x.n
  isAlg : IsAlg x.χ
  sm_eq : ∀ u : Kˣ, ‖(u : K) - 1‖ ≤ (p : ℝ)⁻¹ ^ (j + 1) →
    (sm x.χ u : ℂ_[p]) = ex 𝔈 (((x.η : ℤ_[p]) : ℚ_[p]) * logNorm (u : K) / (p : ℚ_[p]) ^ x.n)
  pro : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(x.χ u : ℂ_[p]) - 1‖ < 1

variable (𝔈 K) in
def far : Filter (Pt K) := ⨆ j, comap Pt.n atTop ⊓ 𝓟 {x | IsFar 𝔈 j x}

theorem eventually_far {P : Pt K → Prop} :
    (∀ᶠ x in far 𝔈 K, P x) ↔ ∀ j, ∃ n₀, ∀ x : Pt K, n₀ ≤ x.n → IsFar 𝔈 j x → P x := by
  simp [far, eventually_inf_principal, (atTop_basis.comap Pt.n).eventually_iff, -eventually_comap]

variable {G Λ C : Type} [CommGroup G] [TopologicalSpace G] {E : Edge p G} [CommRing Λ]

variable (K E) in
structure Site where
  π : Kˣ →ₜ* G
  mem : ∀ u : Kˣ, ‖(u : K)‖ = 1 → π u ∈ E.D
  ker : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (E.ℓ (π u) = 1 ↔ logNorm (u : K) = 0)

def Site.Lifts [NormedField C] [Algebra ℂ_[p] C] (S : Site K E) (δ : Chars G C) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : Prop :=
  ∀ u : Kˣ, ‖(u : K)‖ = 1 → (δ (S.π u) : C) = algebraMap ℂ_[p] C (χ u)

variable (𝔈 C) in
def Site.far [NormedField C] [Algebra ℂ_[p] C] (S : Site K E) : Filter (Pt K × Chars G C) :=
  (Vec.far 𝔈 K ×ˢ E.near C) ⊓ 𝓟 {y | S.Lifts y.2 y.1.χ}

variable (K N) in
def cpt : Set (GL (Fin N) K) := {g | (∀ r c, ‖g r c‖ ≤ 1) ∧ ‖(g.det : K)‖ = 1}

def ofUnramifiedQuadraticIntegers (F : Model 𝔈 K) : Z2 p →+* K := (Z2 p).subtype.codRestrict K fun z => F.le z.2.1

variable (N) in
def cen (F : Model 𝔈 K) : (Z2 p)ˣ →* GL (Fin N) K := Units.map ((algebraMap K (Matrix _ _ K)).comp (ofUnramifiedQuadraticIntegers F)).toMonoidHom

def toUnramifiedQuadraticIntegers : ℤ_[p] →+* Z2 p := ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).codRestrict (Z2 p)
  fun z => ⟨(Q2 p).algebraMap_mem _, (norm_algebraMap' (PadicAlgCl p) (z : ℚ_[p])).trans_le z.2⟩

def Pt.η₂ (x : Pt K) : (Z2 p)ˣ := Units.map toUnramifiedQuadraticIntegers.toMonoidHom x.η

variable (F : Model 𝔈 K) (𝒱 : Weight N)

def coef (Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]) (k : GL (Fin N) K) : ℂ_[p] := (Φ k * 𝒱.loc (1 : Kˣ →ₜ* ℂ_[p]ˣ) k⁻¹).trace

def tf (s : Bool) (χ : Kˣ →ₜ* ℂ_[p]ˣ) (Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]) : M p (F.Idx N) :=
  ∑ u, ∑ v, F.tM s 𝒱 χ (fun k => Φ k v u) u v

def IsCoef (f : GL (Fin N) K → ℂ_[p]) : Prop := support f ⊆ cpt K N ∧ ∃ Φ, IsCc Φ ∧ f = coef 𝒱 Φ

variable (K Λ) in
def lat [Algebra (Z2 p) Λ] : Submodule Λ (GL (Fin N) K → Λ) :=
  .span Λ ((algebraMap (Z2 p) Λ ∘ ·) '' {f | IsCoef 𝒱 fun k => ((f k : PadicAlgCl p) : ℂ_[p])})

def size (χ : Kˣ →ₜ* ℂ_[p]ˣ) : ℤ := (∑ σ : Emb p K, 𝒱.doubledWeightSize (integerWeights χ σ)) / 2

def gauss (x : Pt K) : ℂ_[p] :=
  ex 𝔈 (-(((x.η : ℤ_[p]) : ℚ_[p]) * Module.finrank ℚ_[p] K / (p : ℚ_[p]) ^ x.n)) *
    sm x.χ (Units.map (ofUnramifiedQuadraticIntegers F).toMonoidHom x.η₂)

variable (K) in
abbrev Scalars : Type := Bool → ((Z2 p)ˣ →* ℂ_[p]ˣ) → ℕ → (Kˣ →ₜ* ℂ_[p]ˣ) → ℂ_[p]

structure IsScalars (u : Scalars K) : Prop where
  congr : ∀ s ϰ n (χ χ' : Kˣ →ₜ* ℂ_[p]ˣ), (∀ z : Kˣ, ‖(z : K)‖ = 1 → χ z = χ' z) → u s ϰ n χ = u s ϰ n χ'
  ne_zero : ∀ s ϰ, IsOfFinOrder ϰ → ∀ᶠ x in far 𝔈 K, F.PosOn s 𝒱 x.χ → u s ϰ x.n x.χ ≠ 0
  tendsto : ∀ s ϰ, IsOfFinOrder ϰ → ∀ᶠ x in far 𝔈 K, F.PosOn s 𝒱 x.χ → ∀ (I : Type) (l : Filter I) (ψ : I → Kˣ →ₜ* ℂ_[p]ˣ),
    (∀ᶠ i in l, IsAlg (ψ i) ∧ ∀ σ, side σ = s → integerWeights (ψ i) σ = integerWeights x.χ σ) →
    (∀ z : Kˣ, ‖(z : K)‖ = 1 → Tendsto (fun i => (ψ i z : ℂ_[p])) l (𝓝 (x.χ z))) →
    Tendsto (fun i => u s ϰ x.n (ψ i)) l (𝓝 (u s ϰ x.n x.χ))
  product : ∀ ϰ, IsOfFinOrder ϰ → ∀ᶠ x in far 𝔈 K, (∀ s, F.PosOn s 𝒱 x.χ) →
    u true ϰ x.n x.χ * u false ϰ x.n x.χ * (ϰ x.η₂ * gauss F x ^ N) * (p : ℂ_[p]) ^ (x.n * size 𝒱 x.χ) = 1

def Sums {R α : Type} [CommRing R] {I : Ideal R} {T : R} (c : ℕ) (x : α → Bdry I T) (y : Bdry I T) : Prop :=
  ∀ j : ℕ, ∀ᶠ S in atTop, Bdry.Over c 0 (Bdry.inv I T ^ j * (y - ∑ i ∈ S, x i))

structure IsVectors [IsLocalRing Λ] [Algebra (Z2 p) Λ] (u : Scalars K) (S : Site K E)
    (a : Bool → lat K Λ 𝒱 →ₗ[Λ] Pole p (F.Idx N) → E.𝔸 Λ) : Prop where
  null : ∀ s f, ∃ c, Bdry.Null c (a s f)
  act : ∀ s (f f' : lat K Λ 𝒱) (g h : GL (Fin N) K), (∀ k, f'.1 k = f.1 (g * k * h)) → ∃ c, ∀ β,
    Sums c (fun α => algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 h.1) α β) • a s f α)
      (E.univ Λ (S.π (g * h).det)⁻¹ * a s f' β)
  unit : ∀ s (f : lat K Λ 𝒱) k, IsUnit (f.1 k) → ∃ α, IsUnit (a s f α)
  value : ∀ s (f : lat K Λ 𝒱) (C : Type) [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] (ι : Λ →+* C),
    IsPoint ι → (∀ z : Z2 p, ι (algebraMap _ Λ z) = algebraMap ℂ_[p] C (z : PadicAlgCl p)) →
    ∀ (ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ) (I : Type) [Fintype I] (c : I → C) (Φ : I → GL (Fin N) K → 𝒱.End K ℂ_[p]),
    (∀ i, IsCc (Φ i)) → (∀ i z k, (ϰ z : ℂ_[p]) • Φ i (cen N F z * k) = Φ i k) →
    (∀ k, ι (f.1 k) = ∑ i, coef 𝒱 (Φ i) k • c i) →
    ∀ᶠ y in S.far 𝔈 C, F.PosOn s 𝒱 y.1.χ → ∀ α,
      ∑ i, dilate (y.1.n / 2 : ℕ) (tf F 𝒱 s y.1.χ (Φ i)) α • c i = u s ϰ y.1.n y.1.χ • E.val ι (a s f α) y.2

structure Vectors where
  u : Scalars K
  isScalars : IsScalars F 𝒱 u
  a : ∀ {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (_ : Site K E)
    (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ],
    Bool → lat K Λ 𝒱 →ₗ[Λ] Pole p (F.Idx N) → E.𝔸 Λ
  isVectors : ∀ {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)
    (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]
    [Algebra (Z2 p) Λ], IsVectors F 𝒱 u S (a S Λ)
  map : ∀ {G G' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G']
    [IsFiniteZpModule p G'] {E : Edge p G} {E' : Edge p G'} (S : Site K E) (S' : Site K E') {φ : G →ₜ* G'} (hφ : E.IsHom E' φ),
    (∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (S.π z) = S'.π z) →
    ∀ {Λ Λ' : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
    [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] (j : Λ →+* Λ') [IsLocalHom j],
    (∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) → ∀ s (f : lat K Λ 𝒱) (f' : lat K Λ' 𝒱),
    (∀ k, j (f.1 k) = f'.1 k) → ∀ α, Edge.map hφ j (a S Λ s f α) = a S' Λ' s f' α

end ArtinSoluble.L.Vec
