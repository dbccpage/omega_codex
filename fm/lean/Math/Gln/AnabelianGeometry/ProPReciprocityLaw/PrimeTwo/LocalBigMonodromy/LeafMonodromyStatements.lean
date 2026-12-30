import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology PowerSeries Laplace Descent Density Forms.Rigidity
open MochizukiProPIsomorphism (IsCharacter IsParameter IsCanonicalPencil RootSystem)
open scoped PowerSeries.WithPiTopology Matrix

def HasSidonPencil (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    [IsFunctionField k F] : Prop :=
  ∃ t r : F, IsCanonicalPencil k t r ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [IsAlgClosure F Ω],
      ∃ φ : Fin (2 * genus k F - 2) → Ω ≃ₐ[k] Ω, (∀ i, φ i (algebraMap F Ω t) = algebraMap F Ω t) ∧
        IsSidonFamily fun i => φ i (algebraMap F Ω (t / r))

def TorusDichotomy : Prop :=
  ∀ (F E G : Type) [Field F] [Field E] [Algebra F E] [CharZero E] [Group G] (r : ℕ)
    (ρ : G →* Matrix (Fin r) (Fin r) F) (R : Matrix (Fin r) (Fin r) E) (q : Fin r → E), R.det ≠ 0 → IsSidonFamily q →
    letI a (n : G) := R * (ρ n).map (algebraMap F E) * R⁻¹
    (∀ (v : Fin r → F) i, (R *ᵥ (algebraMap F E ∘ v)) i = 0 → v = 0) →
    (∀ x : Matrix (Fin r) (Fin r) F, x.trace = 0 → (R * x.map (algebraMap F E) * R⁻¹).IsDiag → x = 0) →
    (∀ n, (fun i j k l => (q i - q j + q k - q l) * (a n i j * a n⁻¹ k l)) ∈
      Submodule.span E (Set.range fun m i j k l => a m i j * a m⁻¹ k l)) →
    (∀ n, ∃ c : F, ρ n = c • 1) ∨ HasGram (adjoint fun n => (ρ n).trace) (r ^ 2 - 1) .univ

variable (p : ℕ)

def HasLog {K ι : Type} [NormedField K] [Fintype ι] [DecidableEq ι] (a x : Matrix ι ι K) : Prop :=
  Tendsto (fun j => ((p : K) ^ j)⁻¹ • (a ^ p ^ j - 1)) atTop (𝓝 x)

variable [Fact p.Prime]

def Cartan : Prop :=
  ∀ (G K ι m n : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℚ_[p]) (π : G →* Matrix m m K)
    (γ : ι → G) (x : ι → Matrix n n ℚ_[p]) (y : ι → Matrix m m K) (c : ι → K), Continuous ρ → Continuous π →
    (∀ i, HasLog p (ρ (γ i)) (x i)) → (∀ i, HasLog p (π (γ i)) (y i)) →
    ∑ i, c i • (x i).map (algebraMap ℚ_[p] K) = 0 → ∑ i, c i • y i ∈ Submodule.span K ((π · - 1) '' ρ.ker)

def GaussPointFieldExists₂ : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] (t : Ω) [IsParameter (PadicAlgCl p) t]
    (R : RootSystem p (PadicAlgCl p)), ∃ D : GaussPointField p, Nonempty (D.Embedding t R)

variable {p} {P : Type} [Group P] [TopologicalSpace P] (Y : Curve p (PadicAlgCl p) P)

structure HasHodgeTateDecomposition₂ : Prop where
  mem_sup (M : OpenNormalSubgroup P) {β : P → ℂ_[p]} : IsCharacter M.toSubgroup β →
    β ∈ weightZero (localAut Y) M.toSubgroup ⊔
      Submodule.span ℂ_[p] {b | IsSemiInvariant (localAut Y) M.toSubgroup (fun σ => (cyclotomicValue σ)⁻¹) b}
  exists_mem {ψ : Character p P} : IsOpen (ψ.ker : Set P) → ψ ≠ 1 →
    ∃ β ∈ weightZero (localAut Y) ψ.ker, IsEigenclass ψ β ∧ ∃ y ∈ ψ.ker, β y ≠ 0
  exists_notMem {ψ : Character p P} : IsOpen (ψ.ker : Set P) → ψ ≠ 1 →
    ∃ β ∉ weightZero (localAut Y) ψ.ker, IsCharacter ψ.ker β ∧ IsEigenclass ψ β

def SomeMemberMoves [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] : Prop :=
  ∃ᶠ V : OpenNormalSubgroup P in atBot, ∃ ψ : Character p V.toSubgroup, IsOpen (ψ.ker : Set V.toSubgroup) ∧ ψ ≠ 1 ∧
    ¬ (IsScalarAt (Y.restrict V.toOpenSubgroup) ψ ∧ KeepsFiltration (Y.restrict V.toOpenSubgroup) ψ)

namespace Leaf
variable {Y} {r : ℕ} (L : Leaf Y r) (ψ : Character p P)

structure IwasawaImageIsCompactMeasureRing₂ : Prop where
  isCompact : IsCompact (L.rational ψ : Set L.K⟦X⟧)
  hasBound {f ε} : f ∈ L.rational ψ → 0 < ε → HasBound L.ω ε 1 f
  eventually_hasBound {ε C} : 0 < ε → 0 < C → ∀ᶠ f in 𝓝[L.rational ψ] 0, HasBound L.ω ε C f
  exists_value {θ} : L.Contains θ → ∃ v : L.rational ψ →+* PadicAlgCl p, Continuous v ∧ ∀ f, L.const (v f) = L.value θ f
  value_character {θ} (y) : L.Contains θ → L.value θ (L.character ψ y) = L.const ((ψ * θ) y)
  mem_span {ε} {φ : P → L.K} : 0 < ε → IsSmooth L.ω ε φ →
    φ ∈ Submodule.span L.K ((fun θ y => L.const (θ y).val) '' {θ | L.Contains θ})
  eq_zero {f} : f ∈ L.rational ψ → (∀ θ, L.Contains θ → L.value θ f = 0) → f = 0
  series_character : ∀ᶠ g in 𝓝 1, ∀ y, L.series g (L.character ψ y) = L.character ψ (localAut Y (L.res g) y)
  conj : ∀ᶠ g in 𝓝 1, ∀ c, (L.IsCocycle ψ c → L.IsCocycle ψ (L.conj g c)) ∧
    (L.IsRationalCocycle ψ c → L.IsRationalCocycle ψ (L.conj g c))

def RationalFrameExists₂ [IsTopologicalGroup P] : Prop :=
  ∃ B : L.Frame ψ, ∀ θ, L.Contains θ → (ψ * θ) B.y ≠ 1 → ∀ n ∈ torelli Y,
    L.value θ (∑ k, B.c k (n (B.z k))) = L.const ((((ψ * θ) B.y).val - 1) ^ 2 * memberTrace (ψ * θ) n)

def ClassesExtend : Prop := ∀ β : P → ℂ_[p], IsCharacter ψ.ker β → IsEigenclass ψ β →
  ∃ c, L.IsCocycle ψ c ∧ ∀ y ∈ ψ.ker, constantCoeff (c y) = algebraMap _ L.K (β y)

def OperatorsKeepFiltration : Prop := ∀ D c (β β' : P → ℂ_[p]), L.IsOperator ψ D → L.IsCocycle ψ c →
  (∀ y ∈ ψ.ker, constantCoeff (c y) = algebraMap _ L.K (β y) ∧ constantCoeff (D c y) = algebraMap _ L.K (β' y)) →
  β ∈ weightZero (localAut Y) ψ.ker → β' ∈ weightZero (localAut Y) ψ.ker

end Leaf
end MainClauses.AnabelianReciprocity.ProP.Two
