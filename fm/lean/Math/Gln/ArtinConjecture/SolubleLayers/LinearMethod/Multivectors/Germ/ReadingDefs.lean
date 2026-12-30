import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Summands.KernelMatrix
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors.GermScalars
open Loc
open Op hiding Level
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {S : Set (RamanujanSelberg.Pl K)} {Z : Zeta F N 𝔰.𝔭 X} {Λ : ∀ v, Line (𝒦 v) N}

variable (U S Z Λ) in
structure Good (k : Kern K 𝒦 𝒱) : Prop where
  zeta : ∃ T : Set (RamanujanSelberg.Pl K), T.Finite ∧ IsZeta X (1 : U →* ℂ_[p]ˣ) T k
  span : ∀ e : Kern K 𝒦 𝒱 →L[ℂ_[p]] ℂ_[p], (∀ (A : Op.Aux p K) f t, S ⊆ A.S → IsFun p A.S f → e (kerOf (1 : U →* ℂ_[p]ˣ) Z A f t) = 0) → e k = 0
  line : ∀ w s (g : (Λ w).J), kernelTranslate X s (atP X w g) k = ((Λ w).ϰ g : ℂ_[p]) • k

variable {A : Type} [CommRing A] [Algebra ℂ_[p] A]

variable (X 𝒱 hU) in
def level (ϰ : U →* Aˣ) : Op.Level K N A (AllEmbeddings 𝒦 → 𝒱.d) := ⟨U, hU,
  { toFun u := (ϰ u : A) • (algebraMap ℂ_[p] A).mapMatrix (X.rep 𝒱 u)
    map_one' := by simp
    map_mul' u v := by rw [smul_mul_smul_comm]; simp }⟩

def trace (t : Finset U) (ϰ : U →* Aˣ) (k : Kern K 𝒦 𝒱) : Ker K N A (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) :=
  fun τ a a' => ∑ u ∈ t, (ϰ u : A) • (k τ a (a' * u)).map (algebraMap ℂ_[p] A)

end ArtinSoluble.L.Multivectors.GermScalars
