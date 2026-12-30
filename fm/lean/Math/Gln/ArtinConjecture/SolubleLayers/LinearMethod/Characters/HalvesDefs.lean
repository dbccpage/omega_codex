import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisFormsDefs
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open Filter
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {G Λ : Type} [CommGroup G] [TopologicalSpace G] [T1Space G] [CommRing Λ]
  [IsLocalRing Λ]

variable (Λ) in
def locUniv (π : K.fixingSubgroup →ₜ* G) : MatRep K.fixingSubgroup Unit (Iwasawa Λ G) := .ofChar ((Iwasawa.univChar Λ G).comp π.toMonoidHom)

abbrev cl {R : Type} [NormedCommRing R] [Algebra (Blk.Unr p) R] [Blk.Coef p R] (δ : Kˣ →ₜ* Rˣ) (z : K.fixingSubgroup → R) : Blk.H δ :=
  Blk.ofGal _ fun g _ => z g

open Classical in
structure Halves {Fr : Blk.Frame K} (D : Blk.Bd Fr) (E : Edge p G) (π : K.fixingSubgroup →ₜ* G) (j : Blk.Unr p →+* Λ) where
  n : ℕ
  z : Fin n → K.fixingSubgroup → Iwasawa Λ G
  m : Emb p K → Fin n → E.𝔸 Λ
  c : Emb p K → K.fixingSubgroup →₀ E.𝔸 Λ
  memCocycleFam : ∀ l, (fun g _ => z l g) ∈ (locUniv Λ π).cocycleFam (Iwasawa Λ G) ∅ (Iwasawa Λ G)
  over_m : ∀ σ l, (m σ l).IsOver
  over_c : ∀ σ g, (c σ g).IsOver
  comm : ∀ σ, ∀ g ∈ (c σ).support, g ∈ commutator K.fixingSubgroup
  dual : ∀ σ τ, ∑ l, m τ l * C.Gal.val (c σ) (algebraMap _ _ ∘ z l) = if σ = τ then 1 else 0
  det : ∃ d : (Option (Emb p K) → K.fixingSubgroup) → Iwasawa Λ G, C.Gal.IsLocDet (Iwasawa Λ G) (locUniv Λ π) d ∧ ∃ e : (Iwasawa Λ G)ˣ,
    ∀ g, C.Gal.app (algebraMap _ (E.𝔸 Λ) ∘ d) (Option.elim' (.single g 1) c) = algebraMap _ _ (e.1 * (Iwasawa.of Λ (π g) - 1))
  val : ∀ (F : Type) [NormedField F] [NormedAlgebra (PadicAlgCl p) F] [CompleteSpace F] [IsUltrametricDist F] (ι : Λ →+* F), IsPoint ι →
    (∀ a, ι (j a) = algebraMap (PadicAlgCl p) F a) → ∀ᶠ χ in E.near F, ∀ δ : Kˣ →ₜ* Fˣ, (∀ x, δ x = χ (onUnits π x)) → ∀ σ,
      cl δ (fun g => ∑ l, E.val ι (m σ l) χ * ev ι (z l g) χ) = D.h δ σ

end ArtinSoluble.L.CharacterCase
