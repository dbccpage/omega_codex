import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilGroup
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisFormsDefs
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {Λ : Type} [CommRing Λ] [Algebra (Unr p) Λ] {N : ℕ}

open Classical in
def Generates (χ : K.fixingSubgroup →* Λˣ) (z : Fin N → Emb p K → K.fixingSubgroup → Λ) (v : Fin N → Λ) : Prop :=
  ∃ d : (Option (Emb p K) → K.fixingSubgroup) → Λ, C.Gal.IsLocDet Λ (.ofChar χ) d ∧
    (∀ w : weil K, χ (weilToGalois w) - algebraMap (Unr p) Λ ⟨_, Subalgebra.algebraMap_mem _ (cyc w.1 : ℤ_[p])⟩ ∈ (Ideal.span (Set.range d)).radical) ∧
    ∃ e : Λˣ, ∀ i g, e * (Matrix.of fun a b => Option.elim' (fun x => (χ x : Λ) - 1) (z i) b (g a)).det = v i * d g

end ArtinSoluble.L.Blk
