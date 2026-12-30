import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.LocalHeckeAction
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.LevelPart
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckePolynomialIdentity
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas

section ops
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

theorem opHT_mem_blockAlgebra (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ) (g : BlockGeneratorIndex (AuxiliaryLevelPlace D n) B.b) :
    heckeGeneratorOperator ψP ψM i g ∈ BlockSymmetricOperatorAlgebra ψP ψM i := by
  obtain ⟨w, j | j⟩ := g
  · exact Algebra.subset_adjoin ⟨Sum.inl (w, ⟨j.val + 1, by omega⟩), rfl⟩
  · exact Algebra.subset_adjoin ⟨Sum.inr (w, ⟨j.val + 1, by omega⟩), rfl⟩

theorem evH_mem_blockAlgebra (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ) (F : List (GeneratorWordTerm (AuxiliaryLevelPlace D n) B.b)) :
    evH ψP ψM i F ∈ BlockSymmetricOperatorAlgebra ψP ψM i := by
  unfold evH
  refine Subalgebra.list_sum_mem _ fun y hy => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
  refine Subalgebra.smul_mem _ (Subalgebra.list_prod_mem _ fun z hz => ?_) _
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hz
  exact opHT_mem_blockAlgebra ψP ψM i g
end ops

theorem assemble : IdPhiN2 := by
  intro hL hW hI hOps hF44 hFin hHH B D c W0 n 𝔞 hp hk
  obtain ⟨c1, hc1⟩ := hL hOps hF44 B D c W0 n 𝔞 hp hk
  obtain ⟨c2, hc2⟩ := hI hOps hFin hHH B D c W0 n 𝔞 hp hk
  refine ⟨max c1 c2, fun cc hcc πU hπ ψU ψP ψM ψΥ hU hP hM hΥ i => ?_⟩
  have : Finite (AuxiliaryLevelPlace D n) := (ArtinGaloisProofs.NebentypusDeterminant.in_finite (D := D) n).to_subtype
  obtain ⟨M, K, F, G, hker, hsum⟩ := hW (AuxiliaryLevelPlace D n) B.b
  refine ⟨K, fun k => evH ψP ψM i (F k), fun k => evH ψP ψM i (G k),
    fun k => ⟨evH_mem_blockAlgebra _ _ _ _, evH_mem_blockAlgebra _ _ _ _⟩,
    hc1 cc (le_of_max_le_left hcc) πU hπ ψU ψP ψM ψΥ hU hP hM hΥ i K F G hker,
    fun y hy h0 => hc2 cc (le_of_max_le_right hcc) πU hπ ψU ψP ψM ψΥ hU hP hM hΥ i M K F G hsum y hy h0⟩

end ArtinGaloisProofs.HeckePolynomialIdentity
