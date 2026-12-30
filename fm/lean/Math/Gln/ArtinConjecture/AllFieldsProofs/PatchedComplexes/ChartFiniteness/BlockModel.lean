import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.ProPSubgroup
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.CompactInductionRetract
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockModelProP
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.BlockModelRank.FactorRank
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem blk_model (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (le : B.V ⊆ wild p _)
    (J : Subgroup (GA D.K M)) (hJ : IsCompactOpenSubgroupAt B.V J) : BlkModelAt D y 𝒜 B J := by
  obtain ⟨J', sub, hJ', pp, cop⟩ := exists_isProP_le_coprime_relIndex le hJ
  obtain ⟨g, hg⟩ := blockModelAt_of_isProP₂ D ok h𝒜 B le hJ' pp
  refine ⟨g, hg.mono fun i hi W W' κ tr r b s t e he m => ?_⟩
  have u₀ : IsUnit ((J'.relIndex J : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]; exact cop
  have u : IsUnit ((J'.relIndex J : ℕ) : R i.1) := by simpa using u₀.map (algebraMap ℤ_[p] (R i.1))
  obtain ⟨ι, ρ, h₁, -, h₃⟩ := compactInduction_retract hJ hJ' sub (R i.1) u
  have cont : Continuous (Subgroup.inclusion sub) := continuous_inclusion sub
  have tr' := (cont.tendsto' 1 1 (map_one _)).eventually tr
  have key := hi _ _ ((Rep.resFunctor (Subgroup.inclusion sub)).map κ) tr' r b s t e he m
  have eq : (compactInductionFunctor (R i.1) B.V J).map κ =
      ι W ≫ (compactInductionFunctor (R i.1) B.V J').map ((Rep.resFunctor (Subgroup.inclusion sub)).map κ) ≫ ρ W' := by
    rw [h₃, ← Category.assoc, h₁, Category.id_comp]
  refine ArtinAllFieldsProofs.RankAtFactorization.rankAt_map (blkFun D y 𝒜 B i)
    (f := (compactInductionFunctor (R i.1) B.V J').map ((Rep.resFunctor (Subgroup.inclusion sub)).map κ)) (ι W) (ρ W') ?_ ?_
  · exact eq
  · generalize blkFun D y 𝒜 B i = Φ at key ⊢
    generalize hr : r * g m = n at key ⊢
    generalize hx : quotientSpanPowMk (R i.1) (p : R i.1) b = x at key ⊢
    exact key

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
