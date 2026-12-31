import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Construction.InitialModel
import Gln.ArtinConjecture.SolubleLayers.Main.HeckeAlgebraModel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.SliceGluing
namespace ArtinSoluble.L
open Main
variable {B : ArtinGalois.Fam.Base} {Δ : Main.Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bl : Base B.p}

theorem Model.hasRho (M : Model G Bl) (h : ∀ a : M.Y.𝕋, a ≠ 0 → ∃ s : R.RepAt M.Y, s.φ a ≠ 0) : R.HasRho M.Y := by
  refine M.hecke.hasRho ?_ h
  rw [← sub_eq_zero, ← map_one (IsLocalRing.residue _), ← map_sub, IsLocalRing.residue_eq_zero_iff]
  intro u
  obtain ⟨b, e⟩ := (IsUnit.map M.eO u).exists_right_inv
  have k := M.seed.pro_p 0 _ (M.S.K_le_kF M.S.σ_mem_K) (by simp)
  rw [M.seed_eq] at k
  rw [map_sub, map_one] at e
  exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) k (show ‖b.1‖ ≤ 1 from b.2.2)).ne (by simpa using congrArg (‖·.1‖) e)

end ArtinSoluble.L
