import Gln.ArtinConjecture.GaloisFields.Analysis.ResidueExpansion.ResidueTerms
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.ResidueExpansion
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MultivariateResidueExpansion

theorem main {m k₀ : ℕ} (d : Dat m k₀) :
    ∫ t : Fin m → ℝ, d.Ψ (fun a => (d.κ : ℂ) + t a * I) /
        ∏ a, ∏ b, (if d.E a b then (d.κ : ℂ) + t a * I - d.p b else 1) =
      ∑ μ : Fin m → Option (Fin k₀), if (∀ a b, μ a = some b → d.E a b) then
        (2 * Real.pi : ℂ) ^ (Finset.univ.filter fun a => (μ a).isSome).card *
          ∫ t : {a // μ a = none} → ℝ,
            (fun u : Fin m → ℂ => d.Ψ u / ∏ a, ∏ b, if d.E a b ∧ μ a ≠ some b then u a - d.p b else 1)
              (fun a => if h : μ a = none then (d.κ' : ℂ) + t ⟨a, h⟩ * I
                else d.p ((μ a).get (Option.ne_none_iff_isSome.1 h)))
        else 0 := by
  have h1 : (∫ t : Fin m → ℝ, d.Ψ (fun a => (d.κ : ℂ) + t a * I) /
        ∏ a, ∏ b, (if d.E a b then (d.κ : ℂ) + t a * I - d.p b else 1)) = d.WeightedIteratedIntegral (fun _ => none) := by
    rw [Dat.WeightedIteratedIntegral]
    have hw : ∏ a : Fin m, d.wt a none = 1 := Finset.prod_eq_one fun a _ => rfl
    rw [hw, one_mul]
    show _ = ∫ t, d.fn (fun _ => none) t ∂(volume : Measure (Fin m → ℝ))
    congr 1
    funext t
    show _ = d.Ψ (fun a => (d.κ : ℂ) + t a * I) / ∏ a, d.den a none ((d.κ : ℂ) + t a * I)
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    unfold Dat.den
    refine Finset.prod_congr rfl fun b _ => ?_
    simp
  rw [h1, d.iterAll]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [if_pos (show Dat.compat (fun _ => none) μ from fun a h => absurd rfl h), Dat.WeightedIteratedIntegral]
  dsimp only
  rw [d.wt_prod, d.int_sub]
  split_ifs <;> simp

end ArtinGaloisProofs.MultivariateResidueExpansion

theorem ArtinGalois.AutomorphicHeckeAnalysis.Pl.xRes2_holds : ArtinGalois.AutomorphicHeckeAnalysis.Pl.RestrictedResidueExpansionClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Pl.RestrictedResidueExpansionClaim ArtinGalois.AutomorphicHeckeAnalysis.Pl.ResExp2
  intro m k₀ E p κ' κ A Ψ hinj hle hp hU hb
  obtain ⟨U, hUo, hsub, hd⟩ := hU
  exact ArtinGaloisProofs.MultivariateResidueExpansion.main ⟨E, p, κ', κ, A, Ψ, U, hinj, hle, hp, hUo, hsub, hd, hb⟩
