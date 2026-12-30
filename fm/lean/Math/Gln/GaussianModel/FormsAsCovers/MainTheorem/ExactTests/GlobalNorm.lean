import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Homogeneity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Statement

namespace FormsAsCovers.Summit.Exact
open Filter FormsAsCovers.Near FormsAsCovers.Tests FormsAsCovers.Tests.Space
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)

theorem Class.IsExact.light {P Y : Type} [Divisors P] [Divisors Y] {ζ : Class P} {V H Z κ m B} {σ : Y → P × ℝ} (h : ζ.IsExact V H Z κ m B) (v : ζ.IsValid m)
    (cV : IsConvex (-V)) (cH : IsConvex H) (cZ : IsConvex Z) (s : Pulls σ) : ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ R ≥ (1 : ℝ), R • T.H - (H + Z) ∘ σ ∈ T.Nef →
      ∀ᶠ j in atTop, NormOn T (fun _ => True) (MvPolynomial.rename (· ∘ σ) (ζ.line V j)) (B * R ^ (m + 1)) := by
  filter_upwards [s.rich (h _ _ .out), eventually_nef (Y := whole Y) (s cH), eventually_nef (Y := whole Y) (s cZ),
    v.push s (point_div (Pulls.fst.div (div_of_concave cV)) Infinity.True.unit_snd) le_sup_right] with T h nH nZ eq fit R one nef
  have pR := inv_pos.2 (one_pos.trans_le one)
  have above {u : P × ℝ → ℝ} (k : R • T.H - u ∘ σ ∈ T.Nef) : (Push.inert T σ pR).map ((Push.inert T σ pR).H - u ∘ Inert.out) ∈ T.Nef := by
    rw [map_sub, Push.map_H]; simpa only [smul_sub, inv_smul_smul₀ (inv_pos.1 pR).ne'] using! T.Nef.smul_mem pR.le k
  refine Eventually.mono (h _ pR ((Push.inert T σ pR).fit_directImage fit) 1 le_rfl (by rw [one_smul]; exact above (by convert add_mem nef nZ using 1; ext; dsimp; ring)) 1 le_rfl
    (by rw [one_smul]; exact above (by convert add_mem nef nH using 1; ext; dsimp; ring))) fun j h c χ t M _ => ?_
  have : _ ≤ _ * T.mass M := (congrArg (|· M|) (eq j pR t)).ge.trans (h (Push.isTest.2 t) trivial)
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, inv_pow, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at this
  rw [line, ← pull_poly, pull_pull]; exact this.trans_eq (by ring)

end FormsAsCovers.Summit.Exact
