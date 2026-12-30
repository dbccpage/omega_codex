import Gln.GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.HeckeSatakeComparison
import Gln.GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.ConvolutionSmoothing
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Close.Spectrum
open NumberField AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Family AutomorphicGLn.Family.Spectral
open RamanujanBound.Cusp (GA LatAt hasSatake_iff)
open RamanujanBound.Statement (matrixAt HasSatake)
open Grand.Cusp (IsForm)

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n : ℕ} {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)}

theorem hasSatake_projection {pr φ v α} (d : IsDecomposition F V n pr) (c : φ ∈ cusp k n) (s : HasSatake v (fun g => φ (toG g)) α) (σ) :
    HasSatake v (fun g => pr σ φ (toG g)) α := by
  refine hasSatake_iff.2 ⟨fun a m g => ?_, fun j => funext fun g => ?_⟩
  · have : right (toG (matrixAt v a)) φ = φ := funext fun g => by simpa [right] using s.1 a m (ofG g)
    exact (congrArg _ (map_mul ..)).trans (congrFun ((d.right σ _ φ c).symm.trans (congrArg _ this)) _)
  · have : ∑ A ∈ RamanujanBound.Lat.down j (.std _ _ n : LatAt n v), right (toG (matrixAt v A.rep)) φ = RamanujanBound.heckeValue v.asIdeal.absNorm α j • φ :=
      funext fun g => by simpa [right, RamanujanBound.Cusp.heckeOp] using congrFun ((hasSatake_iff.1 s).2 j) (ofG g)
    have := congrFun (congrArg (pr σ) this) (toG g)
    simp only [map_sum, map_smul, d.right σ _ φ c] at this
    simpa [right, RamanujanBound.Cusp.heckeOp] using this

theorem exists_projection (P : F.ImaginaryQuadraticCuspFormHypotheses) (A : Adelic.AdelicCuspFormHypotheses F V) (two : 2 ≤ n) {S α} {f : GA n k → ℂ} (c : IsForm S α f) (ne : f ≠ 0)
    (central : ∀ f, IsForm S α f → ∀ t g, f (Grand.Cusp.scale t * g) = f g) : ∃ σ, ∀ v ∉ S, F.α σ v = Finset.univ.val.map (α v) := by
  have : NeZero n := .of_gt two
  obtain ⟨φ, c, ne, form⟩ := exists_smooth c ne central
  obtain ⟨pr, d⟩ := A.decomposition n two
  obtain ⟨σ, ne⟩ : ∃ σ, pr σ φ ≠ 0 := by
    by_contra! z
    obtain ⟨t, p, e⟩ := petersson_self_pos two c ne
    have z : toL2 φ = 0 := (hasSum_toL2_projection d c).unique (by simp [z])
    rw [petersson_eq c c, z, inner_zero_left] at e
    exact p.ne (mod_cast e)
  have m := (d.mem σ φ c).2
  refine ⟨σ, fun v o => ?_⟩
  have s := hasSatake_projection d c (form.satake v o) σ
  exact params_eq s ne ((P.card_α σ v).trans ((A.meaning n σ).rank ((Submodule.ne_bot_iff _).2 ⟨_, m, ne⟩)))
    fun j => (A.meaning n σ).hecke v j _ m (fixed s.1)

end FormsAsCovers.Close.Spectrum
