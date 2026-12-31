import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Series
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.MonoidAction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K]

theorem lim_zero (P : Par N) (f : Crit K P.s P.𝒱) (F : AffinoidPoint K N → ℂ_[p]) (T : ℕ → Finset (GL (Fin N) K × (NormalClosureIntegers K)[X]))
    (a : ℕ → GL (Fin N) K × (NormalClosureIntegers K)[X] → ℂ_[p]) (ha : ∀ n t, a n t ∈ CritCl.NormalClosureCoefficientField K)
    (lim : ∀ ε > (0 : ℝ), ∃ n, ∀ ω, ‖F ω - ∑ t ∈ T n, a n t * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1)‖ ≤ ε)
    (z : ∀ (n : ℕ) (ω : AffinoidPoint K N) (x : GL (Fin N) K), x ∈ iwahoriSubgroup₈ K N → ω.w = n → ω.y = mats x.val → F ω = 0) :
    ∀ ω, F ω = 0 := by
  have hp : 2 < p := BoundaryVector.two
  have mem (x : GL (Fin N) K) : P.cut x ∈ CritCl.NormalClosureCoefficientField K := by
    unfold Par.cut; split_ifs with m
    · rw [algHom_apply]; exact prod_mem fun σ _ => zpow_mem (CritCl.emb_mem ..) _
    · exact zero_mem _
  have cl (n : ℕ) (t : GL (Fin N) K × (NormalClosureIntegers K)[X]) : CritCl.IsUniformLimitOn P.s P.𝒱 (cmType K !P.s) (fun _ => True)
      fun ω : AffinoidPoint K N => a n t * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1) := by
    by_cases m : idOrInverseTranspose P.o t.1 ∈ iwahoriSubgroup₈ K N
    · have act := CritCl.IsUniformLimitOn.act hp (iwahori_le_monoid m) (f.le_cl fun _ => True).2 (fun _ _ => trivial)
        (CritCl.pw_prod_lin_mem_multiplierSubring hp (iwahori_le_monoid m) _)
      exact (CritCl.const_mem (mul_mem (ha n t) (mem t.1)) _ (act.smul t.2)).congr fun ω _ => by
        simp only [Par.coef]; ring
    · exact CritCl.IsUniformLimitOn.zero.congr fun ω _ => by simp [Par.coef, Par.cut, m]
  have hF : CritCl.IsUniformLimitOn P.s P.𝒱 (cmType K !P.s) (fun _ => True) F := .lim fun ε e => by
    obtain ⟨n, h⟩ := lim ε e
    exact ⟨_, CritCl.IsUniformLimitOn.sum (T n) (cl n), fun ω _ => h ω⟩
  obtain ⟨B, hB⟩ := hF.bdd hp
  obtain ⟨k, hk⟩ := (((CritCl.tend (p := p)).mul_const B).eventually_le_const (u := 1) (by simp)).exists
  obtain ⟨g, hg⟩ := Crit.exists_of_cl (s := P.s) (𝒱 := P.𝒱) (φ := fun ω => (p : ℂ_[p]) ^ k * F ω)
    (fun ω => (norm_mul_le_of_le ((norm_pow _ _).trans (by rw [CritCl.np])).le (hB ω trivial)).trans hk)
    (CritCl.const_mem (pow_mem (natCast_mem _ p) k) _ hF)
  have g0 : g = 0 := RatioSeries.eq_zero hp 0 0 0 fun n ω x m hw hy => by
    rw [hg, z n ω x (lev_le m) (by simpa using hw) hy, mul_zero]
  intro ω
  have := hg ω
  rw [g0, Crit.zero_apply, eq_comm] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ CritCl.p0)

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
