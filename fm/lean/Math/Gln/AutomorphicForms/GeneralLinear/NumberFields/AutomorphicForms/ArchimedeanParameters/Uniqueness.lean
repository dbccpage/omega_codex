import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Exponents
import Gln.GaussianModel.FiniteCovers.MainTheoremPart03

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top

theorem archimedeanParameterUniqueness_holds : ArchimedeanParameterUniqueness := fun ⟨w1, w2, w3⟩ sh api K _ _ A A' a a' τ γ wa => by
  replace api := api K
  obtain ⟨s, κ, inj, cj, hκ, l, -⟩ := w3 K K
  have wκ : IsWeaklyAutomorphic (ch κ) := IsUnimodularCuspidalOff.wa ⟨hκ, fun v _ _ hz => Multiset.mem_singleton.1 hz ▸ (s_chr K).norm κ hκ v⟩
  have e0 : eW 0 = 1 := by rw [eW, show expUnit₃ 0 = 1 from Units.ext exp_zero, map_one]
  have sq (B : (K →+* ℂ) → Sys K → RealWeilGroup → ℂ) (b : IsArch B) (τ) (r : ComplexEmbedding.IsReal τ) (u ζ) (e : u ^ 2 = eW ζ) : B τ (ch κ) u * B τ (ch κ) u = LanglandsGroupStatements.ex (s τ) ζ := by
    obtain ⟨Y, hY, -⟩ := api.full _ wκ
    have c := b.char τ Y _ hY r
    have o : Y.rank = 1 := by
      obtain ⟨ρ, -, -, t⟩ := c
      have := (t 1).trans ((congrArg _ e0.symm).trans (b.inf τ _ _ 0 wκ l))
      simpa [tx, LanglandsGroupStatements.ex] using this
    rw [o] at c
    obtain ⟨ρ, -, -, t⟩ := c
    have := b.inf τ _ _ ζ wκ l
    rw [show FiniteCoverTheory.toWeil (expUnit₃ ζ) = u * u from e.symm.trans (sq u)] at this
    simpa [← t, trace, mul_apply, tx] using this
  have mom (u ζ) (o : Outer u) (e : u ^ 2 = eW ζ) (k : ℕ) : ∀ γ, IsWeaklyAutomorphic γ → ∑ τ with ComplexEmbedding.IsReal τ, LanglandsGroupStatements.ex (s τ) ζ ^ k * (A τ γ u - A' τ γ u) = 0 := by
    induction k with
    | zero =>
      intro γ wa
      obtain ⟨μ, h, c⟩ := a.gamma γ wa
      obtain ⟨μ', h', c'⟩ := a'.gamma γ wa
      obtain rfl := (sh K γ μ).1 _ ((sh K γ _).2 api wa c) ((sh K γ _).2 api wa c')
      have := congrFun (h.unique h') u
      rw [Finset.sum_filter_of_ne fun τ _ n => by_contra fun r => n (by rw [a.off τ γ u wa r o, a'.off τ γ u wa r o, sub_self, mul_zero])]
      simpa [sub_eq_zero] using this
    | succ k ih =>
      intro γ wa
      have t (γ) := ((cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr K).tw ∅ γ κ hκ).1
      refine Eq.trans (Finset.sum_congr rfl fun τ h => ?_) (ih _ (t _ (t _ wa)))
      rw [a.twist τ _ κ (t _ wa) hκ, a.twist τ _ κ wa hκ, a'.twist τ _ κ (t _ wa) hκ, a'.twist τ _ κ wa hκ]
      simp only [Pi.mul_apply, mul_assoc, sq A a τ (Finset.mem_filter.1 h).2 u ζ e, sq A' a' τ (Finset.mem_filter.1 h).2 u ζ e]
      ring
  obtain ⟨Y, hY, -⟩ := api.full γ wa
  ext w
  by_cases o : Outer w
  swap
  · obtain ⟨ζ, rfl⟩ := (w1 w).1 o
    obtain ⟨L, hL, -⟩ := (exact_transfers_aux_one K).2.2.1 Y γ hY.2
    exact (a.inf τ γ L ζ wa hL).trans (a'.inf τ γ L ζ wa hL).symm
  by_cases r : ComplexEmbedding.IsReal τ
  swap
  · rw [a.off τ γ w wa r o, a'.off τ γ w wa r o]
  have cU : Continuous expUnit₃ := Units.continuous_iff.2 ⟨continuous_exp, continuous_exp.inv₀ exp_ne_zero⟩
  have c : Continuous fun η : ℂ => w * eW ((η - QuaternionForms.WeilReal.pos w) / 2) := continuous_const.mul (FiniteCoverTheory.toWeil.continuous.comp (cU.comp (by fun_prop)))
  have := congrFun (Continuous.ext_on (s_ex.dense _ s inj) ((a.char τ Y γ hY r).continuous.comp c) ((a'.char τ Y γ hY r).continuous.comp c) fun η h => ?_) (QuaternionForms.WeilReal.pos w)
  · simpa [e0] using this
  obtain ⟨o', -, e⟩ := w2 w ((η - QuaternionForms.WeilReal.pos w) / 2) o
  refine sub_eq_zero.1 (vandermonde_moment_uniqueness.1 _ _ _ _ (fun x hx y hy n => h ?_) (fun k => mom _ _ o' e k γ wa) τ (by simpa using r))
  have re (x) (hx : ComplexEmbedding.IsReal x) : LanglandsGroupStatements.ex (s x) η = LanglandsGroupStatements.ex (s x) (QuaternionForms.WeilReal.pos w + 2 * ((η - QuaternionForms.WeilReal.pos w) / 2).re + Real.pi * I) := by
    have := congrArg re (cj x)
    rw [ComplexEmbedding.isReal_iff.1 hx] at this
    have z : (s x).re = 0 := by simp at this; linarith
    simp only [LanglandsGroupStatements.ex, z]
    congr 1
    simp
    left; ring
  exact (re x (by simpa using hx)).trans (n.trans (re y (by simpa using hy)).symm)

end GeneralLinearForms.Twisted
