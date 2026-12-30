import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.Exponents
import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.EtaMultiplier
import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.OddEigenform

namespace FiniteCoverTheory.Rational
open Statement RankTwoForms.Statement UpperHalfPlane

theorem dictionary : AutomorphicFormDictionary where
  maass _ n _ r f _ h := have := NeZero.of_pos n
    OnGroup.hasAdelicForm (Φ := (turn 0 (f ∘ ofComplex) · .I)) (by simpa using maass_onGroup (s := .I * r) (by simpa [mul_pow] using h))
  holomorphic _ n _ w f _ h := have := NeZero.of_pos n
    OnGroup.hasAdelicForm (Φ := (turn (w + 1) (f ∘ ofComplex) · .I)) (by simpa using holomorphic_onGroup h)

theorem isAlgebraic {f : Eigenform ℚ} {w : ℕ} (h : ∀ σ, HasExponents f.φ σ (w / 2) (-(w / 2))) : Statement.IsAlgebraic f w :=
  fun σ => ⟨w, le_rfl, 0, w.zero_le, by convert h σ using 1 <;> push_cast <;> ring⟩

theorem exists_maass : ∃ μ f a, IsMaassEigenform (1 : DirichletCharacter ℂ 1) μ f a := by
  obtain ⟨f, a, h⟩ := Automorphic.Plain.eigenformExists
  obtain ⟨μ, l⟩ := h.laplace
  have one (x) : (1 : DirichletCharacter ℂ 1) x = 1 := MulChar.one_apply (isUnit_of_subsingleton _)
  refine ⟨μ, f, a, ⟨h.smooth, l, by simpa only [one, one_mul] using h.invariant, h.growth, h.cuspidal⟩, h.ne_zero, fun p P _ z => ?_⟩
  refine .trans ?_ (congrFun (h.eigen p P.pos) z)
  simp [Maass.Statement.hecke, P.divisors, P.ne_one.symm, one, P.ne_zero]

theorem examples : Examples where
  maass := exists_maass
  delta := by
    obtain ⟨f, a, e, h⟩ := isRoot_delta.exists_eigenform
    exact ⟨f, a, by simpa using e, by rwa [map_one] at h⟩
  eta := ⟨_, isRoot_eta.exists_eigenform⟩
  no_legs := by
    obtain ⟨f, a, -, h⟩ := isRoot_eta.exists_eigenform
    exact (dictionary.holomorphic _ (by simp) _ 0 f a h).imp fun _ e => isAlgebraic e.1
  legs := by
    obtain ⟨f, a, -, h⟩ := isRoot_delta.exists_eigenform
    obtain ⟨f, e, -⟩ := dictionary.holomorphic _ (by simp) _ 11 f a h
    refine ⟨f, isAlgebraic e, fun k => f.ne_zero (funext fun g => ?_), e⟩
    obtain ⟨_, ⟨⟩, _, ⟨⟩, k⟩ := k (algebraMap ℚ ℂ)
    have := ((e _).casimir g).symm.trans (k.casimir g)
    norm_num [-neg_mul] at this; exact this

end FiniteCoverTheory.Rational
