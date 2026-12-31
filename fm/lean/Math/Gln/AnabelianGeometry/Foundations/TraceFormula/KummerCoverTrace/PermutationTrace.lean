import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PermutationTraceCharacterSum

theorem trace_funLeft_eq_card_fixedPoints {R X : Type} [Field R] [Fintype X] [DecidableEq X] (π : X → X) :
    LinearMap.trace R (X → R) (LinearMap.funLeft R R π) =
      ((Finset.univ.filter fun x => π x = x).card : R) := by
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R X), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    LinearMap.funLeft_apply, Pi.single_apply]
  rw [Finset.sum_boole]

theorem sum_character_eq_zero_of_apply_ne_one {G R : Type} [Group G] [Fintype G] [Field R] (ch : G →* Rˣ) (g0 : G)
    (h : (ch g0 : R) ≠ 1) : ∑ g, (ch g : R) = 0 := by
  have e : ∑ g, (ch g : R) = (ch g0 : R) * ∑ g, (ch g : R) := by
    rw [Finset.mul_sum]
    exact (Fintype.sum_equiv (Equiv.mulLeft g0) _ _ (fun g => by simp)).symm
  have : ((ch g0 : R) - 1) * ∑ g, (ch g : R) = 0 := by rw [sub_mul, one_mul, ← e, sub_self]
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) h
  · exact h1

theorem trace_eq_trace_restrict_of_intertwining {R M V : Type} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup V]
    [Module R V] (e : M →ₗ[R] V) (he : Function.Injective e) (U : Submodule R V)
    (hU : Set.range e = (U : Set V)) (T : Module.End R M) (B : Module.End R V)
    (hB : ∀ x ∈ U, B x ∈ U) (hT : ∀ x, e (T x) = B (e x)) :
    LinearMap.trace R M T = LinearMap.trace R U (B.restrict hB) := by
  have hmem : ∀ x, e x ∈ U := fun x => by
    rw [← SetLike.mem_coe, ← hU]; exact ⟨x, rfl⟩
  let f : M →ₗ[R] U := e.codRestrict U hmem
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h => he (congrArg Subtype.val h), fun u => ?_⟩
    have : (u : V) ∈ Set.range e := by rw [hU]; exact u.2
    obtain ⟨x, hx⟩ := this
    exact ⟨x, Subtype.ext hx⟩
  let φ : M ≃ₗ[R] U := LinearEquiv.ofBijective f hbij
  have hc : B.restrict hB = φ.conj T := by
    apply LinearMap.ext
    intro u
    obtain ⟨x, rfl⟩ := φ.surjective u
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change B (e x) = e (T x)
    rw [hT]
  rw [hc, LinearMap.trace_conj']

end PermutationTraceCharacterSum
end G
end PadicSections
