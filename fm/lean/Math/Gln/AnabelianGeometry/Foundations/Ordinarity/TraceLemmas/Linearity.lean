import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

private lemma iter_add {M : Type*} [AddCommMonoid M] (C : M →+ M) :
    ∀ (i : ℕ) (x y : M), (⇑C)^[i] (x + y) = (⇑C)^[i] x + (⇑C)^[i] y
  | 0, x, y => rfl
  | i + 1, x, y => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      map_add, iter_add C i]

private lemma iter_semi {k F : Type u} [Field k] [Field F] [Algebra k F] {q : ℕ}
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier q C) :
    ∀ (i : ℕ) (f : F) (x : KaehlerDifferential k F),
      (⇑C)^[i] (f ^ (q ^ i) • x) = f • (⇑C)^[i] x
  | 0, f, x => by simp
  | i + 1, f, x => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ, pow_mul,
      hC.semi, iter_semi C hC i]

theorem twistedCartierLinear_holds (q : ℕ) : TwistedCartierLinear.{u} q := by
  intro k F _ _ _ _ _ _ _ _ g _ _ _ m C P b E hC hP hE
  refine ⟨{ toFun := fun ω => ⟨TwistedCartierOperator C P m.s b ω, hE ω ω.2⟩,
            map_add' := ?_, map_smul' := ?_ }, fun ω => rfl⟩
  · intro x y
    apply Subtype.ext
    simp only [TwistedCartierOperator, Submodule.coe_add, smul_add, map_add]
    exact iter_add C m.s _ _
  · intro c x
    apply Subtype.ext
    simp only [TwistedCartierOperator, SetLike.val_smul, RingHom.id_apply]
    have h1 : b • (c • (x : KaehlerDifferential k F)) = algebraMap k F c • (b • (x : KaehlerDifferential k F)) := by
      rw [algebraMap_smul, smul_comm]
    rw [h1, hP.smul, m.const, map_pow, iter_semi C hC, algebraMap_smul]

end O
end PadicSections
