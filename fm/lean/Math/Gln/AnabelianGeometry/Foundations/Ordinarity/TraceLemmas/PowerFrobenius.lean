import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem iterate_smul_of_isAutActionOnForms {k F : Type u} [Field k] [Field F] [Algebra k F] (σ : ConstantPreservingAut₃ k F)
    (P : KaehlerDifferential k F →+ KaehlerDifferential k F) (hP : IsAutActionOnForms σ P) (n : ℕ)
    (f : F) (ω : KaehlerDifferential k F) :
    (⇑P)^[n] (f • ω) = (ConstantPreservingAutPowers.pow σ n).σ f • (⇑P)^[n] ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hP.smul]
    rfl

theorem iterate_actionOnForms_d {k F : Type u} [Field k] [Field F] [Algebra k F] (σ : ConstantPreservingAut₃ k F)
    (P : KaehlerDifferential k F →+ KaehlerDifferential k F) (hP : IsAutActionOnForms σ P) (n : ℕ)
    (f : F) : (⇑P)^[n] (dd (k := k) f) = dd (k := k) ((ConstantPreservingAutPowers.pow σ n).σ f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hP.d]
    rfl

theorem formActionPow_holds (q : ℕ) : FormActionPow.{u} q := by
  intro k F _ _ _ _ _ _ _ _ _ _ _ _ m P hP i hi
  refine ⟨(AddMonoidHom.mk' (⇑P)^[i] (iterate_map_add P i)), ⟨?_, ?_⟩, fun ω => rfl⟩
  · intro f ω
    exact iterate_smul_of_isAutActionOnForms m.pi P hP i f ω
  · intro f
    exact iterate_actionOnForms_d m.pi P hP i f

end O
end PadicSections
