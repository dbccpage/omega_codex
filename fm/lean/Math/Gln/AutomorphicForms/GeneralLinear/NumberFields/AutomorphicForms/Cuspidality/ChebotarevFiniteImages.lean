import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.LabelledModel

open NumberField Filter

namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted

theorem s_extra : St_extra := fun t => by
  obtain ⟨M, P, L, _, _, Θ, N, hE, hA, hι, h⟩ := Link.LFunctionPoles₂.labelled t
  refine ⟨M, P, fun K _ _ φ ψ d e a b s => ?_, fun K _ _ d ρ s => FiniteCoverTheory.Main.no_legs hE hA hι (M.H K) d ρ (M.isOpen K) fun g u x e => s g⁻¹ (Complex.log u) x ?_,
    fun K _ _ => .of_forall fun v u f => ?_⟩
  · obtain ⟨Λ, c, -, fr⟩ := h K
    funext u
    obtain ⟨u, rfl⟩ := c.surjective u
    exact ModelCorollaries.Statement.chebotarev (Λ := Λ) (a.comp c.toMonoidHom c.continuous) (b.comp c.toMonoidHom c.continuous) (s.mono fun v s w f => s _ ((fr v w).1 f)) u
  · rw [e, inv_inv, eW, show expUnit₃ (Complex.log u) = u from Units.ext (Complex.exp_log u.ne_zero)]
  · obtain ⟨Λ, c, e, fr⟩ := h K
    obtain ⟨w, rfl⟩ := c.surjective u
    rw [e]
    exact ((fr v w).2 f).pos

end GeneralLinearForms.Cuspidal
