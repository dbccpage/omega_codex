import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LieTheory.RowDeterminants.ShiftedDiagonal

open Complex Matrix Set

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliPolynomiality
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet RamanujanSelberg GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def AA (a b : Fin n) : W 𝕜 n := ComplexifiedBasisField b a + if a = b then al (((n : ℂ) - 1) / 2 - a.val) else 0

theorem cap_val (u : ℂ) (f : V 𝕜 n) (g : GL (Fin n) 𝕜) :
    capelli (MonoidHom.id _) u f.1 g = evalOperator f g (rdt fun a b => AA a b + if a = b then al u else 0) := by
  refine (rowDet_val_apply_eq_sum_perm _ (fun σ b h x => elementaryLieDerivative (MonoidHom.id _) (σ b) b h x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * h x else 0) ?_ f g).symm
  intro σ a f
  funext y
  change evalOperator f y (AA a (σ a) + if a = σ a then al u else 0) = _
  unfold AA
  by_cases h : σ a = a
  · rw [if_pos h, if_pos h.symm, if_pos h.symm, map_add, map_add, evl_Ed_eq_dE, evl_al_eq_mul, evl_al_eq_mul]; ring
  · rw [if_neg h, if_neg (Ne.symm h), if_neg (Ne.symm h), add_zero, add_zero, add_zero, evl_Ed_eq_dE]

theorem main : PartialDerivativeRulesOnGroup → ArchimedeanModels.St_pol → CapelliOperatorPolynomial := by
  intro _ hp 𝕜 _ n F hF
  let f : V 𝕜 n := ⟨F, hF⟩
  refine ⟨fun u => ?_, fun g => ?_⟩
  · have : capelli (MonoidHom.id _) u F = ((rdt fun a b => (AA a b + if a = b then al u else 0 : W 𝕜 n)).1 f).1 :=
      funext fun g => cap_val u f g
    rw [this]
    exact (((rdt fun a b => (AA a b + if a = b then al u else 0 : W 𝕜 n)).1 f)).2
  · obtain ⟨C, hC, h⟩ := hp (W 𝕜 n) n AA
    refine ⟨fun j => evalOperator f g (C j), by change evalOperator f g (C n) = F g; rw [hC]; rfl, fun u => ?_⟩
    rw [cap_val u f g, h (al u) (fun a b => Algebra.commutes u _), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [al, ← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul]

end GeneralLinearForms.Proofs₂.CapelliPolynomiality
