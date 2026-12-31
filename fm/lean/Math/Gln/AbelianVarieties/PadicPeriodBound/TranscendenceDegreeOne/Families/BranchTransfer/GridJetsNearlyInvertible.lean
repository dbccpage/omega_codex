import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.ThinMap

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Tb
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
def XiQ : Prop := AllJ fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ c _ _ _ _ _ r _ _} _ 𝒥 _ => ∀ p o a, Fil' p o r.a a → ∀ ι, c.S.AsymptoticMatrixCondition (xi 𝒥.D p o r.a ι a)
theorem thn (X : XiQ) (T : MoveTrivialOffSmallPart) : ThinMapOnBranches := fun k A dg 𝒮 𝒮₁ => (X k A dg 𝒮 𝒮₁).mono fun _ X _ _ _ _ K _ _ δ _ _ _ c e₁ e₂ e₃ e₄ e₅ _ _ N e d₁ d₂ d₃ d₄ s _ _ _ _ r i _ 𝒥 H d₅ p o a F G => by
  have q := X _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e d₁ d₂ d₃ d₄ s _ _ _ _ r i _ 𝒥 H d₅ p o a F
  refine ⟨Ψa 𝒥 p o r.a, fun _ _ _ => rfl, fun ι => ⟨q ι, fun x f => ?_⟩, fun v e u M x₀ x η z t d U h hz => ?_⟩
  · have V := val_xi (ι := ι) 𝒥 q
    exact ⟨V.2 x f, fun t ⟨θ, R⟩ => ⟨(R.val G V.1).1, val_uniq (V.2 _ ((R.fam G).2 f)) (R.mv_val V.1 (V.2 x f))⟩⟩
  · obtain ⟨θ, z₀, b, V, l⟩ := h o _ i d (𝒥.J.jet o).1
    have f : Fam a x := by
      obtain ⟨f, t, q', rfl⟩ := U
      exact (c.bk.into _ _ _ ((c.bk.up _ _ _ f.1 G q').1 V)).1
    refine le_trans (le_of_eq ?_) ((thin 𝒥 T q (t.1.mono fun j h u => h (.inr u)) U V b f hz).trans l)
    refine congrArg (fun τ => dist (c.S.op (sM 𝒥.D p o r.a (M := P v) τ) z) z) (funext₂ fun j _ => ((affineActionMatrix_map _ _).trans (congrArg _ (Aff.ext ?_ ?_))).symm)
    · exact Matrix.map_one _ (map_zero _) (map_one _)
    · refine Matrix.ext fun y x => ?_
      change MvPolynomial.C ((∑ α, _ : Matrix _ _ _) y x) = (∑ α, _ : Matrix _ _ _) y x
      simp only [Matrix.sum_apply, map_sum, single_apply, apply_ite MvPolynomial.C, map_zero]

end TranscendenceDegreeOne.E.Tb
