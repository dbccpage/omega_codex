import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.UnipotentRadical.OppositeEntries

set_option linter.unusedSimpArgs false

open Matrix
open scoped Classical symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

theorem oppositeUnipotent_val₂ (H : Rel R n) (hrow : St_row) (W : WeylElementProperties R n) {d : Bool} (x : RadicalRoot d n → R) : (nb x).val = UnipotentElementMatrix x := by
  set σ : R := (-1 : R) ^ (Finset.univ : Finset (Fin n)).card with hσd
  have hσ : σ * σ = 1 := by rw [hσd, ← mul_pow]; simp
  have c1 : ∀ i, (ww R n).val * eM R i = (-σ) • (fM R i * (ww R n).val) := by
    intro i
    have := (W.cj Finset.univ i).1
    rw [if_pos (Finset.mem_univ i)] at this
    rw [this, neg_mul, smul_neg, neg_smul]
  have c2 : (ww R n).val * pM R n = σ • (pM R n * (ww R n).val) := by
    rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨i⟩⟩
    · have h1 : (ww R n).val = 1 := by
        rw [(W.val Finset.univ).1, Finset.univ_eq_empty]
        simp [pr]
      rw [h1, hσd, Finset.univ_eq_empty]
      simp
    · exact (W.cj Finset.univ i).2.2
  show ((ww R n) * nn x * (ww R n)⁻¹).val = _
  rw [Units.val_mul, Units.val_mul, nn_val H hrow, w_mul_unipotentMatrix _ σ hσ c1 c2, mul_assoc, Units.mul_inv, mul_one]

theorem main : St_rel → St_row → AllLeviEmbeddingProperties → AllWeylElementProperties → St_nn := by
  intro hrel hrow hmt hwi R _ n d
  have H := hrel R n
  have T := hmt R n
  have W := hwi R n
  exact
    { val := fun x => ⟨nn_val H hrow x, nn_inv H hrow x⟩
      mul := ⟨nn_zero H hrow, nn_mul H hrow⟩
      cj := fun x y => ⟨(cjE H x y).symm, cjF H x y⟩
      tri := fun x I J h => tri_of (lowering_one_nM_sub_one x) I J h
      det := fun x => Units.ext (by
        rw [GeneralLinearGroup.val_det_apply, nn_val H hrow, det_of (lowering_one_nM_sub_one x)]; rfl)
      mem := fun x => ⟨nn_mem H hrow x,
        (SpinorNormaliser R n d).mul_mem ((SpinorNormaliser R n d).mul_mem (W.mem d _) (nn_mem H hrow x)) ((SpinorNormaliser R n d).inv_mem (W.mem d _))⟩
      act := fun h x => Units.ext (by
        rw [Units.val_mul, Units.val_mul, nn_val H hrow, nn_val H hrow]; exact act_M H hrow T h x)
      nb := fun x => ⟨by rw [oppositeUnipotent_val₂ H hrow W]; rfl, by rw [oppositeUnipotent_val₂ H hrow W]; exact (NB_oo_oo_eq_one_and_NB_oo_ix_pair H x).1,
        fun α => by rw [oppositeUnipotent_val₂ H hrow W]; exact (NB_oo_oo_eq_one_and_NB_oo_ix_pair H x).2 α⟩ }

end GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
