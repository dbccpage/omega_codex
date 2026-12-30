import Gln.AnabelianGeometry.Foundations.GroupTheory.SL2Generation.ElementaryMatrices

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Matrix

variable {R : Type} [CommRing R] [IsLocalRing R] [Finite R] {M : Type} [AddCommGroup M] [Module R M]

theorem mem_of_det_eq_one_of_unipotent_mem (B : Module.Basis (Fin 2) R M) (S : Submonoid (Module.End R M))
    (hU : ∀ b : R, Matrix.toLin B B !![1, b; 0, 1] ∈ S)
    (hL : ∀ b : R, Matrix.toLin B B !![1, 0; b, 1] ∈ S) :
    ∀ a : Module.End R M, LinearMap.det a = 1 → a ∈ S := by
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R) :=
    { carrier := {g | Matrix.toLin B B (g : Matrix (Fin 2) (Fin 2) R) ∈ S}
      mul_mem' := by
        intro g h hg hh
        simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.toLin_mul B B B] at *
        exact S.mul_mem hg hh
      one_mem' := by
        simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_one, Matrix.toLin_one]
        exact S.one_mem
      inv_mem' := by
        intro g hg
        simp only [Set.mem_ofPred_eq] at *
        have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
        have hk := pow_orderOf_eq_one g
        have hpos := hfin.orderOf_pos
        have : g⁻¹ = g ^ (orderOf g - 1) := by
          rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hpos, hk]
        rw [this]
        have hp : ∀ n : ℕ, Matrix.toLin B B ((g ^ n : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) ∈ S := by
          intro n
          induction n with
          | zero =>
            rw [pow_zero, Matrix.SpecialLinearGroup.coe_one, Matrix.toLin_one, ← Module.End.one_eq_id]
            exact S.one_mem
          | succ n ih =>
            rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.toLin_mul B B B]
            exact S.mul_mem ih hg
        exact hp _ }
  have hH : H = ⊤ := SL2Gen_holds R H (fun b => hU b) (fun b => hL b)
  intro a ha
  have hdet : (LinearMap.toMatrix B B a).det = 1 := by rw [LinearMap.det_toMatrix]; exact ha
  have hm : (⟨LinearMap.toMatrix B B a, hdet⟩ : Matrix.SpecialLinearGroup (Fin 2) R) ∈ H := by
    rw [hH]; trivial
  have h2 : Matrix.toLin B B (LinearMap.toMatrix B B a) ∈ S := hm
  simpa using h2

end Hzk
end G
end PadicSections
