import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.TopRowsOfSection
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} {Q : QS G}

theorem sub_congr {α : ℕ} {β : Type} {P : Fin α × Fin α → Prop} (f : {p : Fin α × Fin α // P p} → β)
    (p q : {p : Fin α × Fin α // P p}) (h1 : p.1.1.val = q.1.1.val) (h2 : p.1.2.val = q.1.2.val) : f p = f q := by
  have : p = q := Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
  rw [this]

section Vec2
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

theorem tE_vecMul_uJS_eq_tE_vecMul (t : Fin (n - j) → Q.x.K) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) :
    tE n j t ᵥ* Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) = tE n j (t ᵥ* (uniM H yk).val) := by
  have H' := H
  obtain ⟨h2r, hrj, hjn, hl⟩ := H'
  funext c
  simp only [vecMul, dotProduct]
  rw [sum_ge (j := j) _ (fun k hk => by simp [tE, show ¬ j ≤ k.val by omega])]
  by_cases hc : j ≤ c.val
  · rw [tE, dif_pos hc]
    simp only [vecMul, dotProduct, oneAddBaseCoordUnit_val]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : tE n j t ⟨j + a.val, by have := a.isLt; omega⟩ = t a := by
      simp only [tE, show j ≤ j + a.val by omega, dite_true]
      congr 1; ext; simp
    rw [e1]
    congr 1
    simp only [QS.splitBlockSectionMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, YkM]
    split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;>
      first | rfl | (exfalso; omega) | (simp; done) |
        (rw [zero_add]; refine sub_congr _ _ _ ?_ ?_ <;> simp <;> omega)
  · rw [show tE n j (t ᵥ* (uniM H yk).val) c = 0 by simp [tE, hc]]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
    split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> first | (exfalso; omega) | simp

end Vec2
end ArtinGaloisProofs.StepLeftSideReduction
