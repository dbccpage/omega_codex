import Gln.AnabelianGeometry.Foundations.GroupTheory.SL2Generation.TriangularCommutator

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Matrix

variable {R : Type} [CommRing R] [Finite R] {M : Type} [AddCommGroup M] [Module R M]

def MatrixSubgroupOfEndSubmonoid (B : Module.Basis (Fin 2) R M) (S : Submonoid (Module.End R M)) : Subgroup (GL (Fin 2) R) where
  carrier := {g | Matrix.toLin B B (g : Matrix (Fin 2) (Fin 2) R) ∈ S}
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.toLin_mul B B B] at *
    exact S.mul_mem hg hh
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one, Matrix.toLin_one, ← Module.End.one_eq_id]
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
    have hp : ∀ n : ℕ, Matrix.toLin B B ((g ^ n : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) ∈ S := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, Units.val_one, Matrix.toLin_one, ← Module.End.one_eq_id]
        exact S.one_mem
      | succ n ih =>
        rw [pow_succ, Units.val_mul, Matrix.toLin_mul B B B]
        exact S.mul_mem ih hg
    exact hp _

omit [Finite R] in
theorem toLin_upperTriangularGLTwo (B : Module.Basis (Fin 2) R M) (f : Module.End R M) (a d : Rˣ) (x : R)
    (h0 : f (B 0) = (a : R) • B 0) (h1 : f (B 1) = x • B 0 + (d : R) • B 1) :
    Matrix.toLin B B ((UpperTriangularGLTwo a d x : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = f := by
  apply B.ext
  intro i
  rw [Matrix.toLin_self, Fin.sum_univ_two, upperTriangularGLTwo_coe]
  fin_cases i <;> simp [h0, h1]

theorem upper_unipotent_mem_of_isUnit_commutator (B : Module.Basis (Fin 2) R M) (S : Submonoid (Module.End R M))
    (α β : Module.End R M) (hα : α ∈ S) (hβ : β ∈ S) (a d a' d' : Rˣ) (x y : R)
    (hα0 : α (B 0) = (a : R) • B 0) (hα1 : α (B 1) = x • B 0 + (d : R) • B 1)
    (hβ0 : β (B 0) = (a' : R) • B 0) (hβ1 : β (B 1) = y • B 0 + (d' : R) • B 1)
    (hρ : Subring.closure {(a : R) * ((d⁻¹ : Rˣ) : R)} = ⊤)
    (ht : IsUnit (((a : R) * y + x * d' - a' * x - y * d) * ((d⁻¹ : Rˣ) : R) * ((d'⁻¹ : Rˣ) : R))) :
    ∀ b : R, Matrix.toLin B B !![1, b; 0, 1] ∈ S := by
  let H := MatrixSubgroupOfEndSubmonoid B S
  have hA : UpperTriangularGLTwo a d x ∈ H := by
    show Matrix.toLin B B _ ∈ S
    rw [toLin_upperTriangularGLTwo B α a d x hα0 hα1]; exact hα
  have hB : UpperTriangularGLTwo a' d' y ∈ H := by
    show Matrix.toLin B B _ ∈ S
    rw [toLin_upperTriangularGLTwo B β a' d' y hβ0 hβ1]; exact hβ
  obtain ⟨t, ht'⟩ := ht
  have hC : UpperTriangularGLTwo 1 1 (t : R) ∈ H := by
    rw [ht', ← upperTriangularGLTwo_commutator]
    exact H.mul_mem (H.mul_mem (H.mul_mem hA hB) (H.inv_mem hA)) (H.inv_mem hB)
  intro b
  have := unipotent_mem_of_closure_eq_top H a d x hA hρ t hC b
  have e : ((UpperTriangularGLTwo (1 : Rˣ) 1 b : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, b; 0, 1] := by
    rw [upperTriangularGLTwo_coe]; simp
  rw [← e]; exact this

end Hzk
end G
end PadicSections
