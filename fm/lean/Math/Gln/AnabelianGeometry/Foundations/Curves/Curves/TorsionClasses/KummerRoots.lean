import Gln.AnabelianGeometry.Foundations.Curves.Curves.TorsionClasses.OrdersDivisible

noncomputable section

namespace PadicSections
namespace K

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_mul_of_isDivOf₂ {f g : F} {D E : B.HDiv k F} (hf : B.IsDivOf k F f D)
    (hg : B.IsDivOf k F g E) : B.IsDivOf k F (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem isDivOf_pow_of_isDivOf {f : F} {D : B.HDiv k F} (hf : B.IsDivOf k F f D) (n : ℕ) :
    B.IsDivOf k F (f ^ n) (n • D) := by
  induction n with
  | zero => intro V t ht; simp
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isDivOf_mul_of_isDivOf₂ ih hf

theorem isDivOf_prod₄ {r : ℕ} (f : Fin r → F) (D : Fin r → B.HDiv k F)
    (hf : ∀ i, B.IsDivOf k F (f i) (D i)) : B.IsDivOf k F (∏ i, f i) (∑ i, D i) := by
  have key : ∀ s : Finset (Fin r), B.IsDivOf k F (∏ i ∈ s, f i) (∑ i ∈ s, D i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro V t ht; simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact isDivOf_mul_of_isDivOf₂ (hf a) ih
  exact key Finset.univ

theorem isDivOf_of_pow_smul {g : F} {E : B.HDiv k F} {p : ℕ} (hp : p ≠ 0)
    (h : B.IsDivOf k F (g ^ p) (p • E)) : B.IsDivOf k F g E := fun V t ht => by
  have h1 := h V t ht
  rw [map_pow, Finsupp.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast] at h1
  exact (pow_left_inj₀ zero_le zero_le hp).1 h1

variable (k F) in
def PicTorsionBy (n : ℕ) : AddSubgroup (B.Pic k F) where
  carrier := {z | n • z = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, hx, neg_zero]

end

end K
end PadicSections

end
