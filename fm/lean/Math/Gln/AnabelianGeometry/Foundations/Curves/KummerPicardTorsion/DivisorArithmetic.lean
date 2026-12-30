import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_mul_add₆ {f g : F} {D D' : HDiv k F} (hf : IsDivOf k F f D)
    (hg : IsDivOf k F g D') : IsDivOf k F (f * g) (D + D') := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv_neg₃ {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) :
    IsDivOf k F f⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_pow_nsmul₄ {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) :
    ∀ n : ℕ, IsDivOf k F (f ^ n) (n • D)
  | 0 => by intro V t ht; simp
  | n + 1 => by
      rw [pow_succ, succ_nsmul]
      exact isDivOf_mul_add₆ (isDivOf_pow_nsmul₄ hf n) hf

theorem isDivOf_one_zero₄ : IsDivOf k F (1 : F) 0 := by
  intro V t ht
  simp

theorem divisor_eq_of_nsmul_eq {n : ℕ} (hn : 1 ≤ n) {D D' : HDiv k F} (h : n • D = n • D') :
    D = D' := by
  ext V
  have h1 := congrArg (fun E : HDiv k F => E V) h
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at h1
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact mul_left_cancel₀ hn' h1

end G
end PadicSections
