import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.HomogeneousScaling

open MvPolynomial

namespace PadicSections
namespace G

theorem exists_ne_zero_rep_mk_eq_smul {k : Type} [Field k] (v : Fin 3 → k) (hv : v ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ (Projectivization.mk k v hv).rep = c • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := k) v hv
  exact ⟨a, a.ne_zero, by rw [← ha, Units.smul_def]⟩

theorem eval_sumElim_smul_eq_zero_iff_of_bihomogeneous {k : Type} [Field k] (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : IsBihomogeneousForm H)
    (c c' : k) (hc : c ≠ 0) (hc' : c' ≠ 0) (u w : Fin 3 → k) :
    eval (Sum.elim (c • u) (c' • w)) H = 0 ↔ eval (Sum.elim u w) H = 0 := by
  obtain ⟨a, b, hab⟩ := eval_sumElim_smul_of_isBihomogeneousForm H hH
  rw [hab, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact absurd (pow_eq_zero_iff'.mp h).1 hc
    · exact absurd (pow_eq_zero_iff'.mp h).1 hc'
    · exact h
  · intro h; exact Or.inr h

theorem eval_smul_eq_zero_iff_of_exists_isHomogeneous {k : Type} [Field k] (D : MvPolynomial (Fin 3) k) (hD : ∃ d, D.IsHomogeneous d)
    (c : k) (hc : c ≠ 0) (v : Fin 3 → k) :
    eval (c • v) D = 0 ↔ eval v D = 0 := by
  obtain ⟨d, hd⟩ := hD
  rw [eval_smul_eq_pow_mul_of_isHomogeneous D d hd, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd (pow_eq_zero_iff'.mp h).1 hc
    · exact h
  · intro h; exact Or.inr h

theorem eval_sumElim_eq_zero_of_mem_ker {k : Type} [Field k] (l : Module.Dual k (Fin 3 → k))
    (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : IsBihomogeneousForm H) (p0 q : Fin 3 → k) (hq0 : q ≠ 0)
    (hq : l q = 0) (hline : ∀ s' : NetPlanePoint k, PlanePointOnLine l s' → eval (Sum.elim p0 s'.rep) H = 0)
    (v : Fin 3 → k) (hv : l v = 0) : eval (Sum.elim p0 v) H = 0 := by
  by_cases hv0 : v = 0
  · subst hv0
    obtain ⟨a, b, hab⟩ := eval_sumElim_smul_of_isBihomogeneousForm H hH
    obtain ⟨c, hc, hcq⟩ := exists_ne_zero_rep_mk_eq_smul q hq0
    have hon : PlanePointOnLine l (Projectivization.mk k q hq0) := by
      show l _ = 0
      rw [hcq, map_smul, hq, smul_zero]
    have h1 := hab 1 0 p0 (Projectivization.mk k q hq0).rep
    rw [one_smul, zero_smul, hline _ hon, mul_zero] at h1
    exact h1
  · obtain ⟨c, hc, hcv⟩ := exists_ne_zero_rep_mk_eq_smul v hv0
    have hon : PlanePointOnLine l (Projectivization.mk k v hv0) := by
      show l _ = 0
      rw [hcv, map_smul, hv, smul_zero]
    have h1 := hline _ hon
    rw [hcv] at h1
    have h2 := (eval_sumElim_smul_eq_zero_iff_of_bihomogeneous H hH 1 c one_ne_zero hc p0 v).mp (by rw [one_smul]; exact h1)
    exact h2

end G
end PadicSections
