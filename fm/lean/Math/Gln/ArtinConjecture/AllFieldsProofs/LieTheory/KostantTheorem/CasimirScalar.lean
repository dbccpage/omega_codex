import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.CasimirScalarStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.KostantJointCasimirScalar
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosA ArtinAllFieldsProofs.P3_11.KosM

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

lemma casimir_comm₂ (E : Fin n → Fin n → Module.End ℂ V) (h : GlRel E) (i j : Fin n) :
    cas E * E i j = E i j * cas E := by
  rw [← sub_eq_zero]
  have e : ∀ k l : Fin n, E k l * E l k * E i j - E i j * (E k l * E l k) =
      ((if k = i then E k l * E l j else 0) - (if j = l then E k l * E i k else 0)) +
        ((if l = i then E k j * E l k else 0) - (if j = k then E i l * E l k else 0)) := by
    intro k l
    have h1 : E k l * E l k * E i j - E i j * (E k l * E l k) =
        E k l * (E l k * E i j - E i j * E l k) + (E k l * E i j - E i j * E k l) * E l k := by
      rw [mul_sub, sub_mul]
      simp only [mul_assoc]
      abel
    rw [h1, h l k i j, h k l i j]
    simp only [mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [cas, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, e]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun k l => if k = i then E k l * E l j else 0)]
  simp

lemma casimir_apply_highestWeight (E : Fin n → Fin n → Module.End ℂ V) (h : GlRel E) (lam : Fin n → ℤ) (v : V)
    (hd : ∀ k, E k k v = (lam k : ℂ) • v) (hu : ∀ k l, k < l → E k l v = 0) :
    cas E v = ((cval lam : ℤ) : ℂ) • v := by
  have e : ∀ k l : Fin n, (E k l * E l k) v =
      (((if k = l then lam k ^ 2 else 0) + (if k < l then lam k - lam l else 0) : ℤ) : ℂ) • v := by
    intro k l
    rcases lt_trichotomy k l with hkl | hkl | hkl
    · have h1 : E k l * E l k = E l k * E k l + ((if l = l then E k k else 0) - (if k = k then E l l else 0)) := by
        rw [← h k l l k]; abel
      rw [if_pos rfl, if_pos rfl] at h1
      rw [h1, if_neg hkl.ne, if_pos hkl]
      simp [hu k l hkl, hd, sub_smul]
    · subst hkl
      simp [hd, smul_smul, sq]
    · rw [if_neg hkl.ne', if_neg hkl.le.not_gt]
      simp [hu l k hkl]
  simp only [cas, LinearMap.sum_apply, e, ← Finset.sum_smul]
  congr 1
  simp [cval, Finset.sum_add_distrib]

theorem main : CasimirScalarJointIrreducible := by
  unfold CasimirScalarJointIrreducible
  intro V _ _ _ r n E lam hG hC hH t
  obtain ⟨⟨v, hv0, hd, hu⟩, hirr⟩ := hH
  set c : ℂ := ((cval (lam t) : ℤ) : ℂ)
  have hcv : cas (E t) v = c • v := casimir_apply_highestWeight (E t) (hG t) (lam t) v (hd t) (hu t)
  have hcomm : ∀ s k l, cas (E t) * E s k l = E s k l * cas (E t) := by
    intro s k l
    by_cases hs : t = s
    · subst hs; exact casimir_comm₂ (E t) (hG t) k l
    · show Commute (cas (E t)) (E s k l)
      exact Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
        (hC t s hs i j k l).mul_left (hC t s hs j i k l)
  rcases hirr (LinearMap.ker (cas (E t) - c • (1 : Module.End ℂ V))) (by
      intro s k l u hu'
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        sub_eq_zero] at hu' ⊢
      have := LinearMap.congr_fun (hcomm s k l) u
      rw [Module.End.mul_apply, Module.End.mul_apply] at this
      rw [this, hu', map_smul]) with hb | htop
  · refine absurd ?_ hv0
    have hm : v ∈ LinearMap.ker (cas (E t) - c • (1 : Module.End ℂ V)) := by
      simp [hcv]
    rw [hb] at hm
    simpa using hm
  · exact sub_eq_zero.1 (LinearMap.ker_eq_top.1 htop)

end ArtinAllFieldsLemmas.KostantJointCasimirScalar

theorem ArtinAllFieldsProofs.P3_11.casimirScalarJointIrreducible_holds : ArtinAllFieldsProofs.P3_11.CasimirScalarJointIrreducible := ArtinAllFieldsLemmas.KostantJointCasimirScalar.main
