import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.GroupRingLinkage.SimpleStep

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.AugmentedRing
open IsLocalRing Ideal ArtinAllFields ArtinAllFields.CyclicPatchedModules

variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {p : ℕ} {J : Ideal A} {s t γ γ' : A}

section group
variable {G : Type} [CommGroup G] [Fintype G] {χ : G →* A}

theorem aug_le_max (hp : p.Prime) (pg : IsPGroup p G) (pm : (p : A) ∈ maximalIdeal A) : aug χ ≤ maximalIdeal A := by
  obtain ⟨M, hM⟩ := aug_pow_le (χ := χ) hp pg pm
  rcases eq_or_ne M 0 with rfl | hM0
  · exact absurd (top_le_iff.1 (by simpa using hM)) (maximalIdeal.isMaximal A).ne_top
  · exact ((maximalIdeal.isMaximal A).isPrime.pow_le_iff hM0).1 hM

theorem cm_aug (hp : p.Prime) (pg : IsPGroup p G) :
    ∀ J : Ideal A, (p : A) ∈ J → Triv χ J → IsCM (A ⧸ J) → IsCM (A ⧸ J ⊔ aug χ) := by
  intro J
  induction J using (wellFounded_gt (α := Ideal A)).induction with | _ J ih
  intro hJ H hcm
  by_cases top : J ⊔ aug χ = ⊤
  · exact cm_cast top.symm cm_top
  by_cases mJ : maximalIdeal A ∈ J.minimalPrimes
  · exact cm_of_le mJ le_sup_left
  obtain ⟨x, hx, r, -⟩ := exists_reg₂ hcm hcm mJ mJ
  have hnx : x ∉ J := fun hmem => top (by
    rw [eq_top_iff_one]; exact mem_sup_left (r 1 (by simpa using hmem)))
  exact cm_of_sup hx top (H.reg r) (cm_cast (sup_right_comm _ _ _)
    (ih (J ⊔ span {x}) (left_lt_sup.2 (by simpa [span_singleton_le_iff_mem] using hnx)) (mem_sup_left hJ) (H.sup hp pg hJ r) (cm_sup hcm r)))

theorem triv_of_mod (pm : (p : A) ∈ maximalIdeal A) (rp : Reg J (p : A)) (H : Triv χ (J ⊔ span {(p : A)})) :
    Triv χ J := by
  intro z hz
  refine krull pm fun n => ?_
  induction n generalizing z with
  | zero => exact mem_sup.2 ⟨z, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb, i, hi, e⟩ := Submodule.mem_sup.1 (H z (mem_sup_left hz))
    obtain ⟨v, hv⟩ := mem_sup.1 hb
    have : nrm χ * v ∈ J := rp _ (by
      convert sub_mem hz (J.mul_mem_left (nrm χ) hv) using 1
      rw [← e, mul_add, nrm_mul_aug hi]; ring)
    obtain ⟨w, hw⟩ := mem_sup.1 (ih v this)
    exact mem_sup.2 ⟨w, by
      convert add_mem (add_mem (mem_sup_left (T := aug χ) hv) (mem_sup_right hi)) ((J ⊔ aug χ).mul_mem_left (p : A) hw) using 1
      linear_combination -e⟩

end group

theorem same_span (h : s - t * γ ∈ J) (h' : s - t * γ' ∈ J) (ha : Ann (J ⊔ span {s}) t γ) (ns : s ∉ J) :
    J ⊔ span {γ'} = J ⊔ span {γ} := by
  have h1 : t * (γ' - γ) ∈ J := by convert sub_mem h h' using 1; ring
  obtain ⟨v, hv⟩ := mem_sup.1 ((ha _).1 (mem_sup_left h1))
  obtain ⟨c, hc⟩ := mem_sup.1 hv
  have h2 : (v + c * t) * s ∈ J := by
    convert add_mem (J.mul_mem_left v h) (sub_mem h1 (J.mul_mem_left t hc)) using 1; ring
  have nu : ¬IsUnit (v + c * t) := fun u => ns (by
    obtain ⟨w, hw⟩ := u.exists_left_inv
    convert J.mul_mem_left w h2 using 1
    linear_combination -s * hw)
  have e : γ' - (1 + (v + c * t)) * γ ∈ J := by
    convert add_mem hc (J.mul_mem_left c h) using 1; ring
  have hu : IsUnit (1 + (v + c * t)) :=
    (IsLocalRing.isUnit_or_isUnit_of_add_one (a := 1 + (v + c * t)) (b := -(v + c * t)) (by ring)).resolve_right
      (by rwa [IsUnit.neg_iff])
  refine le_antisymm (sup_le le_sup_left ((span_singleton_le_iff_mem _).2 (mem_sup.2 ⟨_, e⟩))) (sup_le le_sup_left ((span_singleton_le_iff_mem _).2 ?_))
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  exact mem_sup.2 ⟨w, by convert neg_mem (J.mul_mem_left w e) using 1; linear_combination -γ * hw⟩

end ArtinAllFieldsProofs.AugmentedRing
