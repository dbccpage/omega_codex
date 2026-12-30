import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open Module

variable {K ι P : Type} [Field K] [Fintype ι] [DecidableEq P]

def blk (pos : ι → P) (q : P) : (ι → K) →ₗ[K] ({i // pos i = q} → K) :=
  { toFun := fun u i => u i.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem finrank_le_of_filt (pos : ι → P) (ht : P → ℕ) (S : ∀ q, Submodule K ({i // pos i = q} → K)) (r : P → ℕ)
    (hS : ∀ q, finrank K (S q) ≤ r q) :
    ∀ (Ps : Finset P) (U : Submodule K (ι → K)), (∀ u ∈ U, ∀ i, pos i ∉ Ps → u i = 0) →
      (∀ u ∈ U, ∀ q, (∀ i, ht (pos i) < ht q → u i = 0) → blk pos q u ∈ S q) →
      finrank K U ≤ ∑ q ∈ Ps, r q := by
  intro Ps
  induction Ps using Finset.strongInduction with
  | H Ps ih =>
  intro U hU hst
  rcases Ps.eq_empty_or_nonempty with rfl | hne
  · have : U = ⊥ := eq_bot_iff.2 fun u hu => (Submodule.mem_bot K).2 (funext fun i => hU u hu i (by simp))
    simp [this]
  obtain ⟨q0, hq0, hmin⟩ := Ps.exists_min_image ht hne
  set U' := U ⊓ LinearMap.ker (blk (K := K) pos q0)
  have h1 : finrank K (U.map (blk pos q0)) ≤ r q0 := by
    refine le_trans (Submodule.finrank_mono ?_) (hS q0)
    rintro _ ⟨u, hu, rfl⟩
    refine hst u hu q0 fun i hi => ?_
    by_contra hne'
    by_cases hp : pos i ∈ Ps
    · exact absurd (hmin _ hp) (not_le.2 hi)
    · exact hne' (hU u hu i hp)
  have h2 : finrank K U' ≤ ∑ q ∈ Ps.erase q0, r q := by
    refine ih (Ps.erase q0) (Finset.erase_ssubset hq0) U' (fun u hu i hi => ?_) (fun u hu q hq => hst u hu.1 q hq)
    by_cases e : pos i = q0
    · exact congrFun (LinearMap.mem_ker.1 hu.2) ⟨i, e⟩
    · exact hU u hu.1 i (fun m => hi (Finset.mem_erase.2 ⟨e, m⟩))
  have h3 : finrank K U ≤ finrank K (U.map (blk pos q0)) + finrank K U' := by
    have := LinearMap.finrank_range_add_finrank_ker ((blk (K := K) pos q0).domRestrict U)
    have e1 : finrank K (LinearMap.range ((blk (K := K) pos q0).domRestrict U)) = finrank K (U.map (blk pos q0)) := by
      rw [LinearMap.range_domRestrict]
    have e2 : finrank K (LinearMap.ker ((blk (K := K) pos q0).domRestrict U)) ≤ finrank K U' := by
      rw [LinearMap.ker_domRestrict]
      exact (Submodule.finrank_map_subtype_eq U _).symm.le.trans (Submodule.finrank_mono (by
        rintro _ ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩))
    omega
  rw [← Finset.add_sum_erase Ps r hq0]
  omega

end ArtinAllFieldsProofs.ErasingExistenceDerivation
