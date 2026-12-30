import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.TensorPowers

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.TensorInducedFreeResolution

open Finsupp

variable {Y : Type} {G : Type} [Group G] {k : ℕ}

structure Mono (C : Cx Y) (G : Type) [Group G] (k : ℕ) where
  p : G →* Equiv.Perm (Fin k)
  a : G → Fin k → Equiv.Perm Y
  a_mul : ∀ g g' q y, a (g * g') q y = a g (p g' q) (a g' q y)
  a_one : ∀ q y, a 1 q y = y
  a_deg : ∀ g q y, C.deg (a g q y) = C.deg y
  a_d : ∀ g q c, C.d (mapDomain (a g q) c) = mapDomain (a g q) (C.d c)
  a_e : ∀ g q c, C.e (mapDomain (a g q) c) = C.e c

variable {C : Cx Y} (T : Mono C G k)

def tw (g : G) (f : Fin k → Y) : Fin k → Y :=
  fun r => T.a g ((T.p g).symm r) (f ((T.p g).symm r))

theorem tw_apply (g : G) (f : Fin k → Y) (q : Fin k) : tw T g f (T.p g q) = T.a g q (f q) := by
  simp [tw]

theorem tw_one (f : Fin k → Y) : tw T 1 f = f := by
  funext r
  obtain ⟨q, rfl⟩ := (T.p 1).surjective r
  rw [tw_apply, T.a_one]
  simp

theorem tw_mul (g g' : G) (f : Fin k → Y) : tw T (g * g') f = tw T g (tw T g' f) := by
  funext r
  obtain ⟨q, rfl⟩ := (T.p (g * g')).surjective r
  rw [tw_apply, T.a_mul, map_mul, Equiv.Perm.mul_apply, tw_apply, tw_apply]

theorem deg_tw (g : G) (f : Fin k → Y) :
    C.deg ∘ tw T g f = (C.deg ∘ f) ∘ (T.p g).symm := by
  funext r
  simp [tw, T.a_deg]

def totalDegree₂ (C : Cx Y) (f : Fin k → Y) : ℕ := ∑ q, C.deg (f q)

theorem tensorDegree_twist (g : G) (f : Fin k → Y) : totalDegree₂ C (tw T g f) = totalDegree₂ C f := by
  unfold totalDegree₂
  rw [← Equiv.sum_comp (T.p g)]
  simp [tw_apply, T.a_deg]

noncomputable def am (g : G) : TM Y k →ₗ[ℤ] TM Y k :=
  onB fun f => koszulSign₄ (T.p g) (C.deg ∘ f) • single (tw T g f) 1

noncomputable def rep : Representation ℤ G (TM Y k) where
  toFun := am T
  map_one' := finsupp_linearMap_ext_single_one fun f => by simp [am, extendOnBasis_single, koszulSign_one, tw_one]
  map_mul' g g' := finsupp_linearMap_ext_single_one fun f => by
    simp only [Module.End.mul_apply, am, extendOnBasis_single, map_smul, smul_smul, tw_mul, deg_tw,
      map_mul, koszulSign_mul]
    rw [mul_comm (koszulSign₄ (T.p g) _)]

theorem rep_single (g : G) (f : Fin k → Y) :
    rep T g (single f 1) = koszulSign₄ (T.p g) (C.deg ∘ f) • single (tw T g f) 1 :=
  extendOnBasis_single _ _

theorem tw_update (g : G) (f : Fin k → Y) (q : Fin k) (z : Y) :
    tw T g (Function.update f q z) = Function.update (tw T g f) (T.p g q) (T.a g q z) := by
  funext r
  obtain ⟨p, rfl⟩ := (T.p g).surjective r
  by_cases h : p = q
  · subst h
    simp [tw_apply]
  · have h' : T.p g p ≠ T.p g q := fun e => h ((T.p g).injective e)
    simp [tw_apply, h, h']

theorem tensorPowerDifferential_comm_rep (g : G) (m : TM Y k) : dk C k (rep T g m) = rep T g (dk C k m) := by
  have h : dk C k ∘ₗ rep T g = rep T g ∘ₗ dk C k := finsupp_linearMap_ext_single_one fun f => by
    simp only [LinearMap.comp_apply, rep_single, map_smul]
    rw [dk, extendOnBasis_single, extendOnBasis_single, ← Equiv.sum_comp (T.p g), Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [tw_apply, smul_smul, map_smul]
    have e1 : C.d (single (T.a g q (f q)) 1) = mapDomain (T.a g q) (C.d (single (f q) 1)) := by
      rw [← T.a_d, mapDomain_single]
    rw [e1, ← mapDomain_comp]
    have e2 : Function.update (tw T g f) (T.p g q) ∘ T.a g q =
        tw T g ∘ Function.update f q := funext fun z => (tw_update T g f q z).symm
    rw [e2]
    generalize hu : C.d (single (f q) 1) = u
    have key : ∀ z ∈ u.support,
        koszulSign₄ (T.p g) (C.deg ∘ f) * positionSign (C.deg ∘ tw T g f) (T.p g q) =
          positionSign (C.deg ∘ f) q * koszulSign₄ (T.p g) (C.deg ∘ Function.update f q z) := by
      intro z hz
      rw [koszulSign_succ (T.p g) (C.deg ∘ f) (C.deg ∘ Function.update f q z) q
        (fun p hp => by simp [hp]) (by simpa using C.d_deg (f q) z (hu ▸ hz)), deg_tw]
      have := positionSign_mul_self ((C.deg ∘ f) ∘ (T.p g).symm) (T.p g q)
      linear_combination
        (positionSign (C.deg ∘ f) q * koszulSign₄ (T.p g) (C.deg ∘ Function.update f q z)) * this
    conv_rhs => rw [← Finsupp.sum_single u]
    conv_lhs => rw [← Finsupp.sum_single u]
    simp only [Finsupp.sum, mapDomain_finsetSum, map_sum, Finset.smul_sum, mapDomain_single]
    refine Finset.sum_congr rfl fun z hz => ?_
    have e3 : ∀ w : Fin k → Y, single w (u z) = u z • single w (1 : ℤ) := fun w => by simp
    rw [Function.comp_apply, e3, e3 (Function.update f q z), map_smul, rep_single]
    simp only [smul_smul]
    congr 1
    linear_combination (u z) * key z hz
  exact LinearMap.congr_fun h m

theorem augmentation_signedAction (g : G) (m : TM Y k) : ek C k (rep T g m) = ek C k m := by
  have h : ek C k ∘ₗ rep T g = ek C k := finsupp_linearMap_ext_single_one fun f => by
    simp only [LinearMap.comp_apply, rep_single, map_smul]
    have e1 : ek C k (single (tw T g f) 1) = ek C k (single f 1) := by
      rw [ek, extendOnBasis_single, extendOnBasis_single, ← Equiv.prod_comp (T.p g)]
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [tw_apply, ← mapDomain_single, T.a_e]
    rw [e1]
    by_cases h0 : ∀ q, C.deg (f q) = 0
    · rw [koszulSign_of_weight_zero _ (C.deg ∘ f) h0, one_smul]
    · obtain ⟨q, hq⟩ := not_forall.1 h0
      have : ek C k (single f 1) = 0 := by
        rw [ek, extendOnBasis_single]
        exact Finset.prod_eq_zero (Finset.mem_univ q) (C.e_deg _ hq)
      rw [this, smul_zero]
  exact LinearMap.congr_fun h m

end ArtinAllFieldsLemmas.TensorInducedFreeResolution
