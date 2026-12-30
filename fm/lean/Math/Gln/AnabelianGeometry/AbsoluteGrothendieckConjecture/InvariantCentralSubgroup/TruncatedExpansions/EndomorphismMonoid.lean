import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.WeightedFreeAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.TruncatedExpansions.LocallyConstantMaps

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (l : ℕ) [Fact l.Prime] {X : Type}

theorem wt_wtY [Finite X] : IsLocallyFinitePositiveWeight (wtY (X := X)) := by
  refine ⟨fun y => ?_, fun n => ?_⟩
  · rcases y with _ | ⟨x, j⟩
    · exact le_rfl
    · exact Nat.succ_le_succ (Nat.zero_le j)
  · refine ((Set.finite_range fun p : X × Fin n => (some (p.1, (p.2 : ℕ)) : Option (X × ℕ))).insert
      none).subset ?_
    intro y hy
    rcases y with _ | ⟨x, j⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨(x, ⟨j, hy⟩), rfl⟩

theorem sig_generator_none (w : FreeMonoid X) : sig l w (FreeAlgebra.ι (ZMod l) none) =
    FreeMonoid.lift (oneAddGenerator l) w * oneAddExtraGenerator l X - 1 := FreeAlgebra.lift_ι_apply _ _

theorem sig_generator_some (w : FreeMonoid X) (x : X) (j : ℕ) :
    sig l w (FreeAlgebra.ι (ZMod l) (some (x, j))) =
      FreeAlgebra.ι (ZMod l) (some (x, j)) + FreeAlgebra.ι (ZMod l) (some (x, j + 1)) :=
  FreeAlgebra.lift_ι_apply _ _

theorem sig_oneB (w : FreeMonoid X) :
    sig l w (oneAddExtraGenerator l X) = FreeMonoid.lift (oneAddGenerator l) w * oneAddExtraGenerator l X := by
  have h : sig l w (oneAddExtraGenerator l X) = 1 + sig l w (FreeAlgebra.ι (ZMod l) none) := by
    rw [oneAddExtraGenerator, map_add, map_one]
  rw [h, sig_generator_none]; abel

theorem oneB_mem_gam (w : FreeMonoid X) : oneAddExtraGenerator l X ∈ Gam l w :=
  Submonoid.subset_closure (Or.inl rfl)

theorem oneX_mem_gam (w : FreeMonoid X) (x : X) : oneAddGenerator l x ∈ Gam l w :=
  Submonoid.subset_closure (Or.inr ⟨x, 0, by rw [pow_zero, AlgHom.one_apply]⟩)

theorem lift_oneX_mem_gam (w v : FreeMonoid X) : FreeMonoid.lift (oneAddGenerator l) v ∈ Gam l w := by
  induction v using FreeMonoid.inductionOn with
  | one => rw [map_one]; exact one_mem _
  | of x => exact oneX_mem_gam l w x
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb

theorem sig_mem_gam (w : FreeMonoid X) : ∀ u ∈ Gam l w, sig l w u ∈ Gam l w := by
  intro u hu
  induction hu using Submonoid.closure_induction with
  | mem t ht =>
    rcases ht with ht | ⟨x, i, rfl⟩
    · rw [Set.mem_singleton_iff.1 ht, sig_oneB]
      exact mul_mem (lift_oneX_mem_gam l w w) (oneB_mem_gam l w)
    · exact Submonoid.subset_closure (Or.inr ⟨x, i + 1, by rw [pow_succ', AlgHom.mul_apply]⟩)
  | one => rw [map_one]; exact one_mem _
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

theorem oneB_sub_one_mem_J : oneAddExtraGenerator l X - 1 ∈ J l (wtY (X := X)) 1 := by
  rw [oneAddExtraGenerator, add_sub_cancel_left]; exact generator_mem_orderFiltration l wtY none

theorem oneX_sub_one_mem_J (x : X) : oneAddGenerator l x - 1 ∈ J l (wtY (X := X)) 1 := by
  rw [oneAddGenerator, add_sub_cancel_left]; exact generator_mem_orderFiltration l wtY (some (x, 0))

theorem mul_sub_one_mem_J_one {s t : T l (Option (X × ℕ))} (hs : s - 1 ∈ J l wtY 1) (ht : t - 1 ∈ J l wtY 1) :
    s * t - 1 ∈ J l wtY 1 := by
  have e : s * t - 1 = s * (t - 1) + (s - 1) := by noncomm_ring
  rw [e]
  exact add_mem (orderFiltration_mul_mem_left l wtY s ht) hs

theorem sub_one_mem_J_of_mem_gam (w : FreeMonoid X)
    (hσ : ∀ k : ℕ, ∀ t ∈ J l (wtY (X := X)) k, sig l w t - t ∈ J l wtY (k + 1)) :
    ∀ u ∈ Gam l w, u - 1 ∈ J l wtY 1 := by
  intro u hu
  induction hu using Submonoid.closure_induction with
  | mem t ht =>
    rcases ht with ht | ⟨x, i, rfl⟩
    · rw [Set.mem_singleton_iff.1 ht]; exact oneB_sub_one_mem_J l
    · induction i with
      | zero => rw [pow_zero, AlgHom.one_apply]; exact oneX_sub_one_mem_J l x
      | succ i ih =>
        have h1 := add_mem (orderFiltration_antitone₂ l wtY (Nat.le_succ 1) (hσ 1 _ ih)) ih
        rw [sub_add_cancel, map_sub, map_one] at h1
        rw [pow_succ', AlgHom.mul_apply]
        exact h1
  | one => rw [sub_self]; exact zero_mem _
  | mul a b _ _ ha hb => exact mul_sub_one_mem_J_one l ha hb

theorem lift_oneX_sub_one_mem_J_two (c : FreeGroup X) (hc : c ∈ commutator (FreeGroup X)) (k : ℕ) (w : FreeMonoid X)
    (hw : ∀ (P : Type) [Group P] (ξ : X → P), (∀ i : X, ξ i ^ l ^ (k + 1) = 1) →
      FreeMonoid.lift ξ w = FreeGroup.lift ξ c) : FreeMonoid.lift (oneAddGenerator l) w - 1 ∈ J l wtY 2 := by
  let ξ : X → Multiplicative (T l (Option (X × ℕ))) :=
    fun x => Multiplicative.ofAdd (FreeAlgebra.ι (ZMod l) (some (x, 0)))
  have h1 : ∀ v : FreeMonoid X, FreeMonoid.lift (oneAddGenerator l) v - 1 ∈ J l wtY 1 ∧
      FreeMonoid.lift (oneAddGenerator l) v - 1 - Multiplicative.toAdd (FreeMonoid.lift ξ v) ∈ J l wtY 2 := by
    intro v
    induction v using FreeMonoid.inductionOn with
    | one => simp
    | of x =>
      rw [FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
      refine ⟨oneX_sub_one_mem_J l x, ?_⟩
      rw [oneAddGenerator, add_sub_cancel_left, toAdd_ofAdd, sub_self]; exact zero_mem _
    | mul a b ha hb =>
      rw [map_mul, map_mul, toAdd_mul]
      refine ⟨mul_sub_one_mem_J_one l ha.1 hb.1, ?_⟩
      have h2 := add_mem (add_mem (mul_mem_orderFiltration₂ l wtY ha.1 hb.1) ha.2) hb.2
      convert h2 using 1
      noncomm_ring
  have h2 : FreeMonoid.lift ξ w = 1 := by
    rw [hw _ ξ fun i => ?_]
    · exact Abelianization.commutator_subset_ker (FreeGroup.lift ξ) hc
    · rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod l)]
      simp
  have h3 := (h1 w).2
  rwa [h2, toAdd_one, sub_zero] at h3

theorem psiEq_mul_eq_map_sig_mul {S : Type} [Ring S] [Algebra (ZMod l) S] (α β : Sˣ) (ξ : X → Sˣ)
    (w : FreeMonoid X) (hrel : α * β * α⁻¹ = FreeMonoid.lift ξ w * β)
    (ψ : T l (Option (X × ℕ)) →ₐ[ZMod l] S) (hψ : PsiEq l α β ξ ψ) (t : T l (Option (X × ℕ))) :
    (α : S) * ψ t = ψ (sig l w t) * α := by
  have hC : ∀ v : FreeMonoid X,
      ψ (FreeMonoid.lift (oneAddGenerator l) v) = ((FreeMonoid.lift ξ v : Sˣ) : S) := by
    intro v
    induction v using FreeMonoid.inductionOn with
    | one => simp
    | of x => exact hψ.2.1 x
    | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb, Units.val_mul]
  induction t using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | grade1 y =>
    rcases y with _ | ⟨x, j⟩
    · have h1 : ψ (FreeAlgebra.ι (ZMod l) none) = β - 1 := by
        rw [← hψ.1, oneAddExtraGenerator, map_add, map_one, add_sub_cancel_left]
      have h2 : (α : S) * β = ((FreeMonoid.lift ξ w : Sˣ) : S) * β * α := by
        rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← hrel, inv_mul_cancel_right]
      rw [sig_generator_none, map_sub, map_mul, map_one, hC, hψ.1, h1, mul_sub, sub_mul, h2, mul_one,
        one_mul]
    · rw [sig_generator_some, map_add, hψ.2.2, add_sub_cancel, Units.inv_mul_cancel_right]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [map_add, map_add, map_add, mul_add, add_mul, ha, hb]

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
