import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.WeightedFreeAlgebra

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions TensorProduct
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem twist_generator_none {X : Type} (w : FreeMonoid X) :
    sig l w (FreeAlgebra.ι (ZMod l) none) = FreeMonoid.lift (oneAddGenerator l) w * oneAddExtraGenerator l X - 1 :=
  FreeAlgebra.lift_ι_apply _ _

theorem twist_generator_some {X : Type} (w : FreeMonoid X) (x : X) (j : ℕ) :
    sig l w (FreeAlgebra.ι (ZMod l) (some (x, j))) =
      FreeAlgebra.ι (ZMod l) (some (x, j)) + FreeAlgebra.ι (ZMod l) (some (x, j + 1)) :=
  FreeAlgebra.lift_ι_apply _ _

theorem twistSubOneRaisesOrder_holds (l : ℕ) [Fact l.Prime] : TwistSubOneRaisesOrder l := by
  intro X w hw k t ht
  refine algHom_sub_orderFiltration_mem_succ l wtY (J l wtY) (mem_orderFiltration_zero l wtY 1)
    (fun k => orderFiltration_antitone₂ l wtY (Nat.le_succ k)) (fun _ _ _ hs _ ht => mul_mem_orderFiltration₂ l wtY hs ht)
    (AlgHom.id (ZMod l) _) (sig l w) (fun y => generator_mem_orderFiltration l wtY y) ?_ k t ht
  rintro (_ | ⟨x, j⟩)
  · rw [twist_generator_none, AlgHom.id_apply]
    have h := orderFiltration_mul_mem_right l wtY hw (oneAddExtraGenerator l X)
    have e : FreeMonoid.lift (oneAddGenerator l) w * oneAddExtraGenerator l X - 1 - FreeAlgebra.ι (ZMod l) none =
        (FreeMonoid.lift (oneAddGenerator l) w - 1) * oneAddExtraGenerator l X := by
      rw [sub_mul, one_mul, sub_sub]; rfl
    rw [e]; exact h
  · rw [twist_generator_some, AlgHom.id_apply, add_sub_cancel_left]
    exact generator_mem_orderFiltration l wtY (some (x, j + 1))

section
variable {l} {S : Type} [Ring S] [Algebra (ZMod l) S] {I : ℕ → Submodule (ZMod l) S} {N : ℕ}

theorem filtration_pow_mem (hI : Filt l I N) {s : S} (hs : s ∈ I 1) (i : ℕ) : s ^ i ∈ I i := by
  induction i with
  | zero => rw [pow_zero]; exact hI.1
  | succ i ih => rw [pow_succ]; exact hI.2.2.1 _ _ _ ih _ hs

theorem filtration_mem_zero_of_sub_one_mem (hI : Filt l I N) {α : S} (h : α - 1 ∈ I 1) : α ∈ I 0 := by
  simpa using add_mem (hI.2.1 0 h) hI.1

theorem filtration_inv_mem_zero (hI : Filt l I N) {α : Sˣ} (h : (α : S) - 1 ∈ I 1) :
    ((α⁻¹ : Sˣ) : S) ∈ I 0 := by
  have h1 : (1 : S) - α ∈ I 1 := by simpa using neg_mem h
  have h2 : ((1 : S) - α) ^ N = 0 := by
    have := filtration_pow_mem hI h1 N
    rwa [hI.2.2.2, Submodule.mem_bot] at this
  have h3 := geom_sum_mul_neg ((1 : S) - α) N
  rw [h2, sub_sub_cancel, sub_zero] at h3
  have h4 : ((α⁻¹ : Sˣ) : S) = ∑ i ∈ Finset.range N, ((1 : S) - α) ^ i := by
    exact Units.inv_eq_of_mul_eq_one_left h3
  rw [h4]
  exact Submodule.sum_mem _ fun i _ =>
    antitone_nat_of_succ_le hI.2.1 (Nat.zero_le i) (filtration_pow_mem hI h1 i)

theorem filtration_conj_sub_mem_succ (hI : Filt l I N) {α : Sˣ} (h : (α : S) - 1 ∈ I 1) {k : ℕ} {s : S}
    (hs : s ∈ I k) : α * s * (α⁻¹ : Sˣ) - s ∈ I (k + 1) := by
  have h1 := hI.2.2.1 _ _ _ h _ hs
  have h2 := hI.2.2.1 _ _ _ hs _ h
  rw [Nat.add_comm] at h1
  have h3 := hI.2.2.1 _ _ _ (sub_mem h1 h2) _ (filtration_inv_mem_zero hI h)
  have e : (((α : S) - 1) * s - s * ((α : S) - 1)) * (α⁻¹ : Sˣ) = α * s * (α⁻¹ : Sˣ) - s := by
    have e1 : ((α : S) - 1) * s - s * ((α : S) - 1) = α * s - s * α := by noncomm_ring
    rw [e1, sub_mul, mul_assoc s, Units.mul_inv, mul_one]
  rwa [e] at h3

theorem psiEq_generator_none {X : Type} {α β : Sˣ} {ξ : X → Sˣ}
    {ψ : T l (Option (X × ℕ)) →ₐ[ZMod l] S} (h : PsiEq l α β ξ ψ) :
    ψ (FreeAlgebra.ι (ZMod l) none) = β - 1 := by
  have h1 := h.1
  rw [oneAddExtraGenerator, map_add, map_one] at h1
  rw [← h1, add_sub_cancel_left]

theorem psiEq_generator_some_zero {X : Type} {α β : Sˣ} {ξ : X → Sˣ}
    {ψ : T l (Option (X × ℕ)) →ₐ[ZMod l] S} (h : PsiEq l α β ξ ψ) (x : X) :
    ψ (FreeAlgebra.ι (ZMod l) (some (x, 0))) = ξ x - 1 := by
  have h1 := h.2.1 x
  rw [oneAddGenerator, map_add, map_one] at h1
  rw [← h1, add_sub_cancel_left]

theorem psiEq_generator_mem_filtration (hI : Filt l I N) {X : Type} {α β : Sˣ} {ξ : X → Sˣ}
    {ψ : T l (Option (X × ℕ)) →ₐ[ZMod l] S} (hα : (α : S) - 1 ∈ I 1) (hβ : (β : S) - 1 ∈ I 1)
    (hξ : ∀ x : X, (ξ x : S) - 1 ∈ I 1) (h : PsiEq l α β ξ ψ) (y : Option (X × ℕ)) :
    ψ (FreeAlgebra.ι (ZMod l) y) ∈ I (wtY y) := by
  rcases y with _ | ⟨x, j⟩
  · rw [psiEq_generator_none h]; exact hβ
  · induction j with
    | zero => rw [psiEq_generator_some_zero h]; exact hξ x
    | succ j ih => rw [h.2.2]; exact filtration_conj_sub_mem_succ hI hα ih

theorem psiEq_map_orderFiltration (hI : Filt l I N) {X : Type} {α β : Sˣ} {ξ : X → Sˣ}
    {ψ : T l (Option (X × ℕ)) →ₐ[ZMod l] S} (hα : (α : S) - 1 ∈ I 1) (hβ : (β : S) - 1 ∈ I 1)
    (hξ : ∀ x : X, (ξ x : S) - 1 ∈ I 1) (h : PsiEq l α β ξ ψ) (k : ℕ) :
    ∀ t ∈ J l (wtY (X := X)) k, ψ t ∈ I k :=
  algHom_orderFiltration_mem l wtY I hI.1 hI.2.1 hI.2.2.1 ψ (psiEq_generator_mem_filtration hI hα hβ hξ h) k
end

theorem exists_algHom_psiEq {X S : Type} [Ring S] [Algebra (ZMod l) S] (α β : Sˣ) (ξ : X → Sˣ) :
    ∃ ψ : T l (Option (X × ℕ)) →ₐ[ZMod l] S, PsiEq l α β ξ ψ := by
  refine ⟨FreeAlgebra.lift (ZMod l) fun y : Option (X × ℕ) => y.elim ((β : S) - 1)
    fun p : X × ℕ => (fun s : S => α * s * (α⁻¹ : Sˣ) - s)^[p.2] ((ξ p.1 : S) - 1), ?_, ?_, ?_⟩
  · simp [oneAddExtraGenerator]
  · intro x; simp [oneAddGenerator]
  · intro x j
    simp only [FreeAlgebra.lift_ι_apply, Option.elim_some, Function.iterate_succ_apply']

theorem filteredAlgebraMapExists_holds (l : ℕ) [Fact l.Prime] : FilteredAlgebraMapExists l := by
  intro X S _ _ I N α β ξ hI hα hβ hξ
  obtain ⟨ψ, h⟩ := exists_algHom_psiEq l α β ξ
  exact ⟨ψ, h, psiEq_map_orderFiltration hI hα hβ hξ h⟩

theorem filteredAlgebraMapsAgree_holds (l : ℕ) [Fact l.Prime] : FilteredAlgebraMapsAgree l := by
  intro X S _ _ I N α β α' β' ξ ξ' ψ ψ' hI hα hβ hξ hα' hβ' hξ' hαα h h'
  refine algHom_sub_orderFiltration_mem_succ l wtY I hI.1 hI.2.1 hI.2.2.1 ψ ψ' (psiEq_generator_mem_filtration hI hα hβ hξ h) ?_
  rintro (_ | ⟨x, j⟩)
  · rw [psiEq_generator_none h, psiEq_generator_none h', sub_sub_sub_cancel_right]; exact hβ'
  · induction j with
    | zero =>
      rw [psiEq_generator_some_zero h, psiEq_generator_some_zero h', sub_sub_sub_cancel_right]; exact hξ' x
    | succ j ih =>
      have hs : ψ (FreeAlgebra.ι (ZMod l) (some (x, j))) ∈ I (j + 1) :=
        psiEq_generator_mem_filtration hI hα hβ hξ h (some (x, j))
      have ih' : ψ' (FreeAlgebra.ι (ZMod l) (some (x, j))) -
        ψ (FreeAlgebra.ι (ZMod l) (some (x, j))) ∈ I (j + 2) := ih
      rw [h.2.2, h'.2.2]
      generalize ψ (FreeAlgebra.ι (ZMod l) (some (x, j))) = s at hs ih' ⊢
      generalize ψ' (FreeAlgebra.ι (ZMod l) (some (x, j))) = s' at ih' ⊢
      have hm := hI.2.2.1
      have h1 : _ ∈ I (j + 3) := filtration_conj_sub_mem_succ hI hα' ih'
      have h2 := hm _ _ _ (hm _ _ _ hαα _ hs) _ (filtration_inv_mem_zero hI hα')
      have h3 := hm _ _ _ (hm _ _ _ (filtration_inv_mem_zero hI hα') _ hαα) _ (filtration_inv_mem_zero hI hα)
      have e3 : ((α'⁻¹ : Sˣ) : S) * ((α' : S) - α) * (α⁻¹ : Sˣ) = (α⁻¹ : Sˣ) - (α'⁻¹ : Sˣ) := by
        rw [mul_sub, Units.inv_mul, sub_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
      rw [e3] at h3
      have h4 := hm _ _ _ (hm _ _ _ (filtration_mem_zero_of_sub_one_mem hI hα) _ hs) _ h3
      rw [show 2 + (j + 1) + 0 = j + 3 by omega] at h2
      rw [show 0 + (j + 1) + (0 + 2 + 0) = j + 3 by omega] at h4
      have h5 := sub_mem (add_mem h1 h2) h4
      show _ ∈ I (j + 3)
      convert h5 using 1
      noncomm_ring

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
