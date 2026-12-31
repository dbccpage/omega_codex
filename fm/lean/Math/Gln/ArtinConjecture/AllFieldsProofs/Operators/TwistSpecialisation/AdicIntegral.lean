import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFieldsProofs.AdicIntegralMap
open ArtinAllFields.EF.Op
open ArtinAllFields.Kron (IsTest IsDist)

variable {X B B' : Type} [TopologicalSpace X] [CommRing B] [CommRing B']

theorem pow_map {I : Ideal B} {J : Ideal B'} (ψ : B →+* B') (hψ : I ≤ J.comap ψ) (n : ℕ) {x : B} (hx : x ∈ I ^ n) :
    ψ x ∈ J ^ n := by
  have h1 : I.map ψ ≤ J := Ideal.map_le_iff_le_comap.2 hψ
  have h2 : ψ x ∈ (I ^ n).map ψ := Ideal.mem_map_of_mem ψ hx
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 n h2

theorem map_adic [T2Space X] {I : Ideal B} {J : Ideal B'} [IsAdicComplete I B] [IsAdicComplete J B']
    (ψ : B →+* B') (hψ : I ≤ J.comap ψ) {m : Set X → B} (hm : IsDist .univ m) {f : X → B} (hf : IsCont I f) :
    ψ (adic I m f) = adic J (fun U => ψ (m U)) (fun x => ψ (f x)) := by
  have hm' : IsDist .univ (fun U => ψ (m U)) := hm.map ψ.toAddMonoidHom
  refine sub_eq_zero.1 (IsHausdorff.haus (inferInstance : IsHausdorff J B') _ fun n => ?_)
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  refine hf.induction n (P := fun f => ψ (adic I m f) - adic J (fun U => ψ (m U)) (fun x => ψ (f x)) ∈ J ^ n)
    (fun g c k => ?_) (fun f g c d h k => ?_) fun U b t => ?_
  · exact sub_mem (pow_map ψ hψ n (adic_mem_pow hm c k))
      (adic_mem_pow hm' (c.map ψ hψ) fun x => pow_map ψ hψ n (k x))
  · have e1 := adic_add hm c d
    have e2 := adic_add hm' (c.map ψ hψ) (d.map ψ hψ)
    simp only [map_add]
    rw [e1, e2, map_add, add_sub_add_comm]
    exact add_mem h k
  · have e : (fun x => ψ (if x ∈ U then b else 0)) = fun x => if x ∈ U then ψ b else 0 :=
      funext fun x => by split_ifs <;> simp
    rw [e, adic_ite hm t, adic_ite hm' t, map_mul, sub_self]
    exact zero_mem _

theorem isCont_ite [T2Space X] {I : Ideal B} {U : Set X} (hU : IsCompact U) (hU' : IsOpen U) {χ : X → B}
    (hχ : ∀ e, IsLocallyConstant (Ideal.Quotient.mk (I ^ e) ∘ χ)) : IsCont I fun x => if x ∈ U then χ x else 0 where
  compact := by
    refine hU.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx => ?_) hU.isClosed)
    by_contra h
    exact hx (by simp [h])
  smooth e := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨V, hV, hxV, hV'⟩ := (IsLocallyConstant.iff_exists_open _).1 (hχ e) x
      refine ⟨V ∩ U, hV.inter hU', ⟨hxV, hx⟩, fun y hy => ?_⟩
      have := hV' y hy.1
      simp only [comp_apply] at this ⊢
      rw [if_pos hy.2, if_pos hx]
      exact this
    · refine ⟨Uᶜ, hU.isClosed.isOpen_compl, hx, fun y hy => ?_⟩
      simp only [comp_apply]
      rw [if_neg hy, if_neg hx]

end ArtinAllFieldsProofs.AdicIntegralMap
