import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.AugmentationNilpotence.AugmentationPowers
namespace AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
open MonoidAlgebra
noncomputable section

variable {F : Type} [Group F]

def quotientModPMonoidHom (p : ℕ) (N : Subgroup F) [N.Normal] : F →* MonoidAlgebra (ZMod p) (F ⧸ N) :=
  (of (ZMod p) (F ⧸ N)).comp (QuotientGroup.mk' N)

def quotientModPAlgHom (p : ℕ) (N : Subgroup F) [N.Normal] :
    MonoidAlgebra ℤ F →ₐ[ℤ] MonoidAlgebra (ZMod p) (F ⧸ N) :=
  MonoidAlgebra.lift ℤ (MonoidAlgebra (ZMod p) (F ⧸ N)) F (quotientModPMonoidHom p N)

theorem quotientModPAlgHom_of (p : ℕ) (N : Subgroup F) [N.Normal] (g : F) :
    quotientModPAlgHom p N (of ℤ F g) = quotientModPMonoidHom p N g := by
  simp [quotientModPAlgHom]

theorem of_out_sub_of_mem_augmentationSpan (N : Subgroup F) [N.Normal] (g : F) :
    of ℤ F ((g : F ⧸ N).out) - of ℤ F g ∈ augmentationSpan N 1 := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
  rw [hn, map_mul, ← mul_sub_one, of_mul_of_sub_one_eq_conj]
  refine Submodule.subset_span ⟨[g * n * g⁻¹], ?_, rfl, g, ?_⟩
  · intro v hv; rw [List.mem_singleton.mp hv]; exact ‹N.Normal›.conj_mem _ n.2 g
  · rw [augmentationProd_cons, augmentationProd_nil, mul_one]

theorem mem_augmentationSpan_sup_of_quotientModPAlgHom_eq_zero (p : ℕ) (N : Subgroup F) [N.Normal] (x : MonoidAlgebra ℤ F)
    (hx : quotientModPAlgHom p N x = 0) : x ∈ augmentationSpan N 1 ⊔ powMultiples p 1 := by
  set B := augmentationSpan N 1 ⊔ powMultiples (F := F) p 1
  have hp : ∀ m : MonoidAlgebra ℤ F, ((p : ℤ) • B.mkQ m) = 0 := by
    intro m
    rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine Submodule.mem_sup_right (Submodule.subset_span ⟨m, ?_⟩)
    rw [pow_one, zsmul_eq_mul]; push_cast; rfl
  let ψ : MonoidAlgebra (ZMod p) (F ⧸ N) →+ (MonoidAlgebra ℤ F ⧸ B) :=
    (Finsupp.liftAddHom fun q : F ⧸ N =>
      ZMod.lift p ⟨zmultiplesHom _ (B.mkQ (of ℤ F q.out)), by simpa using hp _⟩).comp
      (MonoidAlgebra.coeffAddEquiv (R := ZMod p) (M := F ⧸ N)).toAddMonoidHom
  have key : ∀ y, ψ (quotientModPAlgHom p N y) = B.mkQ y := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add]
    | single g r =>
      have e1 : single g r = r • of ℤ F g := by rw [of_apply, smul_single', mul_one]
      have e2 : quotientModPMonoidHom p N g = single ((g : F ⧸ N)) ((1 : ℤ) : ZMod p) := by
        simp [quotientModPMonoidHom]
      rw [e1, map_zsmul, map_zsmul, map_zsmul, quotientModPAlgHom_of, e2]
      congr 1
      have e3 : ψ (single ((g : F ⧸ N)) ((1 : ℤ) : ZMod p)) = B.mkQ (of ℤ F ((g : F ⧸ N).out)) := by
        show (Finsupp.liftAddHom _) (Finsupp.single _ _) = _
        rw [Finsupp.liftAddHom_apply_single, ZMod.lift_coe]
        simp
      rw [e3, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact Submodule.mem_sup_left (of_out_sub_of_mem_augmentationSpan N g)
  have := key x
  rw [hx, map_zero] at this
  exact (Submodule.Quotient.mk_eq_zero B).mp this.symm

end
end AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
