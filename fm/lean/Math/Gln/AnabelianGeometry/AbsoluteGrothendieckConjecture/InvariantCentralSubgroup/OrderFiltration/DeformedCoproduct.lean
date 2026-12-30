import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.OrderFiltration.UnipotentUnitMaps

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions TensorProduct
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem tensorMap_sub_mem_tensorFiltration_succ {Y : Type} (wt : Y → ℕ) (σ : T l Y →ₐ[ZMod l] T l Y)
    (hσ : ∀ k : ℕ, ∀ t ∈ J l wt k, σ t - t ∈ J l wt (k + 1)) (k : ℕ) :
    ∀ t ∈ J2 l wt k, Algebra.TensorProduct.map σ σ t - t ∈ J2 l wt (k + 1) := by
  have hle : J2 l wt k ≤ (J2 l wt (k + 1)).comap
      ((Algebra.TensorProduct.map σ σ).toLinearMap - LinearMap.id) := by
    refine tensorFiltration_le_of_word_mem l wt fun w w' h => ?_
    have ha := word_mem_orderFiltration l wt (le_refl (deg wt w))
    have hb := word_mem_orderFiltration l wt (le_refl (deg wt w'))
    have hb' : σ (word l w') ∈ J l wt (deg wt w') := by
      simpa using add_mem (orderFiltration_antitone₂ l wt (Nat.le_succ _) (hσ _ _ hb)) hb
    have h1 := tensorFiltration_antitone l wt (show k + 1 ≤ _ by omega) (tmul_mem_tensorFiltration l wt (hσ _ _ ha) hb')
    have h2 := tensorFiltration_antitone l wt (show k + 1 ≤ _ by omega) (tmul_mem_tensorFiltration l wt ha (hσ _ _ hb))
    have h3 := add_mem h1 h2
    rw [sub_tmul, tmul_sub, sub_add_sub_cancel] at h3
    exact h3
  exact fun t ht => hle ht

variable {X : Type}

def deformedCoproduct (w : FreeMonoid X) :
    T l (Option (X × ℕ)) →ₐ[ZMod l] T l (Option (X × ℕ)) ⊗[ZMod l] T l (Option (X × ℕ)) :=
  FreeAlgebra.lift (ZMod l) fun y : Option (X × ℕ) => y.elim (oneAddExtraGenerator l X ⊗ₜ[ZMod l] oneAddExtraGenerator l X - 1)
    fun p : X × ℕ => (fun s => Algebra.TensorProduct.map (sig l w) (sig l w) s - s)^[p.2]
      (oneAddGenerator l p.1 ⊗ₜ[ZMod l] oneAddGenerator l p.1 - 1)

theorem deformedCoproduct_none (w : FreeMonoid X) :
    deformedCoproduct l w (FreeAlgebra.ι (ZMod l) none) = oneAddExtraGenerator l X ⊗ₜ[ZMod l] oneAddExtraGenerator l X - 1 :=
  FreeAlgebra.lift_ι_apply _ _

theorem deformedCoproduct_some_zero (w : FreeMonoid X) (x : X) :
    deformedCoproduct l w (FreeAlgebra.ι (ZMod l) (some (x, 0))) = oneAddGenerator l x ⊗ₜ[ZMod l] oneAddGenerator l x - 1 :=
  FreeAlgebra.lift_ι_apply _ _

theorem deformedCoproduct_some_succ (w : FreeMonoid X) (x : X) (j : ℕ) :
    deformedCoproduct l w (FreeAlgebra.ι (ZMod l) (some (x, j + 1))) =
      Algebra.TensorProduct.map (sig l w) (sig l w)
        (deformedCoproduct l w (FreeAlgebra.ι (ZMod l) (some (x, j)))) -
      deformedCoproduct l w (FreeAlgebra.ι (ZMod l) (some (x, j))) := by
  simp only [deformedCoproduct, FreeAlgebra.lift_ι_apply, Option.elim_some, Function.iterate_succ_apply']

theorem deformedCoproduct_oneAddExtraGenerator (w : FreeMonoid X) :
    deformedCoproduct l w (oneAddExtraGenerator l X) = oneAddExtraGenerator l X ⊗ₜ[ZMod l] oneAddExtraGenerator l X := by
  have h : deformedCoproduct l w (oneAddExtraGenerator l X) = 1 + deformedCoproduct l w (FreeAlgebra.ι (ZMod l) none) := by
    rw [oneAddExtraGenerator, map_add, map_one]
  rw [h, deformedCoproduct_none, add_sub_cancel]

theorem deformedCoproduct_oneAddGenerator (w : FreeMonoid X) (x : X) :
    deformedCoproduct l w (oneAddGenerator l x) = oneAddGenerator l x ⊗ₜ[ZMod l] oneAddGenerator l x := by
  have h : deformedCoproduct l w (oneAddGenerator l x) = 1 + deformedCoproduct l w (FreeAlgebra.ι (ZMod l) (some (x, 0))) := by
    rw [oneAddGenerator, map_add, map_one]
  rw [h, deformedCoproduct_some_zero, add_sub_cancel]

theorem deformedCoproduct_lift (w v : FreeMonoid X) : deformedCoproduct l w (FreeMonoid.lift (oneAddGenerator l) v) =
    FreeMonoid.lift (oneAddGenerator l) v ⊗ₜ[ZMod l] FreeMonoid.lift (oneAddGenerator l) v := by
  refine FreeMonoid.inductionOn' v ?_ ?_
  · rw [map_one, map_one]; rfl
  · intro x v ih
    rw [map_mul, map_mul, ih, FreeMonoid.lift_eval_of, deformedCoproduct_oneAddGenerator,
      Algebra.TensorProduct.tmul_mul_tmul]

theorem twist_oneAddExtraGenerator (w : FreeMonoid X) :
    sig l w (oneAddExtraGenerator l X) = FreeMonoid.lift (oneAddGenerator l) w * oneAddExtraGenerator l X := by
  have h : sig l w (oneAddExtraGenerator l X) = 1 + sig l w (FreeAlgebra.ι (ZMod l) none) := by
    rw [oneAddExtraGenerator, map_add, map_one]
  rw [h, twist_generator_none, add_sub_cancel]

theorem deformedCoproduct_twist (w : FreeMonoid X) (t : T l (Option (X × ℕ))) :
    deformedCoproduct l w (sig l w t) = Algebra.TensorProduct.map (sig l w) (sig l w) (deformedCoproduct l w t) := by
  have h : (deformedCoproduct l w).comp (sig l w) =
      (Algebra.TensorProduct.map (sig l w) (sig l w)).comp (deformedCoproduct l w) := by
    refine FreeAlgebra.hom_ext (funext ?_)
    rintro (_ | ⟨x, j⟩)
    · simp only [Function.comp_apply, AlgHom.comp_apply]
      rw [twist_generator_none, deformedCoproduct_none, map_sub, map_sub, map_one, map_one, map_mul, deformedCoproduct_lift,
        deformedCoproduct_oneAddExtraGenerator, Algebra.TensorProduct.map_tmul, twist_oneAddExtraGenerator,
        Algebra.TensorProduct.tmul_mul_tmul]
    · simp only [Function.comp_apply, AlgHom.comp_apply]
      rw [twist_generator_some, map_add, deformedCoproduct_some_succ, add_sub_cancel]
  exact AlgHom.congr_fun h t

theorem one_add_tmul_sub_coproduct_generator {Y : Type} (y : Y) :
    ((1 : T l Y) + FreeAlgebra.ι (ZMod l) y) ⊗ₜ[ZMod l] ((1 : T l Y) + FreeAlgebra.ι (ZMod l) y)
      - 1 - cop l Y (FreeAlgebra.ι (ZMod l) y) =
      FreeAlgebra.ι (ZMod l) y ⊗ₜ[ZMod l] FreeAlgebra.ι (ZMod l) y := by
  rw [coproduct_generator, add_tmul, tmul_add, tmul_add, Algebra.TensorProduct.one_def]
  abel

theorem groupLikeDeformedCoproduct_holds (l : ℕ) [Fact l.Prime] : GroupLikeDeformedCoproduct l := by
  intro X w hw
  refine ⟨deformedCoproduct l w, ?_, ?_⟩
  · rintro (_ | ⟨x, j⟩)
    · rw [deformedCoproduct_none, oneAddExtraGenerator, one_add_tmul_sub_coproduct_generator]
      exact (tmul_mem_tensorFiltration l wtY (generator_mem_orderFiltration l (wtY (X := X)) none) (generator_mem_orderFiltration l wtY none) :)
    · induction j with
      | zero =>
        rw [deformedCoproduct_some_zero, oneAddGenerator, one_add_tmul_sub_coproduct_generator]
        exact (tmul_mem_tensorFiltration l wtY (generator_mem_orderFiltration l wtY (some (x, 0))) (generator_mem_orderFiltration l wtY (some (x, 0))) :)
      | succ j ih =>
        have h := tensorMap_sub_mem_tensorFiltration_succ l wtY (sig l w) (twistSubOneRaisesOrder_holds l X w hw) _ _ ih
        have e : Algebra.TensorProduct.map (sig l w) (sig l w)
            (cop l _ (FreeAlgebra.ι (ZMod l) (some (x, j)))) =
            cop l _ (FreeAlgebra.ι (ZMod l) (some (x, j))) +
              cop l _ (FreeAlgebra.ι (ZMod l) (some (x, j + 1))) := by
          rw [coproduct_generator, coproduct_generator, map_add, Algebra.TensorProduct.map_tmul,
            Algebra.TensorProduct.map_tmul, map_one, twist_generator_some, add_tmul, tmul_add]
          abel
        rw [map_sub, e] at h
        rw [deformedCoproduct_some_succ]
        show _ ∈ J2 l wtY (wtY (some (x, j)) + 1 + 1)
        convert h using 1
        abel
  · intro u hu
    induction hu using Submonoid.closure_induction with
    | mem u hu =>
      rcases hu with rfl | ⟨x, i, rfl⟩
      · exact deformedCoproduct_oneAddExtraGenerator l w
      · induction i with
        | zero => exact deformedCoproduct_oneAddGenerator l w x
        | succ i ih =>
          rw [pow_succ', AlgHom.mul_apply, deformedCoproduct_twist, ih, Algebra.TensorProduct.map_tmul]
    | one => rw [map_one]; rfl
    | mul a b _ _ ha hb => rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul]

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
