import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RRegular2

variable {R : Type} [CommRing R]

def consIncl (I : Ideal R) (a : ℕ) : (I × (Fin a → R)) →ₗ[R] (Fin (a + 1) → R) where
  toFun p := Fin.cons (p.1 : R) p.2
  map_add' p q := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp
  map_smul' c p := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp

def consScale (I : Ideal R) (a : ℕ) (y : I) : (Fin (a + 1) → R) →ₗ[R] (I × (Fin a → R)) where
  toFun v := (v 0 • y, Fin.tail v)
  map_add' v w := by
    ext <;> simp [add_smul, Fin.tail]
  map_smul' c v := by
    ext <;> simp [mul_smul, Fin.tail]

theorem consIncl_consScale (I : Ideal R) (a : ℕ) (y : I) :
    consIncl I a ∘ₗ consScale I a y =
      Matrix.toLin' (Matrix.diagonal (Fin.cons (y : R) (fun _ => 1) : Fin (a + 1) → R)) := by
  apply LinearMap.ext; intro v
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [consIncl, consScale, Matrix.mulVec_diagonal, mul_comm]
  · simp [consIncl, consScale, Matrix.mulVec_diagonal, Fin.tail]

theorem isPrincipal_of_prod_equiv [IsDomain R] (I : Ideal R) {a b : ℕ}
    (e : (I × (Fin a → R)) ≃ₗ[R] (Fin b → R)) : I.IsPrincipal := by
  classical
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  obtain ⟨c, hcI, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hb : b = a + 1 := by
    apply le_antisymm
    · have hinj : Function.Injective (consIncl I a ∘ₗ e.symm.toLinearMap) := by
        intro v w hvw
        apply e.symm.injective
        have := congrArg (fun u => (Fin.consEquiv (fun _ => R)).symm u) hvw
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hvw
        refine Prod.ext (Subtype.ext ?_) ?_
        · have := congrFun hvw 0
          simpa [consIncl] using this
        · funext k
          have := congrFun hvw k.succ
          simpa [consIncl] using this
      have := LinearMap.finrank_le_finrank_of_injective hinj
      simpa using this
    · have hinj : Function.Injective (e.toLinearMap ∘ₗ consScale I a ⟨c, hcI⟩) := by
        intro v w hvw
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hvw
        have h2 := e.injective hvw
        simp only [consScale, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h2
        obtain ⟨h0, ht⟩ := h2
        have h0' : v 0 * c = w 0 * c := by
          have := congrArg Subtype.val h0
          simpa using this
        have h00 : v 0 = w 0 := mul_right_cancel₀ hc0 h0'
        funext j
        refine Fin.cases h00 (fun k => ?_) j
        exact congrFun ht k
      have := LinearMap.finrank_le_finrank_of_injective hinj
      simpa using this
  subst hb
  let φ : (Fin (a + 1) → R) →ₗ[R] (Fin (a + 1) → R) := consIncl I a ∘ₗ e.symm.toLinearMap
  have hdvd : ∀ y : I, LinearMap.det φ ∣ (y : R) := by
    intro y
    have h := congrArg LinearMap.det (show φ ∘ₗ (e.toLinearMap ∘ₗ consScale I a y) =
        consIncl I a ∘ₗ consScale I a y by
      apply LinearMap.ext; intro v; simp [φ])
    rw [consIncl_consScale, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_succ,
      LinearMap.det_comp] at h
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const_one, mul_one] at h
    exact ⟨_, h.symm⟩
  have hmem : LinearMap.det φ ∈ I := by
    rw [← LinearMap.det_toMatrix', Matrix.det_succ_row_zero]
    refine Ideal.sum_mem _ fun j _ => ?_
    refine I.mul_mem_right _ (I.mul_mem_left _ ?_)
    rw [LinearMap.toMatrix'_apply]
    simp only [φ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, consIncl,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero]
    exact Subtype.mem _
  refine ⟨⟨LinearMap.det φ, le_antisymm ?_ ?_⟩⟩
  · intro y hy
    exact Ideal.mem_span_singleton.mpr (hdvd ⟨y, hy⟩)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hmem

end ArtinAllFieldsProofs.RRegular2
