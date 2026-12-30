import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.ScalarCommutators.Statement

namespace AbsoluteGrothendieck.GaussFields.ScalarCommutators

theorem semilinearDeterminantCochain_holds : semilinearDeterminantCochain := by
  intro m F L M G _ _ _ _ _ _ _ π T c hm hbij hsemi hrel
  classical
  let b : Module.Basis (Fin m) L M := Module.finBasisOfFinrankEq L M hm
  let A : G → Matrix (Fin m) (Fin m) L := fun σ => Matrix.of fun i j => b.repr (T σ (b j)) i
  have hA : ∀ σ i j, A σ i j = b.repr (T σ (b j)) i := fun _ _ _ => rfl
  have hTsum : ∀ (σ : G) (v : Fin m → L), T σ (∑ j, v j • b j) = ∑ j, π σ (v j) • T σ (b j) := by
    intro σ v
    rw [map_sum]
    simp only [hsemi]
  have hrepr : ∀ (σ : G) (v : Fin m → L) (k : Fin m),
      b.repr (∑ j, v j • T σ (b j)) k = ∑ j, A σ k j * v j := by
    intro σ v k
    rw [map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, hA]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hexp : ∀ (σ : G) (j : Fin m), T σ (b j) = ∑ k, A σ k j • b k := by
    intro σ j
    simp only [hA]
    exact (b.sum_repr (T σ (b j))).symm
  have hmat : ∀ σ τ : G, A σ * (A τ).map (π σ) = c σ τ • A (σ * τ) := by
    intro σ τ
    ext k j
    have h1 : b.repr (T σ (T τ (b j))) k = ∑ i, A σ k i * π σ (A τ i j) := by
      rw [hexp τ j, hTsum, hrepr]
    have h2 : b.repr (T σ (T τ (b j))) k = c σ τ * A (σ * τ) k j := by
      rw [hrel, map_smul, Finsupp.smul_apply, smul_eq_mul, hA]
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.map_apply]
    rw [← h1, h2]
  have hne : ∀ σ : G, (A σ).det ≠ 0 := by
    intro σ h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hx : T σ (∑ j, (π σ).symm (v j) • b j) = 0 := by
      apply b.repr.injective
      ext k
      rw [hTsum]
      simp only [AlgEquiv.apply_symm_apply]
      rw [hrepr, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      have := congrFun hv k
      simpa [Matrix.mulVec, dotProduct] using this
    have hx0 : (∑ j, (π σ).symm (v j) • b j) = 0 := (hbij σ).1 (by rw [hx, map_zero])
    apply hv0
    ext j
    have := congrArg (fun y => b.repr y j) hx0
    simp only [Module.Basis.repr_sum_self, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    simpa using this
  refine ⟨fun σ => Units.mk0 _ (hne σ), ?_, ?_⟩
  · intro σ τ h
    ext
    simp only [Units.val_mk0]
    congr 1
    ext i j
    simp only [hA, h]
  · intro σ τ
    simp only [Units.val_mk0]
    have h1 := congrArg Matrix.det (hmat σ τ)
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at h1
    have h2 : ((A τ).map (π σ)).det = π σ (A τ).det := by
      rw [show (π σ (A τ).det) = ((π σ : L ≃+* L) : L →+* L) (A τ).det from rfl,
        RingHom.map_det]
      rfl
    rw [← h2, h1]

end AbsoluteGrothendieck.GaussFields.ScalarCommutators
