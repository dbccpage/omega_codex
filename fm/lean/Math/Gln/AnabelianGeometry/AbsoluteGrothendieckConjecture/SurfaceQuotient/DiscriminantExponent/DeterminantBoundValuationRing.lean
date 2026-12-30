import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DiscriminantExponent.LatticeDeterminant

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
open Module

section
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem uniformizer_pow_mul_dvd_det (ϖ : R) (hϖ : Irreducible ϖ) (n f m : ℕ) (hm : 1 ≤ m) (Γ : Matrix (Fin n) (Fin n) R)
    (Λ0 : Submodule R (Fin n → R)) (l : Fin f → Fin n → R) (hΓ : ∀ i, Γ i ∈ Λ0)
    (hl : ∀ i, ϖ ^ m • l i ∈ Λ0)
    (hind : ∀ c : Fin f → R, ϖ ^ (m - 1) • ∑ i, c i • l i ∈ Λ0 → ∀ i, ϖ ∣ c i) :
    ϖ ^ (m * f) ∣ Γ.det := by
  classical
  obtain ⟨k, s⟩ := Λ0.smithNormalForm (Pi.basisFun R (Fin n))
  let K : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => s.bM.repr (Γ i) j
  let Bm : Matrix (Fin n) (Fin n) R := Matrix.of fun j j' => s.bM j j'
  have hΓK : Γ = K * Bm := by
    ext i j
    have := congrFun (s.bM.sum_repr (Γ i)) j
    simp only [K, Bm, Matrix.mul_apply, Matrix.of_apply]
    rw [← this, Finset.sum_apply]
    simp
  let A : Finset (Fin k) := Finset.univ.filter fun i => ¬ s.a i ∣ ϖ ^ (m - 1)
  have h2 : ϖ ^ (m * A.card) ∣ K.det := by
    by_cases hr : Function.Surjective s.f
    · let e := Equiv.ofBijective s.f ⟨s.f.injective, hr⟩
      have hK : K = Matrix.of fun i j => s.a (e.symm j) * s.bN.repr ⟨Γ i, hΓ i⟩ (e.symm j) := by
        ext i j
        simp only [K, Matrix.of_apply]
        have hj : j = s.f (e.symm j) := (e.apply_symm_apply j).symm
        conv_lhs => rw [hj]
        exact smithNormalForm_repr_eq_mul s ⟨Γ i, hΓ i⟩ (e.symm j)
      have hd := Matrix.det_mul_row (fun j => s.a (e.symm j))
        (Matrix.of fun i j => s.bN.repr ⟨Γ i, hΓ i⟩ (e.symm j))
      simp only [Matrix.of_apply] at hd
      rw [hK, hd]
      apply Dvd.dvd.mul_right
      rw [e.symm.prod_comp (fun i => s.a i), ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i => ¬ s.a i ∣ ϖ ^ (m - 1))]
      apply Dvd.dvd.mul_right
      rw [pow_mul, ← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro i hi
      simp only [A, Finset.mem_filter] at hi
      exact irreducible_pow_dvd_of_not_dvd_pow_pred hϖ m hm (smithNormalForm_a_ne_zero s i) hi.2
    · obtain ⟨j0, hj0⟩ : ∃ j0, j0 ∉ Set.range s.f := by
        by_contra h; push Not at h; exact hr fun j => h j
      have h0 : K.det = 0 :=
        Matrix.det_eq_zero_of_column_eq_zero j0 fun i => s.repr_eq_zero_of_notMem_range ⟨Γ i, hΓ i⟩ hj0
      rw [h0]; exact dvd_zero _
  have h1 : f ≤ A.card := by
    let w : Fin f → Fin k → R := fun i i' => s.bN.repr ⟨ϖ ^ m • l i, hl i⟩ i'
    let Mt : Matrix A (Fin f) (IsLocalRing.ResidueField R) :=
      Matrix.of fun i' i => IsLocalRing.residue R (w i i'.1)
    have hinj : Function.Injective Mt.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro cb hcb
      obtain ⟨c, hc⟩ : ∃ c : Fin f → R, ∀ i, IsLocalRing.residue R (c i) = cb i :=
        ⟨fun i => (IsLocalRing.residue_surjective (cb i)).choose,
          fun i => (IsLocalRing.residue_surjective (cb i)).choose_spec⟩
      have hS : ∀ i' ∈ A, ϖ ∣ ∑ i, c i * w i i' := by
        intro i' hi'
        rw [← residue_eq_zero_iff_irreducible_dvd hϖ, map_sum]
        have := congrFun hcb ⟨i', hi'⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Mt, Matrix.of_apply,
          Pi.zero_apply] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hc i, mul_comm]
      let x : Fin n → R := ϖ ^ (m - 1) • ∑ i, c i • l i
      let y : Λ0 := ∑ i, c i • (⟨ϖ ^ m • l i, hl i⟩ : Λ0)
      have hy : (y : Fin n → R) = ϖ • x := by
        have e1 : ϖ • x = ϖ ^ m • ∑ i, c i • l i := by
          simp only [x]; rw [smul_smul, ← pow_succ', Nat.sub_add_cancel hm]
        rw [e1, Finset.smul_sum]
        simp only [y, Submodule.coe_sum, Submodule.coe_smul]
        exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      have hrx : ∀ j, s.bM.repr (y : Fin n → R) j = ϖ * s.bM.repr x j := by
        intro j; rw [hy, map_smul]; rfl
      have hwy : ∀ i', s.bN.repr y i' = ∑ i, c i * w i i' := by
        intro i'
        simp only [y]
        rw [map_sum, Finsupp.finset_sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hmem : x ∈ Λ0 := by
        apply mem_of_smithNormalForm_repr_dvd s x
        · intro j hj
          have := s.repr_eq_zero_of_notMem_range y hj
          rw [hrx] at this
          exact (mul_eq_zero.mp this).resolve_left hϖ.ne_zero
        · intro i'
          by_cases hi' : i' ∈ A
          · obtain ⟨S', hS'⟩ := hS i' hi'
            have h3 := smithNormalForm_repr_eq_mul s y i'
            rw [hrx, hwy, hS'] at h3
            refine ⟨S', ?_⟩
            apply mul_left_cancel₀ hϖ.ne_zero
            rw [h3]; ring
          · have ha : s.a i' ∣ ϖ ^ (m - 1) := by simpa [A] using hi'
            apply ha.trans
            simp only [x, map_smul, Finsupp.smul_apply, smul_eq_mul]
            exact dvd_mul_right _ _
      have hc0 := hind c hmem
      ext i
      rw [← hc i, Pi.zero_apply, residue_eq_zero_iff_irreducible_dvd hϖ]; exact hc0 i
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  rw [hΓK, Matrix.det_mul]
  exact Dvd.dvd.mul_right ((pow_dvd_pow ϖ (Nat.mul_le_mul_left m h1)).trans h2) _

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
