import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.IdempotentImage

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open scoped nonZeroDivisors

theorem linearIndependent_of_span_eq_of_finrank {K : Type*} [Field K] {n m : ℕ} (W : Submodule K (Fin n → K))
    (hW : Module.finrank K W = m) (v : Fin m → (Fin n → K))
    (hsp : Submodule.span K (Set.range v) = W) : LinearIndependent K v := by
  have hin : ∀ j, v j ∈ W := fun j => hsp ▸ Submodule.subset_span ⟨j, rfl⟩
  let v' : Fin m → W := fun j => ⟨_, hin j⟩
  have hv : ⊤ ≤ Submodule.span K (Set.range v') := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Submodule.map W.subtype (Submodule.span K (Set.range v')) := by
      rw [Submodule.map_span, ← Set.range_comp]
      change x ∈ Submodule.span K (Set.range v)
      rw [hsp]; exact hx
    obtain ⟨y, hy, hyx⟩ := hx'
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rw [← this]; exact hy
  have hli' := linearIndependent_of_top_le_span_of_card_eq_finrank hv (by rw [Fintype.card_fin, hW])
  exact hli'.map' W.subtype (Submodule.ker_subtype W)

theorem matrix_trace_map_ringHom {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S)
    (e : Matrix (Fin n) (Fin n) R) : (e.map φ).trace = φ e.trace := by
  simp [Matrix.trace, map_sum]

theorem pid_basis {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K]
    {n m : ℕ} (e : Matrix (Fin n) (Fin n) R) (he : e * e = e) (htr : e.trace = (m : R)) :
    ∃ w : Fin m → (Fin n → R), (∀ j, e.mulVec (w j) = w j) ∧
      (∀ x, e.mulVec x = x → ∃ c : Fin m → R, x = ∑ j, c j • w j) ∧
      LinearIndependent K (fun j i => algebraMap R K (w j i)) ∧
      Submodule.span K (Set.range fun j i => algebraMap R K (w j i)) =
        LinearMap.range (e.map (algebraMap R K)).mulVecLin := by
  obtain ⟨B⟩ := nonempty_basis_range_idempotent_of_trace e he htr
  set eK := e.map (algebraMap R K)
  have heK : eK * eK = eK := by rw [← Matrix.map_mul, he]
  have htrK : eK.trace = (m : K) := by rw [matrix_trace_map_ringHom, htr, map_natCast]
  obtain ⟨BK⟩ := nonempty_basis_range_idempotent_of_trace eK heK htrK
  have hfr : Module.finrank K (LinearMap.range eK.mulVecLin) = m := by
    rw [Module.finrank_eq_card_basis BK, Fintype.card_fin]
  have hmap : ∀ x : Fin n → R, (fun i => algebraMap R K (e.mulVec x i)) =
      eK.mulVec (fun i => algebraMap R K (x i)) := by
    intro x; funext i; simp [eK, Matrix.mulVec, dotProduct, map_sum]
  let w : Fin m → (Fin n → R) := fun j => (B j : Fin n → R)
  have hw : ∀ j, e.mulVec (w j) = w j := by
    intro j
    obtain ⟨y, hy⟩ := (B j).2
    change e.mulVec y = _ at hy
    change e.mulVec (B j : Fin n → R) = B j
    rw [← hy, Matrix.mulVec_mulVec, he]
  have hR : ∀ x, e.mulVec x = x → ∃ c : Fin m → R, x = ∑ j, c j • w j := by
    intro x hx
    have hxm : x ∈ LinearMap.range e.mulVecLin := ⟨x, hx⟩
    refine ⟨fun j => B.repr ⟨x, hxm⟩ j, ?_⟩
    have := congrArg Subtype.val (B.sum_repr ⟨x, hxm⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  have hsp : Submodule.span K (Set.range fun j i => algebraMap R K (w j i)) =
      LinearMap.range eK.mulVecLin := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨fun i => algebraMap R K (w j i), ?_⟩
      change eK.mulVec _ = _
      rw [← hmap, hw j]
    · rintro v ⟨u, rfl⟩
      change eK.mulVec u ∈ _
      obtain ⟨⟨d, hd⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
        (Finset.univ : Finset (Fin n)) u
      choose u' hu' using fun i => hint i (Finset.mem_univ i)
      have hd0 : (algebraMap R K d) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
      have hdu : d • u = fun i => algebraMap R K (u' i) := by
        funext i; exact (hu' i).symm
      obtain ⟨c, hc⟩ := hR (e.mulVec u') (by rw [Matrix.mulVec_mulVec, he])
      have h2 : (algebraMap R K d) • eK.mulVec u ∈
          Submodule.span K (Set.range fun j i => algebraMap R K (w j i)) := by
        rw [algebraMap_smul, ← Matrix.mulVec_smul, hdu, ← hmap, hc]
        have e3 : (fun i => algebraMap R K ((∑ j, c j • w j) i)) =
            ∑ j, algebraMap R K (c j) • fun i => algebraMap R K (w j i) := by
          funext i; simp [Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
        rw [e3]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have h3 := Submodule.smul_mem _ (algebraMap R K d)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ hd0, one_smul] at h3
  exact ⟨w, hw, hR, linearIndependent_of_span_eq_of_finrank _ hfr _ hsp, hsp⟩

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
