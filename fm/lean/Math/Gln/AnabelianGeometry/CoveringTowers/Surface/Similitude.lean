import Gln.AnabelianGeometry.CoveringTowers.Surface.Demushkin
import Gln.AnabelianGeometry.CoveringTowers.Surface.Lyndon

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix

namespace Surface

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R] {v w : l ⊕ l → R}

theorem exists_symplectic_of_isUnit_pairing (h : IsUnit (v ⬝ᵥ J l R *ᵥ w)) :
    ∃ A ∈ symplecticGroup l R, v ᵥ* A = w := by
  obtain ⟨c, hc⟩ := h.exists_left_inv
  obtain ⟨d, rfl⟩ : ∃ d, w = v + d := ⟨w - v, by abel⟩
  have alt (u : l ⊕ l → R) : u ⬝ᵥ J l R *ᵥ u = 0 := by
    simp [J, dotProduct, fromBlocks_mulVec, neg_mulVec, mul_comm]
  rw [mulVec_add, dotProduct_add, alt, zero_add] at hc
  refine ⟨1 + c • vecMulVec (J l R *ᵥ d) d, SymplecticGroup.mem_iff'.2 ?_, ?_⟩
  · have h₁ : J l R *ᵥ J l R *ᵥ d = -d := by rw [mulVec_mulVec, J_squared, neg_mulVec, one_mulVec]
    have h₂ : (J l R *ᵥ d) ᵥ* J l R = d := by
      rw [← mulVec_transpose, J_transpose, neg_mulVec, h₁, neg_neg]
    rw [transpose_add, transpose_one, transpose_smul, transpose_vecMulVec, add_mul, one_mul,
      smul_mul_assoc, vecMulVec_mul, h₂, mul_add, mul_one, mul_smul_comm, add_mul, smul_mul_assoc,
      vecMulVec_mul_vecMulVec, alt, mul_vecMulVec, h₁]
    simp
  · rw [vecMul_add, vecMul_one, vecMul_smul, vecMul_vecMulVec, smul_smul, hc, one_smul]

theorem exists_symplectic_vecMul_eq [IsLocalRing R] {i j : l ⊕ l} (hv : IsUnit (v i))
    (hw : IsUnit (w j)) : ∃ A ∈ symplecticGroup l R, v ᵥ* A = w := by
  obtain ⟨u, hvu, hwu⟩ : ∃ u, IsUnit (v ⬝ᵥ u) ∧ IsUnit (w ⬝ᵥ u) := by
    by_cases hi : IsUnit (w i)
    · exact ⟨Pi.single i 1, by simpa, by simpa⟩
    by_cases hj : IsUnit (v j)
    · exact ⟨Pi.single j 1, by simpa, by simpa⟩
    refine ⟨Pi.single i 1 + Pi.single j 1, ?_⟩
    simp only [← IsLocalRing.residue_ne_zero_iff_isUnit, ne_eq, not_not] at hv hw hi hj ⊢
    simp only [dotProduct_add, dotProduct_single, mul_one, map_add, hi, hj, add_zero, zero_add]
    exact ⟨hv, hw⟩
  obtain ⟨A, hA, hvA⟩ := exists_symplectic_of_isUnit_pairing (v := v) (w := J l R *ᵥ u) <| by
    simpa [J_squared, neg_mulVec]
  obtain ⟨B, hB, hwB⟩ := exists_symplectic_of_isUnit_pairing (v := J l R *ᵥ u) (w := w) <| by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    simpa [J_squared]
  exact ⟨A * B, mul_mem hA hB, by rw [← vecMul_vecMul, hvA, hwB]⟩

end Surface

namespace SurfaceGroup

variable {p g : ℕ} [Fact p.Prime]

theorem abelianize_presentation (u : FreeProP p (Fin g ⊕ Fin g)) :
    abelianize p g (presentation p g u) = FreeProP.abelianize p _ u :=
  DFunLike.congr_fun (FreeProP.hom_ext (f := (abelianize p g).comp (presentation p g)) (by simp)) u

theorem presentation_relator : presentation p g (relator p g) = 1 := by simp [map_surfaceRelator]

theorem exists_equiv_of_similitude {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p]} {m : ℤ_[p]}
    (hm : IsUnit m) (hA : A * J (Fin g) ℤ_[p] * Aᵀ = m • J (Fin g) ℤ_[p]) :
    ∃ φ : SurfaceGroup p g ≃ₜ* SurfaceGroup p g,
      ∀ x, (abelianize p g (φ x)).toAdd = A *ᵥ (abelianize p g x).toAdd := by
  have hu : IsUnit (A * J (Fin g) ℤ_[p] * Aᵀ).det := by
    rw [hA, det_smul]
    exact (hm.pow _).mul (isUnit_det_J _ _)
  rw [mul_assoc, det_mul] at hu
  obtain ⟨φ, hφ, hφA⟩ := exists_equiv_relator_of_matrix (w := padicPow (relator p g) m)
    (by rw [exponents, map_padicPow, toAdd_padicPow, ← exponents, exponents_relator, smul_zero])
    ((isUnit_iff_isUnit_det A).2 (isUnit_of_mul_isUnit_left hu))
    (by rw [quadraticPart_padicPow (exponents_relator g), quadraticPart_relator, hA, smul_neg])
  obtain ⟨ψ, hψ⟩ : ∃ ψ : SurfaceGroup p g →ₜ* SurfaceGroup p g,
      ∀ u, ψ (presentation p g u) = presentation p g (φ u) := by
    refine ⟨_, Profinite.descend_apply _ (presentation_surjective p g)
      ((presentation p g).comp (φ : FreeProP p _ →ₜ* FreeProP p _)) <|
        (ker_presentation p g).le.trans (consequences_le (Profinite.isClosed_ker _) ?_)⟩
    change presentation p g (φ (relator p g)) = 1
    rw [hφ, map_padicPow, presentation_relator, one_padicPow]
  have hs : Function.Surjective ψ := fun x =>
    let ⟨u, hu⟩ := (presentation_surjective p g).comp φ.surjective x
    ⟨_, (hψ u).trans hu⟩
  have hb : Function.Bijective ψ := ⟨IsTopologicallyFG.injective_of_surjective ψ hs, hs⟩
  refine ⟨Profinite.equivOfBijective ψ hb, (presentation_surjective p g).forall.2 fun u => ?_⟩
  rw [Profinite.equivOfBijective_apply, hψ, abelianize_presentation, abelianize_presentation]
  exact hφA u

theorem exists_multiplier {x : Fin g ⊕ Fin g → SurfaceGroup p g} (hx : surfaceRelator x ∈ derived ⊤ 2)
    {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p]}
    (hA : ∀ i j, A i j = (abelianize p g (x j)).toAdd i) :
    ∃ m : ℤ_[p], A * J (Fin g) ℤ_[p] * Aᵀ = m • J (Fin g) ℤ_[p] := by
  choose y hy using fun i => presentation_surjective p g (x i)
  obtain rfl : A = exponentMatrix (FreeProP.lift p y) := by
    ext i j
    simp [hA, exponentMatrix, exponents, ← hy, abelianize_presentation]
  have hπ := FreeProP.abelianize_surjective p (Fin g ⊕ Fin g)
  obtain ⟨a, ha⟩ := (exists_fox_eq_smul_iff_mem_derived hπ (exponents_relator g) presentation_relator
    ((ker_presentation p g).le.trans le_sup_left) (FreeProP.lift p y (relator p g))).2 <| by
      rw [FreeProP.ker_abelianize, map_derived_top _ (presentation_surjective p g), derived_derived]
      simpa only [map_surfaceRelator, FreeProP.lift_gen, hy]
  have := quadraticPart_eq_smul hπ (FreeProP.ker_abelianize p _).le (exponents_relator g) ha
  rw [quadraticPart_apply _ (exponents_relator g), quadraticPart_relator] at this
  exact ⟨_, by simpa using this⟩

theorem exists_equiv_gen_mem_iff {U : Subgroup (SurfaceGroup p g)}
    (hU : IsOpen (U : Set (SurfaceGroup p g))) (hp : U.index = p) (i₀ : Fin g) :
    ∃ φ : SurfaceGroup p g ≃ₜ* SurfaceGroup p g, ∀ i, φ (gen p g i) ∈ U ↔ i ≠ .inl i₀ := by
  have : U.Normal := Subgroup.normalizer_eq_top_iff.1 <| top_unique <|
    (isOpenIn_top_iff.2 hU).le_normalizer_of_relIndex_eq p isClosed_univ (by simpa)
  have : DiscreteTopology (SurfaceGroup p g ⧸ U) := QuotientGroup.discreteTopology hU
  obtain ⟨j, hj⟩ : ∃ j, gen p g j ∉ U := by
    by_contra! h
    rw [(topologicallyGenerates p g).eq_top (U.isClosed_of_isOpen hU) (Set.range_subset_iff.2 h),
      Subgroup.index_top] at hp
    exact (Fact.out : p.Prime).ne_one hp.symm
  rw [← QuotientGroup.eq_one_iff] at hj
  set t : SurfaceGroup p g ⧸ U := QuotientGroup.mk (gen p g j)
  have power (i) : ∃ n : ℤ_[p], padicPow t n = gen p g i ∧ (i = j → IsUnit n) := by
    by_cases h : i = j
    · exact ⟨1, by rw [padicPow_one, h], fun _ => isUnit_one⟩
    · obtain ⟨n, hn⟩ := mem_zpowers_of_prime_card (g' := QuotientGroup.mk (gen p g i)) hp hj
      exact ⟨n, (padicPow_intCast t n).trans hn, fun h' => (h h').elim⟩
  choose n hn hnj using power
  let f : SurfaceGroup p g →ₜ* SurfaceGroup p g ⧸ U :=
    ⟨.mk' (fun x => padicPow t (n ⬝ᵥ (abelianize p g x).toAdd)) (by simp [padicPow_add]),
      (continuous_padicPow_right t).comp <|
        continuous_const.dotProduct (continuous_toAdd.comp (abelianize p g).continuous)⟩
  have hf (x) : f x = padicPow t (n ⬝ᵥ (abelianize p g x).toAdd) := rfl
  have hfU : Profinite.quotientMap U = f := hom_ext fun i => by simp [hf, hn]
  obtain ⟨A, hA, hnA⟩ := Surface.exists_symplectic_vecMul_eq (v := n) (w := Pi.single (.inl i₀) 1)
    (j := .inl i₀) (hnj j rfl) (by simp)
  obtain ⟨φ, hφ⟩ := exists_equiv_of_similitude isUnit_one
    ((SymplecticGroup.mem_iff.1 hA).trans (one_smul _ _).symm)
  refine ⟨φ, fun i => ?_⟩
  rw [← QuotientGroup.eq_one_iff, ← Profinite.quotientMap_apply, hfU, hf, hφ, dotProduct_mulVec, hnA]
  by_cases h : i = .inl i₀ <;> simp [h, hj]

end SurfaceGroup

end MainClauses.AnabelianReciprocity.Tower
