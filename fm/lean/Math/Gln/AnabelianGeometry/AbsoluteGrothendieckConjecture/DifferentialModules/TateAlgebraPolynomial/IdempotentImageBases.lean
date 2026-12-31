import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraPolynomial.PolynomialFromRelation

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix
noncomputable section

variable {r : ℕ}

def isImageBasisWithCoordinates {R : Type} [CommRing R] {m : ℕ} (Mx : Matrix (Fin r) (Fin r) R) (n : Fin m → Fin r → R)
    (L : Matrix (Fin m) (Fin r) R) : Prop :=
  (∀ j, ∃ u, n j = Mx *ᵥ u) ∧ (∀ j, L *ᵥ n j = Pi.single j 1) ∧
    ∀ u, Mx *ᵥ u = ∑ i, (L *ᵥ (Mx *ᵥ u)) i • n i

theorem exists_crd_of_idempotent {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (Mx : Matrix (Fin r) (Fin r) R) (hid : ∀ w, Mx *ᵥ (Mx *ᵥ w) = Mx *ᵥ w) :
    ∃ (m : ℕ) (n : Fin m → Fin r → R) (L : Matrix (Fin m) (Fin r) R), isImageBasisWithCoordinates Mx n L := by
  obtain ⟨m, bN⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin r)) (LinearMap.range Mx.mulVecLin)
  let f : (Fin r → R) →ₗ[R] (Fin m → R) :=
    bN.equivFun.toLinearMap ∘ₗ Mx.mulVecLin.rangeRestrict
  have hf : ∀ v (hv : v ∈ LinearMap.range Mx.mulVecLin), f v = bN.equivFun ⟨v, hv⟩ := by
    intro v hv
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    congr 1
    apply Subtype.ext
    obtain ⟨u, rfl⟩ := hv
    simp only [LinearMap.codRestrict_apply, LinearMap.rangeRestrict, Matrix.mulVecLin_apply]
    exact hid u
  have hLf : ∀ v, LinearMap.toMatrix' f *ᵥ v = f v := fun v => LinearMap.toMatrix'_mulVec f v
  refine ⟨m, fun j => (bN j : Fin r → R), LinearMap.toMatrix' f, fun j => ?_, fun j => ?_, fun u => ?_⟩
  · obtain ⟨u, hu⟩ := (bN j).2
    exact ⟨u, by show (bN j : Fin r → R) = _; rw [← hu, Matrix.mulVecLin_apply]⟩
  · rw [hLf, hf _ (bN j).2]
    funext a
    simp only [Subtype.coe_eta, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  · have hv : Mx *ᵥ u ∈ LinearMap.range Mx.mulVecLin := ⟨u, by rw [Matrix.mulVecLin_apply]⟩
    rw [hLf, hf _ hv]
    have h := bN.sum_equivFun ⟨_, hv⟩
    have h2 := congrArg Subtype.val h
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2.symm

theorem sum_smul_single_eq_mulVec_single {R : Type} [CommRing R] {m : ℕ} (e : Matrix (Fin m) (Fin m) R) (j : Fin m) :
    ∑ k, e k j • (Pi.single k (1 : R) : Fin m → R) = e *ᵥ Pi.single j 1 := by
  funext a; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]

theorem crd_change_basis {R : Type} [CommRing R] {m : ℕ} (Mx : Matrix (Fin r) (Fin r) R)
    (n : Fin m → Fin r → R) (L : Matrix (Fin m) (Fin r) R) (h : isImageBasisWithCoordinates Mx n L)
    (e : Matrix (Fin m) (Fin m) R) (he : IsUnit e.det) :
    isImageBasisWithCoordinates Mx (fun j => ∑ k, e k j • n k) (e⁻¹ * L) := by
  obtain ⟨h1, h2, h3⟩ := h
  choose u hu using h1
  refine ⟨fun j => ⟨∑ k, e k j • u k, ?_⟩, fun j => ?_, fun w => ?_⟩
  · rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mulVec_smul, hu k]
  · rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, h2]
    rw [sum_smul_single_eq_mulVec_single, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ he, Matrix.one_mulVec]
  · rw [sum_smul_sum_smul_eq]
    have : ∀ k, ∑ i, e k i * ((e⁻¹ * L) *ᵥ (Mx *ᵥ w)) i = (L *ᵥ (Mx *ᵥ w)) k := by
      intro k
      have := congrFun (show e *ᵥ ((e⁻¹ * L) *ᵥ (Mx *ᵥ w)) = L *ᵥ (Mx *ᵥ w) by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ he, Matrix.one_mul]) k
      rw [← this]; rfl
    simp_rw [this]
    exact h3 w

theorem mulVec_mem_span_of_crd {R : Type} [CommRing R] {m : ℕ} (Mx : Matrix (Fin r) (Fin r) R)
    (n : Fin m → Fin r → R) (L : Matrix (Fin m) (Fin r) R) (h : isImageBasisWithCoordinates Mx n L) (u : Fin r → R) :
    Mx *ᵥ u ∈ Submodule.span R (Set.range n) := by
  rw [h.2.2 u]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_matrix_modelRingConnection_sub_smul {CC R : Type} [Field CC] [CommRing R] {m : ℕ} (al : CC →+* R)
    (D : R → R) (A : Matrix (Fin r) (Fin r) R) (Mx : Matrix (Fin r) (Fin r) R)
    (n : Fin m → Fin r → R) (L : Matrix (Fin m) (Fin r) R) (h : isImageBasisWithCoordinates Mx n L)
    (hcomm : ∀ w, modelRingConnection D A (Mx *ᵥ w) = Mx *ᵥ modelRingConnection D A w) (x l : CC) (hl : l ≠ 0) :
    ∃ U : Matrix (Fin m) (Fin m) R, ∀ j, modelRingConnection D A (n j) - al x • n j = al l • ∑ i, U i j • n i := by
  have hv : ∀ j, ∃ u', modelRingConnection D A (n j) - al x • n j = Mx *ᵥ u' := by
    intro j
    obtain ⟨u, hu⟩ := h.1 j
    exact ⟨modelRingConnection D A u - al x • u, by rw [hu, hcomm, Matrix.mulVec_sub, Matrix.mulVec_smul]⟩
  choose u' hu' using hv
  refine ⟨fun i j => al l⁻¹ * (L *ᵥ (Mx *ᵥ u' j)) i, fun j => ?_⟩
  rw [hu' j, h.2.2 (u' j), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hl, map_one, one_mul]

end
end AbsoluteGrothendieck.DifferentialModuleFamily
