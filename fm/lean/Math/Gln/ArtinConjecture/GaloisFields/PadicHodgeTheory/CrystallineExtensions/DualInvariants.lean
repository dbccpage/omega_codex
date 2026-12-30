import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.PositiveWeightVanishing

set_option autoImplicit false
set_option maxHeartbeats 800000

open PadicHodge PadicHodge.G PadicHodge.W ArtinSoluble.P ArtinGalois.TateSenFontaineInputs Filter Topology
open scoped TensorProduct

attribute [-instance] DworkFamily.St.instAlgebraPadicIntBdR DworkFamily.St.instCommRingBdR

namespace ArtinGaloisProofs.CrystallineDeRhamInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def av {n : ℕ} (r : LRep p n) (g : Γ p) : (Fin n → BdRScalarExtension p) →ₗ[Qp p] (Fin n → BdRScalarExtension p) where
  toFun X i := ∑ j, (r g).val i j • algClosureTensorMap (σD g) (X j)
  map_add' X Y := by
    funext i; simp [smul_add, Finset.sum_add_distrib]
  map_smul' a X := by
    funext i; simp [Finset.smul_sum, smul_smul, mul_comm]

theorem vectorAction_apply {n : ℕ} (r : LRep p n) (g : Γ p) (X : Fin n → BdRScalarExtension p) (i : Fin n) :
    av r g X i = ∑ j, (r g).val i j • algClosureTensorMap (σD g) (X j) := rfl

def co {n : ℕ} (u : Fin n → Qp p) : Fin n → BdRScalarExtension p := fun i => algebraMap (Qp p) (BdRScalarExtension p) (u i)

theorem av_co_eq_co_mulVec {n : ℕ} (r : LRep p n) (g : Γ p) (u : Fin n → Qp p) :
    av r g (co u) = co ((r g).val.mulVec u) := by
  funext i
  simp [vectorAction_apply, co, Matrix.mulVec, dotProduct, Algebra.smul_def, -Algebra.TensorProduct.algebraMap_apply]

theorem tri_zero {n : ℕ} {V : Type} [AddCommGroup V] [Module (Qp p) V] (S : Submodule (Qp p) V)
    (H : Subgroup (Γ p)) (M : Γ p → Matrix (Fin n) (Fin n) (Qp p)) (F : Γ p → V →ₗ[Qp p] V)
    (hM : ∀ g ∈ H, (M g).BlockTriangular id)
    (hd : ∀ i, ∀ x ∈ S, (∀ g ∈ H, M g i i • F g x = x) → x = 0)
    (X : Fin n → V) (hX : ∀ i, X i ∈ S) (hinv : ∀ g ∈ H, ∀ i, ∑ j, M g i j • F g (X j) = X i) :
    X = 0 := by
  classical
  by_contra h
  obtain ⟨i0, hi0, hmax⟩ : ∃ i0, X i0 ≠ 0 ∧ ∀ j, X j ≠ 0 → j ≤ i0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    obtain ⟨i0, h0, h1⟩ := Finset.exists_max_image ((Finset.univ : Finset (Fin n)).filter fun i => X i ≠ 0) id ⟨i, by simpa using hi⟩
    exact ⟨i0, (Finset.mem_filter.1 h0).2, fun j hj => h1 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)⟩
  refine hi0 (hd i0 _ (hX i0) fun g hg => ?_)
  refine Eq.trans ?_ (hinv g hg i0)
  symm
  refine Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0) fun j _ hj => ?_
  rcases lt_or_gt_of_ne hj with h1 | h1
  · rw [hM g hg h1, zero_smul]
  · have : X j = 0 := by
      by_contra hjn
      exact absurd (hmax j hjn) (not_le.2 h1)
    rw [this, map_zero, smul_zero]

variable {U : Type} [AddCommGroup U] [Module (Qp p) U] {n m : ℕ}
  {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U}
  (b : Module.Basis (Fin n) (Qp p) U) (b0 : Module.Basis (Fin m) (Qp p) U)
  (r : LRep p n) (hr : ∀ g ∈ H, (r g).val = LinearMap.toMatrix b b (ρ g))

include hr in
theorem base_zero (S : Submodule (Qp p) (BdRScalarExtension p))
    (ht : ∀ g ∈ H, (LinearMap.toMatrix b0 b0 (ρ g)).BlockTriangular id)
    (hd : ∀ i, ∀ x ∈ S, (∀ g ∈ H, LinearMap.toMatrix b0 b0 (ρ g) i i • algClosureTensorMap (σD g) x = x) → x = 0)
    (X : Fin n → BdRScalarExtension p) (hX : ∀ i, X i ∈ S) (hinv : ∀ g ∈ H, av r g X = X) : X = 0 := by
  classical
  let C := b0.toMatrix b
  let Y : Fin m → BdRScalarExtension p := fun i => ∑ j, C i j • X j
  have hY : Y = 0 := by
    refine tri_zero S H (fun g => LinearMap.toMatrix b0 b0 (ρ g)) (fun g => (algClosureTensorMap (σD g)).toLinearMap)
      ht hd Y (fun i => S.sum_mem fun j _ => S.smul_mem _ (hX j)) fun g hg i => ?_
    have e : LinearMap.toMatrix b0 b0 (ρ g) * C = C * (r g).val := by
      rw [hr g hg, linearMap_toMatrix_mul_basis_toMatrix, basis_toMatrix_mul_linearMap_toMatrix]
    simp only [Y, map_sum, map_smul, AlgHom.toLinearMap_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have e2 : ∀ k, X k = ∑ j, (r g).val k j • algClosureTensorMap (σD g) (X j) := fun k => by
      conv_lhs => rw [← hinv g hg]
      rfl
    conv_rhs => simp only [fun k => congrArg (C i k • ·) (e2 k), Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (γ := Fin n) (f := fun k j => (C i k * (r g).val k j) • algClosureTensorMap (σD g) (X j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, ← Finset.sum_smul]
    congr 1
    have := congrFun (congrFun e i) j
    simpa [Matrix.mul_apply] using this
  funext k
  have e : b.toMatrix b0 * C = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  have e3 : ∑ i, b.toMatrix b0 k i • Y i = X k := by
    simp only [Y, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, e, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← e3, hY]; simp

theorem one_ne : (1 : BdRScalarExtension p) ≠ 0 := by
  intro h
  have h1 : pQ (1 : Qp p ⊗[ℤ_[p]] BdRPlus p) = pQ 0 := by rw [map_one, map_zero, h]
  have h2 := congrArg (fun x => thD p (evP (1 : Γ p) x)) (pQ_injective h1)
  simp only [map_one, map_zero] at h2
  exact one_ne_zero h2

theorem co_inj {n : ℕ} : Function.Injective (co (p := p) (n := n)) := by
  have : Nontrivial (BdRScalarExtension p) := ⟨⟨1, 0, one_ne⟩⟩
  exact fun u v h => funext fun i => (algebraMap (Qp p) (BdRScalarExtension p)).injective (congrFun h i)

theorem generic_ne {η : Γ p → (Qp p)ˣ} (hg : Generic H (ofChar η)) :
    ¬ ∀ g ∈ H, (epsL g : Qp p) * (η g⁻¹ : Qp p) = 1 := by
  intro h
  refine hg ⟨((1 : Qp p) ⊗ₜ[ℤ_[p]] (1 : BdR p)) ⊗ₜ[Qp p] (LinearMap.id : Module.Dual (Qp p) (Qp p)),
    Submodule.subset_span ⟨1, ?_, _, rfl⟩, ?_, fun g hgH => ?_⟩
  · have := JB_mem_Be (p := p) (b := 1) (mem_BeM_iff_frobenius_fixed.2 (map_one _))
    rwa [map_one] at this
  · intro h0
    have := congrArg ((TensorProduct.rid (Qp p) (BdRScalarExtension p)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (LinearMap.applyₗ (1 : Qp p))) h0
    simp at this
    exact one_ne (by rw [Algebra.TensorProduct.one_def]; exact this)
  · change algClosureTensorMap (σD g) ((1 : Qp p) ⊗ₜ[ℤ_[p]] (1 : BdR p)) ⊗ₜ[Qp p] _ = _
    rw [show ((1 : Qp p) ⊗ₜ[ℤ_[p]] (1 : BdR p)) = (1 : BdRScalarExtension p) from rfl, map_one]
    congr 1
    refine LinearMap.ext fun x => ?_
    simp [twist, ofChar, ← mul_assoc, h g hgH]

theorem inv0_dualR_eq_bot {η : Fin m → Γ p → (Qp p)ˣ}
    (ht : ∀ g ∈ H, (LinearMap.toMatrix b0 b0 (ρ g)).BlockTriangular id ∧
      ∀ i, LinearMap.toMatrix b0 b0 (ρ g) i i = η i g)
    (hgen : ∀ i, Generic H (ofChar (η i))) : galoisInvariantsSpan₂ H (tateDualRep ρ) = ⊥ := by
  classical
  refine Submodule.span_eq_bot.2 fun φ hφ => ?_
  by_contra h
  obtain ⟨i0, hi0, hmin⟩ : ∃ i0, φ (b0 i0) ≠ 0 ∧ ∀ j, φ (b0 j) ≠ 0 → i0 ≤ j := by
    have hne : (Finset.univ.filter fun i => φ (b0 i) ≠ 0).Nonempty := by
      by_contra hne
      refine h (b0.ext fun i => ?_)
      by_contra hi
      exact hne ⟨i, by simpa using hi⟩
    obtain ⟨i0, h0, h1⟩ := Finset.exists_min_image _ id hne
    exact ⟨i0, (Finset.mem_filter.1 h0).2, fun j hj => h1 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)⟩
  refine generic_ne (hgen i0) fun g hg => ?_
  refine mul_right_cancel₀ hi0 ?_
  rw [one_mul]
  refine Eq.trans ?_ (LinearMap.congr_fun (hφ g hg) (b0 i0))
  change _ = (epsL g : Qp p) * φ (ρ g⁻¹ (b0 _))
  rw [mul_assoc]
  congr 1
  have e : ρ g⁻¹ (b0 i0) = ∑ j, LinearMap.toMatrix b0 b0 (ρ g⁻¹) j i0 • b0 j := by
    rw [← b0.sum_repr (ρ g⁻¹ (b0 _))]
    simp [LinearMap.toMatrix_apply]
  rw [e, map_sum, Finset.sum_eq_single_of_mem i0 (Finset.mem_univ _), map_smul,
    (ht _ (H.inv_mem hg)).2, smul_eq_mul]
  intro j _ hj
  rcases lt_or_gt_of_ne hj with h1 | h1
  · have : φ (b0 j) = 0 := by
      by_contra hjn
      exact absurd (hmin j hjn) (not_le.2 h1)
    rw [map_smul, this, smul_zero]
  · rw [(ht _ (H.inv_mem hg)).1 h1, zero_smul, map_zero]

end
end ArtinGaloisProofs.CrystallineDeRhamInclusion
