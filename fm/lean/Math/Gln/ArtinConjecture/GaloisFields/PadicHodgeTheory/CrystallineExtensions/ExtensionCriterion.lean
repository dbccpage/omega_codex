import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.ExponentialSurjective

set_option autoImplicit false
set_option maxHeartbeats 800000

open PadicHodge PadicHodge.G PadicHodge.W ArtinSoluble.P ArtinGalois.TateSenFontaineInputs Filter Topology
open scoped TensorProduct

attribute [-instance] DworkFamily.St.instAlgebraPadicIntBdR DworkFamily.St.instCommRingBdR

namespace ArtinGaloisProofs.CrystallineDeRhamInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (Qp p) U] {n : ℕ}
  {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U}
  (b : Module.Basis (Fin n) (Qp p) U) (r : LRep p n) (hr : ∀ g ∈ H, (r g).val = LinearMap.toMatrix b b (ρ g))

include hr in
theorem crys_ext (hc : IsRepL H r) (W : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bcris p))
    (hW : ∀ g ∈ H, act σB r g W.val = W.val) (c : Γ p → U) (hcc : c ∈ Z1 H ρ)
    (y : Fin n → Qp p ⊗[ℤ_[p]] Bcris p)
    (hy : ∀ g ∈ H, ∀ i, ∑ j, (r g).val i j • algClosureTensorMap (σB g) (y j) - y i = algebraMap (Qp p) _ (b.equivFun (c g) i)) :
    IsCrys H (ArtinGalois.DeRhamFamilies.ext ρ c) := by
  classical
  let X : Γ p → Matrix (Fin n) (Fin 1) (Qp p) := fun g i _ => b.equivFun (c g) i
  let M : Γ p → GL (Fin n ⊕ Fin 1) (Qp p) := fun g =>
    ⟨Matrix.fromBlocks (r g).val (X g) 0 1, Matrix.fromBlocks (r g)⁻¹.val (-((r g)⁻¹.val * X g)) 0 1,
      by simp [Matrix.fromBlocks_multiply, ← Matrix.mul_assoc],
      by simp [Matrix.fromBlocks_multiply]⟩
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let R : LRep p (n + 1) := fun g => Units.map (Matrix.reindexAlgEquiv (Qp p) (Qp p) e).toMonoidHom (M g)
  let B : Module.Basis (Fin (n + 1)) (Qp p) (U × Qp p) := (b.prod (Module.Basis.singleton (Fin 1) (Qp p))).reindex e
  have hR : ∀ g ∈ H, (R g).val = LinearMap.toMatrix B B (ArtinGalois.DeRhamFamilies.ext ρ c g) := fun g hg => by
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases i with i | i <;> rcases j with j | j
    all_goals try obtain rfl := Fin.fin_one_eq_zero i
    all_goals try obtain rfl := Fin.fin_one_eq_zero j
    all_goals simp [R, M, B, X, ArtinGalois.DeRhamFamilies.ext, LinearMap.toMatrix_apply, hr g hg]
    all_goals simp [Matrix.fromBlocks, LinearMap.toMatrix_apply]
  refine ⟨n + 1, R, ⟨B, hR⟩, ⟨hc.1, fun a ha d hd => Units.ext ?_, ?_⟩, ?_⟩
  · change Matrix.reindexAlgEquiv (Qp p) (Qp p) e (M (a * d)).val = _
    refine Eq.trans ?_ (map_mul (Matrix.reindexAlgEquiv (Qp p) (Qp p) e) (M a).val (M d).val)
    congr 1
    simp only [M, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      add_zero, zero_add, hc.2.1 a ha d hd, Units.val_mul]
    congr 1
    funext i k
    change b.equivFun (c (a * d)) i = ((r a).val * X d) i k + b.equivFun (c a) i
    rw [hcc.1 a ha d hd, map_add, Pi.add_apply, add_comm]
    congr 1
    rw [hr a ha]
    exact (congrFun (LinearMap.toMatrix_mulVec_repr b b (ρ a) (c d)) i).symm
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [R, M, X]
    · exact (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hc.2.2)
    · exact hcc.2 (b.coord i)
    · exact continuousOn_const
    · exact continuousOn_const
  · let Y : Matrix (Fin n) (Fin 1) (Qp p ⊗[ℤ_[p]] Bcris p) := fun i _ => -y i
    let W0 : GL (Fin n ⊕ Fin 1) (Qp p ⊗[ℤ_[p]] Bcris p) :=
      ⟨Matrix.fromBlocks W.val Y 0 1, Matrix.fromBlocks W⁻¹.val (-(W⁻¹.val * Y)) 0 1,
        by simp [Matrix.fromBlocks_multiply, ← Matrix.mul_assoc],
        by simp [Matrix.fromBlocks_multiply]⟩
    refine ⟨Units.map (Matrix.reindexAlgEquiv (Qp p) (Qp p ⊗[ℤ_[p]] Bcris p) e).toMonoidHom W0, fun g hg => ?_⟩
    have h0 : (M g).val.map (algebraMap (Qp p) _) * W0.val.map (algClosureTensorMap (σB g)) = W0.val := by
      simp only [M, W0, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply, Matrix.map_zero _ (map_zero _),
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        add_zero, zero_add]
      congr 1
      · exact hW g hg
      · funext i k
        have h := hy g hg i
        simp only [Algebra.smul_def] at h
        simp only [Matrix.add_apply, Matrix.mul_apply]
        change ∑ x, algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bcris p) ((r g).val i x) * algClosureTensorMap (σB g) (-(y x)) +
          algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bcris p) (b.equivFun (c g) i) = -(y i)
        simp only [map_neg, mul_neg, Finset.sum_neg_distrib, ← h]
        abel
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    refine Eq.trans ?_ ((congrFun (congrFun h0 i) j).trans (by simp))
    simp [act, R, Matrix.mul_apply, ← e.sum_comp, -Algebra.TensorProduct.algebraMap_apply]

end
end ArtinGaloisProofs.CrystallineDeRhamInclusion
