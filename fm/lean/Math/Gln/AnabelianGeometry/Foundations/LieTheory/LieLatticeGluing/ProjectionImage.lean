import Gln.AnabelianGeometry.Foundations.LieTheory.LieLatticeGluing.Projection

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {p : ℕ} [Fact p.Prime] {F F0 AA : Type} [Field F] [Algebra ℤ_[p] F] [Algebra ℚ_[p] F]
    [IsScalarTower ℤ_[p] ℚ_[p] F] [Field F0] [Algebra ℤ_[p] F0] [Algebra ℚ_[p] F0]
    [IsScalarTower ℤ_[p] ℚ_[p] F0] [Ring AA] [Algebra ℤ_[p] AA] {n : ℕ}

theorem fst_mem_padicLieLatticeSpan (D : PadicLieLatticePair p F F0 AA n) {x : AA} (hx : x ∈ D.L) :
    D.f1 x ∈ PadicLieLatticeSpan D := ⟨1, one_ne_zero, x, hx, by simp⟩

theorem lieSpanProjection_f1_eq_f2 (D : PadicLieLatticePair p F F0 AA n) {x : AA} (hx : x ∈ D.L) :
    LieSpanProjection D ⟨D.f1 x, fst_mem_padicLieLatticeSpan D hx⟩ = D.f2 x := by
  show LieSpanProjectionFun D _ = _
  rw [lieSpanProjectionFun_eq D _ one_ne_zero hx (by simp)]
  simp

theorem lieSpanProjection_conj (D : PadicLieLatticePair p F F0 AA n) (k : Matrix.GeneralLinearGroup (Fin n) F)
    (hk : ∀ x ∈ D.L, ∃ x' ∈ D.L, D.f1 x' = (k : Matrix (Fin n) (Fin n) F) * D.f1 x *
      (↑k⁻¹ : Matrix (Fin n) (Fin n) F) ∧ D.f2 x' = D.f2 x) :
    ∀ X : PadicLieLatticeSpan D, ∃ hX : (k : Matrix (Fin n) (Fin n) F) * X *
      (↑k⁻¹ : Matrix (Fin n) (Fin n) F) ∈ PadicLieLatticeSpan D,
      LieSpanProjection D ⟨_, hX⟩ = LieSpanProjection D X := by
  intro X
  obtain ⟨s, hs, x, hx, hv⟩ := mem_padicLieLatticeSpan_iff.1 X.2
  obtain ⟨x', hx', e1, e2⟩ := hk x hx
  have hmem : algebraMap ℤ_[p] F s • ((k : Matrix (Fin n) (Fin n) F) * X *
      (↑k⁻¹ : Matrix (Fin n) (Fin n) F)) = D.f1 x' := by
    rw [e1, ← hv, mul_smul_comm, smul_mul_assoc]
  refine ⟨⟨s, hs, x', hx', hmem⟩, ?_⟩
  show LieSpanProjectionFun D _ = LieSpanProjectionFun D _
  rw [lieSpanProjectionFun_eq D _ hs hx' hmem, lieSpanProjectionFun_eq D X hs hx hv, e2]

theorem padicLieLatticeSpan_mulVec_mem (D : PadicLieLatticePair p F F0 AA n) (Z' : Submodule F (Fin n → F))
    (h : ∀ x ∈ D.L, ∀ z ∈ Z', (D.f1 x).mulVec z ∈ Z') :
    ∀ X : PadicLieLatticeSpan D, ∀ z ∈ Z', (X : Matrix (Fin n) (Fin n) F).mulVec z ∈ Z' := by
  intro X z hz
  obtain ⟨s, hs, x, hx, hv⟩ := mem_padicLieLatticeSpan_iff.1 X.2
  have h1 := h x hx z hz
  rw [← hv, Matrix.smul_mulVec] at h1
  have hs0 := algebraMap_padicInt_ne_zero (K := F) hs
  have := Z'.smul_mem (algebraMap ℤ_[p] F s)⁻¹ h1
  rwa [inv_smul_smul₀ hs0] at this

theorem commute_padicLieLatticeSpan (D : PadicLieLatticePair p F F0 AA n) (c : Matrix (Fin n) (Fin n) F)
    (h : ∀ x ∈ D.L, c * D.f1 x = D.f1 x * c) :
    ∀ X : PadicLieLatticeSpan D, c * (X : Matrix (Fin n) (Fin n) F) = (X : Matrix (Fin n) (Fin n) F) * c := by
  intro X
  obtain ⟨s, hs, x, hx, hv⟩ := mem_padicLieLatticeSpan_iff.1 X.2
  have h1 := h x hx
  rw [← hv, mul_smul_comm, smul_mul_assoc] at h1
  exact smul_right_injective _ (algebraMap_padicInt_ne_zero (K := F) hs) h1

theorem exists_lieSpanProjection_eq_of_nsmul (D : PadicLieLatticePair p F F0 AA n) {x : AA} (hx : x ∈ D.L) (N : ℕ) (hN : 0 < N)
    (E : Matrix (Fin 2) (Fin 2) F0) (hE : D.f2 x = (N : F0) • E) :
    ∃ X : PadicLieLatticeSpan D, LieSpanProjection D X = E := by
  have hN0 : (N : F0) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[p] F0)]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hN.ne')
  refine ⟨((N : ℚ_[p])⁻¹) • ⟨D.f1 x, fst_mem_padicLieLatticeSpan D hx⟩, ?_⟩
  rw [map_smul, lieSpanProjection_f1_eq_f2 D hx, hE, ← algebraMap_smul F0 ((N : ℚ_[p])⁻¹), smul_smul, map_inv₀,
    map_natCast, inv_mul_cancel₀ hN0, one_smul]

end

end Hzk
end G
end PadicSections
