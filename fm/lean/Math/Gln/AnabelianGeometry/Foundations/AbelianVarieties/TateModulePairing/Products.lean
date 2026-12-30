import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.WeilPairingProduct
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Statement

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace RootOfUnityAdditivity

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.WeilPairingProduct Matrix

theorem zeta_add {Ω : Type} [Field Ω] {l : ℕ} [Fact l.Prime] {ζ : ℕ → Ω} (hζ : IsCompatibleRootsOfUnity₄ l ζ) (j : ℕ)
    (a b : ℤ_[l]) : ζ j ^ a.appr j * ζ j ^ b.appr j = ζ j ^ (a + b).appr j := by
  rw [← pow_add]
  apply PadicSections.G.WeilPairingData.zeta_appr hζ
  have := Ideal.add_mem _ (PadicInt.appr_spec j a) (PadicInt.appr_spec j b)
  have e : (((a.appr j + b.appr j : ℕ) : ℤ_[l]) - (a + b)) =
      -((a - (a.appr j : ℤ_[l])) + (b - (b.appr j : ℤ_[l]))) := by push_cast; ring
  rw [e]
  exact (Ideal.neg_mem_iff _).2 this

theorem pc : PadicSections.G.TateModuleExistenceStatement.PairingOnProducts := by
  intro K Ω _ _ _ T T' l _ ζ hζ n n' _ _ ι ι' Ψ Ψ' h1 h2
  obtain ⟨k1, r1, d1, a1, f1⟩ := h1
  obtain ⟨k2, r2, d2, a2, f2⟩ := h2
  have hfst : ∀ x, jFst T T' (tlP ι ι' x) = ι (fun i => x (Sum.inl i)) := by
    intro x
    show jFst T T' (jInl T T' _ + jInr T T' _) = _
    rw [map_add, fst_inl, fst_inr, add_zero]
  have hsnd : ∀ x, jSnd T T' (tlP ι ι' x) = ι' (fun i => x (Sum.inr i)) := by
    intro x
    show jSnd T T' (jInl T T' _ + jInr T T' _) = _
    rw [map_add, snd_inl, snd_inr, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [eq_zero_iff, hfst, hsnd, k1, k2, Sum.forall]
  · intro y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨j1, hj1⟩ := (r1 _).1 ⟨_, rfl⟩
      obtain ⟨j2, hj2⟩ := (r2 _).1 ⟨_, rfl⟩
      refine ⟨j1 + j2, ?_⟩
      have e1 : l ^ (j1 + j2) • ι (fun i => x (Sum.inl i)) = 0 := by
        rw [pow_add, mul_comm, mul_smul, hj1, smul_zero]
      have e2 : l ^ (j1 + j2) • ι' (fun i => x (Sum.inr i)) = 0 := by
        rw [pow_add, mul_smul, hj2, smul_zero]
      show l ^ (j1 + j2) • (jInl T T' _ + jInr T T' _) = 0
      rw [smul_add, show l ^ (j1 + j2) • jInl T T' (ι (fun i => x (Sum.inl i))) =
          jInl T T' (l ^ (j1 + j2) • ι (fun i => x (Sum.inl i))) from (map_nsmul _ _ _).symm,
        show l ^ (j1 + j2) • jInr T T' (ι' (fun i => x (Sum.inr i))) =
          jInr T T' (l ^ (j1 + j2) • ι' (fun i => x (Sum.inr i))) from (map_nsmul _ _ _).symm,
        e1, e2, map_zero, map_zero, add_zero]
    · rintro ⟨j, hj⟩
      obtain ⟨u, hu⟩ := (r1 (jFst T T' y)).2 ⟨j, by rw [← map_nsmul, hj, map_zero]⟩
      obtain ⟨u', hu'⟩ := (r2 (jSnd T T' y)).2 ⟨j, by rw [← map_nsmul, hj, map_zero]⟩
      refine ⟨Sum.elim u u', ?_⟩
      rw [decomp T T' y, ← hu, ← hu']
      rfl
  · convert d1.mul d2 using 1
    convert Matrix.det_fromBlocks_zero₂₁ Ψ (0 : Matrix n n' ℤ_[l]) Ψ'
  · rw [Matrix.fromBlocks_transpose, a1, a2, Matrix.fromBlocks_neg]
    simp
  · intro j x y A B hA hB
    have hA1 : ι (((l : ℚ_[l]) ^ j)⁻¹ • fun i => (x (Sum.inl i) : ℚ_[l])) = cl T A.1 := by
      have := congrArg (jFst T T') hA
      rw [hfst] at this
      exact this
    have hA2 : ι' (((l : ℚ_[l]) ^ j)⁻¹ • fun i => (x (Sum.inr i) : ℚ_[l])) = cl T' A.2 := by
      have := congrArg (jSnd T T') hA
      rw [hsnd] at this
      exact this
    have hB1 : ι (((l : ℚ_[l]) ^ j)⁻¹ • fun i => (y (Sum.inl i) : ℚ_[l])) = cl T B.1 := by
      have := congrArg (jFst T T') hB
      rw [hfst] at this
      exact this
    have hB2 : ι' (((l : ℚ_[l]) ^ j)⁻¹ • fun i => (y (Sum.inr i) : ℚ_[l])) = cl T' B.2 := by
      have := congrArg (jSnd T T') hB
      rw [hsnd] at this
      exact this
    rw [weilPairing_prod₂ (l ^ j) A B (tors ι k1 j _ _ hA1) (tors ι' k2 j _ _ hA2) (tors ι k1 j _ _ hB1)
      (tors ι' k2 j _ _ hB2), f1 j _ _ _ _ hA1 hB1, f2 j _ _ _ _ hA2 hB2, zeta_add hζ]
    congr 2
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]

end RootOfUnityAdditivity
end G
end PadicSections
