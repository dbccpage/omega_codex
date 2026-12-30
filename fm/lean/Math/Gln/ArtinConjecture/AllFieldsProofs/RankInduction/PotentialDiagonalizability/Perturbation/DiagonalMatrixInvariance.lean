import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.IdempotentPermutation.GaloisAction
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_mul_map_diagonal_eq (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (lam : SgK B.𝒦 E → Fin n → ℕ) {A : Type}
    [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) (o : OE E →ₐ[ℤ_[p]] A) (g : Γ p)
    (hg : g ∈ B.𝒦.fixingSubgroup) :
    ∃ V : GL (Fin n) (BdRPlusWithCoefficients p A), V.val * (Del (liftLam lam) o).map (gD A g) = Del (liftLam lam) o := by
  classical
  have hc := PadicHodge.coord A hA
  have hM := PadicHodge.max A hA
  have hD := PadicHodge.drs A hA
  obtain ⟨v, hv⟩ := associated_gD_xiD hc hM hD g
  have he := (PadicHodge.deRham_component_decomposition.idem E).1.map (xD o)
  have one : ∀ (a b : (BdRPlusWithCoefficients p A)ˣ) l, a * b = 1 → (∑ σ, xD o (eS E σ) * a.val ^ liftLam lam σ l) *
      ∑ σ, xD o (eS E σ) * b.val ^ liftLam lam σ l = 1 := fun a b l h => by
    refine (idem_mul he _ _).trans ?_
    simp only [← mul_pow, ← Units.val_mul, h, Units.val_one, one_pow, mul_one]
    exact he.complete
  refine ⟨⟨Matrix.diagonal fun l => ∑ σ, xD o (eS E σ) * v.val ^ liftLam lam σ l,
    Matrix.diagonal fun l => ∑ σ, xD o (eS E σ) * v⁻¹.val ^ liftLam lam σ l, ?_, ?_⟩, ?_⟩
  · simp [Matrix.diagonal_mul_diagonal, one v v⁻¹ _ (by simp)]
  · simp [Matrix.diagonal_mul_diagonal, one v⁻¹ v _ (by simp)]
  · rw [Del, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
    congr 1; funext l
    simp only [map_sum, map_mul, map_pow, ← xD_gD_comm, ArtinAllFieldsProofs.GaloisPermutesIdempotents.galois_smul_idempotent_eq_comp]
    have hs : ∑ σ, xD o (eS E ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ)) * gD A g (xiD p A) ^ liftLam lam σ l =
        ∑ σ, xD o (eS E σ) * gD A g (xiD p A) ^ liftLam lam σ l := by
      rw [← ArtinAllFieldsProofs.GaloisPermutesIdempotents.sum_comp g (fun σ => xD o (eS E σ) * gD A g (xiD p A) ^ liftLam lam σ l)]
      simp only [ArtinAllFieldsProofs.GaloisPermutesIdempotents.liftLam_comp lam g hg]
    rw [hs]
    refine (idem_mul he _ _).trans (Finset.sum_congr rfl fun σ _ => ?_)
    rw [← mul_pow, mul_comm v.val, hv]; rfl
end ArtinAllFieldsProofs.PotentialDiagonalisability
