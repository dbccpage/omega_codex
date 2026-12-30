import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DatumGaloisAction.ExistenceUniqueness
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_galois_representation_on {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (hA : Coef p A) {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat lam o) (H : Subgroup (Γ p))
    (hH : IsOpen (H : Set (Γ p))) (hle : H ≤ 𝒦.fixingSubgroup)
    (hsm : ∀ i j, Smooth (fun g => gD A g) (δ.γ.val i j)) (hfix : ∀ g ∈ H, δ.γ.val.map (gD A g) = δ.γ.val)
    (hr : ∀ g ∈ H, ∃ r : GL (Fin n) A, (∀ i j, o ϖ ∣ (r.val - 1) i j) ∧
      r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P) :
    ∃ ρ : Γ p → GL (Fin n) A, GalOnK 𝒦 ϖ δ H ρ := by
  classical
  have : ∀ g, ∃ r : GL (Fin n) A, g ∈ H → (∀ i j, o ϖ ∣ (r.val - 1) i j) ∧
      r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P := fun g => by
    by_cases hg : g ∈ H
    · obtain ⟨r, h1, h2⟩ := hr g hg
      exact ⟨r, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose ρ hρ using this
  refine ⟨ρ, hH, hle, fun a ha b hb => Units.ext (ArtinAllFieldsProofs.DatumGaloisActionExistsUnique.galoisMatrix_unique hA δ (a * b) ?_),
    fun g hg => (hρ g hg).1, fun k => ?_, fun g hg => (hρ g hg).2, hfix⟩
  · rw [(hρ _ (mul_mem ha hb)).2, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]
    conv_lhs => rw [← (hρ a ha).2, ← (hρ b hb).2, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
    congr 3
    · funext y; simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]
    · funext y; exact (σB_mul a b y).symm
  · obtain ⟨U, u0, hU⟩ := ArtinAllFieldsProofs.DatumGaloisActionExistsUnique.gal_ex hA δ hsm k
    refine ⟨U, u0, fun g hg hg' => ?_⟩
    obtain ⟨r, h1, h2⟩ := hU g hg
    rwa [ArtinAllFieldsProofs.DatumGaloisActionExistsUnique.galoisMatrix_unique hA δ g ((hρ g hg').2.trans h2.symm)]
end ArtinAllFieldsProofs.PotentialDiagonalisability
