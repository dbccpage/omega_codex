import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.GaloisActionSpecialisation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GaloisPermutesIdempotents
open PadicHodge
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

theorem galois_smul_idempotent_eq_comp {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (g : Γ p) (σ : Sg E) :
    gD (OE E) g (eS E σ) = eS E ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ) :=
  PadicHodge.G.deRhamProj_ext fun τ => by
    have e : τ = (g : Qp p →ₐ[ℚ_[p]] Qp p).comp ((g.symm : Qp p →ₐ[ℚ_[p]] Qp p).comp τ) := by ext; simp
    conv_lhs => rw [e, PadicHodge.G.deRhamProj_galois, PadicHodge.G.deRhamProj_embeddingIdempotent, apply_ite (σDp g), map_one, map_zero]
    rw [PadicHodge.G.deRhamProj_embeddingIdempotent]
    refine if_congr ⟨fun h1 => ?_, fun h1 => ?_⟩ rfl rfl
    · rw [e, h1]
    · rw [h1]; ext a; simp

theorem sum_comp {M : Type} [AddCommMonoid M] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (g : Γ p) (F : Sg E → M) :
    ∑ σ, F ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ) = ∑ σ, F σ :=
  Fintype.sum_equiv
    { toFun := fun σ => (g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ
      invFun := fun σ => (g.symm : Qp p →ₐ[ℚ_[p]] Qp p).comp σ
      left_inv := fun σ => by ext a; simp
      right_inv := fun σ => by ext a; simp } _ _ fun _ => rfl

theorem liftLam_comp {n : ℕ} {𝒦 E : PadicCoeffField p} (lam : ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E → Fin n → ℕ) (g : Γ p)
    (hg : g ∈ 𝒦.fixingSubgroup) (σ : Sg E) :
    ArtinAllFieldsProofs.PotentialDiagonalisability.liftLam lam ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ) = ArtinAllFieldsProofs.PotentialDiagonalisability.liftLam lam σ := by
  have hb : ∀ b : 𝒦, g (b : Qp p) = b := fun b =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ b.2
  have h : ArtinAllFieldsProofs.PotentialDiagonalisability.Lies (𝒦 := 𝒦) ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ) = ArtinAllFieldsProofs.PotentialDiagonalisability.Lies σ := by
    funext τ
    refine propext (forall_congr' fun b => ?_)
    change g (σ (τ b)) = (b : Qp p) ↔ σ (τ b) = (b : Qp p)
    conv_lhs => rw [← hb b]
    exact g.injective.eq_iff
  unfold ArtinAllFieldsProofs.PotentialDiagonalisability.liftLam
  rw [h]

end ArtinAllFieldsProofs.GaloisPermutesIdempotents
