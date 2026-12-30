import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerReduction.KummerInvariance
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusIterationDescent
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E]

abbrev σC (g : Γ p) : Cfl p →+* Cfl p := IsFractionRing.map (σF_injective g)

theorem σC_alg (g : Γ p) (x : Fl p) : σC g (algebraMap (Fl p) (Cfl p) x) = algebraMap (Fl p) (Cfl p) (σF g x) := by
  unfold σC IsFractionRing.map
  exact IsLocalization.map_eq _ _

theorem exists_mem_breuilKisin_reduction_eq_one (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) : ∃ w ∈ Sfr 𝒦 X.u, c0 w = 1 := by
  have h := (BreuilKisin.FreenessAndGeneration.ex_iff (K := 𝒦) X.u1 (x := 1)).2 (by simpa using BreuilKisin.FreenessAndGeneration.ex_mono (K := 𝒦) (v := X.u) BreuilKisin.FreenessAndGeneration.kk1 0)
  obtain ⟨w, hw, e⟩ := h
  exact ⟨w, hw, e⟩

theorem psi_mem (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (ψ : SpecialFibreComponents E) (a : OE E) : ψ a ∈ X.S := by
  obtain ⟨w, hw, e⟩ := exists_mem_breuilKisin_reduction_eq_one X
  have hm : a ⊗ₜ[ℤ_[p]] w ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u := by
    have : a ⊗ₜ[ℤ_[p]] w = a • ((1 : OE E) ⊗ₜ[ℤ_[p]] w) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  have := X.redS ψ _ hm
  have e2 : red ψ (a ⊗ₜ[ℤ_[p]] w) = ψ a := by
    unfold red
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    change ψ a * c0 w = ψ a
    rw [e, mul_one]
  rwa [e2] at this

theorem psi_fix (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (g : Γ p) (hg : g ∈ 𝒦.fixingSubgroup) (hx : σF g X.u = X.u)
    (ψ : SpecialFibreComponents E) (a : OE E) : σF g (ψ a) = ψ a :=
  X.fixS g hg hx _ (psi_mem X ψ a)

theorem galois_wittReduction (ψ : SpecialFibreComponents E) (g : Γ p) (hψ : ∀ a, σF g (ψ a) = ψ a) (t : OE E ⊗[ℤ_[p]] WittVectorsOfTilt p) :
    σC g (wittTensorReduction ψ t) = wittTensorReduction ψ (coeffTensorMap _ (σW g) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    unfold wittTensorReduction coeffTensorMap
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul]
    change σC g (algebraMap (Fl p) (Cfl p) (ψ a) * WittVector.constantCoeff w) =
      algebraMap (Fl p) (Cfl p) (ψ a) * WittVector.constantCoeff (WittVector.map (σC g) w)
    rw [map_mul, σC_alg, hψ, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, WittVector.map_coeff]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem ent_fix (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (Y : GL (Fin n) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p)) (g : Γ p)
    (hg : g ∈ 𝒦.fixingSubgroup) (hx : σF g X.u = X.u)
    (inv : ∀ ψ : SpecialFibreComponents E, (Y.val.map (coeffTensorMap _ (σW g))).map (wittTensorReduction ψ) = Y.val.map (wittTensorReduction ψ)) (ψ : SpecialFibreComponents E) (a b : Fin n) :
    σC g ((Y.val.map (wittTensorReduction ψ)) a b) = (Y.val.map (wittTensorReduction ψ)) a b := by
  have e := congrFun (congrFun (inv ψ) a) b
  simp only [Matrix.map_apply] at e ⊢
  rw [galois_wittReduction ψ g (psi_fix X g hg hx ψ) _, e]

theorem base_x_tilt_uniformiser (B : ArtinAllFieldsProofs.PotentialDiagonalisability.Base p) : BreuilKisin.Un B.𝒦 B.x :=
  ⟨B.plain.fd, B.π, ⟨B.unif.1, norm_pos_iff.1 B.unif.2.1, B.unif.2.2.1, B.unif.2.2.2⟩, B.h5.untilt⟩

end ArtinAllFieldsProofs.FrobeniusIterationDescent
