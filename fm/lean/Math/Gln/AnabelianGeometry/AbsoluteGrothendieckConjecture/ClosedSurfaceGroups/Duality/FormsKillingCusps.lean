import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.FormMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.CuspChains

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
open AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ConstantClassPlane.Dual Matrix
noncomputable section
variable {Λ A : Type} [CommRing Λ] [CommRing A] {g n R : ℕ}

theorem exists_cycle_pairing_of_kills_cusps (θ : Λ →+* A) (iZ : Λ →+* Λ) (ι : A →+* A) (hι : ∀ f, θ (iZ f) = ι (θ f)) (hιι : ∀ a, ι (ι a) = a)
    {u0 : Gen g n → Λˣ} {u : Gen g n → Aˣ} (hu : ∀ t, θ (u0 t) = u t) (hιu : ∀ t, ι (u t) = u⁻¹ t)
    (hrel : surfaceRelator₄ u0 = 1) {N : Matrix (Fin R) (Gen g n) Λ} {Dm : Matrix (Gen g n) (Fin R) Λ} (hN : N * Dm = 1)
    (hρ : rho u0 ᵥ* Dm = 0) (hker : ∀ h : Gen g n → A, h ᵥ* Dm.map θ = 0 → ∃ f : A, h = f • (θ ∘ rho u0))
    {φ : Fin R → Λ} (hφ : Dm *ᵥ φ = bd u0) (q : Fin R → Λ) (hq : ∀ c, (Dm *ᵥ q) (gx c) = 0) :
    ∃ η : Fin R → Λ, (θ ∘ η) ⬝ᵥ (θ ∘ φ) = 0 ∧ ∀ v : Fin R → A, v ⬝ᵥ (θ ∘ φ) = 0 →
      v ⬝ᵥ ((formMatrixInBasis u0 N iZ).map θ *ᵥ (ι ∘ (θ ∘ η))) = v ⬝ᵥ (θ ∘ q) := by
  have hrelA := relation_eq_one_of_map θ hu hrel
  have hreli := relation_inv_eq_one hrel
  obtain ⟨k, hk1, hk2⟩ := ((compactSupportCohomologyCone_holds Λ g n u0⁻¹ hreli).2.2.2.2.2.1 (-(Dm *ᵥ q))).2 ⟨by
    rw [inv_inv, (openSubgroupFormulation_holds₃ Λ g n u0 hrel).1, neg_dotProduct, dotProduct_comm, dotProduct_mulVec, hρ,
      zero_dotProduct, neg_zero], fun c => by
    rw [Pi.neg_apply, hq, neg_zero]
    exact dvd_zero _⟩
  have hui := ringHom_map_inv_units_apply θ hu
  have e1 : θ ∘ ((iZ ∘ k) ᵥ* Dm) = (ι ∘ (θ ∘ k)) ᵥ* Dm.map θ := by
    rw [ringHom_comp_vecMul₂]
    congr 1
    funext t
    exact hι _
  have hc : bd u⁻¹ ⬝ᵥ (θ ∘ k) = 0 := by rw [← ringHom_comp_boundary θ hui, ringHom_comp_dotProduct, hk1, map_zero]
  have hb : ι ∘ bd u⁻¹ = bd u := by
    rw [← ringHom_comp_boundary ι hιu]
    funext t
    exact hιι _
  refine ⟨(iZ ∘ k) ᵥ* Dm, ?_, fun v hv => ?_⟩
  · rw [e1, ← boundary_dotProduct_eq_vecMul_dotProduct θ hu hφ, ← hb, ringHom_comp_dotProduct, hc, map_zero]
  rw [dotProduct_map_formMatrix_eq_bf θ iZ ι hι hu hrel]
  have hh : bd u ⬝ᵥ (v ᵥ* N.map θ) = 0 := by rw [boundary_dotProduct_eq_vecMul_dotProduct θ hu hφ, vecMul_map_vecMul_map_of_mul_eq_one θ hN, hv]
  obtain ⟨f, hf⟩ := hker ((θ ∘ ((iZ ∘ k) ᵥ* Dm)) ᵥ* N.map θ - ι ∘ (θ ∘ k)) (by
    rw [sub_vecMul, vecMul_map_vecMul_map_of_mul_eq_one θ hN, e1, sub_self])
  rw [← (leafBaseOverGaussField_holds.1 Λ A θ g n u0 u hrel hu).1] at hf
  have e2 : ι ∘ ((θ ∘ ((iZ ∘ k) ᵥ* Dm)) ᵥ* N.map θ) = θ ∘ k + ι f • rho u⁻¹ := by
    rw [sub_eq_iff_eq_add'.1 hf, (leafBaseOverGaussField_holds.1 A A ι g n u u⁻¹ hrelA hιu).1]
    funext t
    simp [hιι]
  obtain ⟨-, -, -, -, -, -, F7, F8, -⟩ := openSubgroupFormulation_holds₃ A g n u hrelA
  have e3 := F7 (v ᵥ* N.map θ)
  have e4 := F8 (v ᵥ* N.map θ) (θ ∘ k)
  rw [hh, neg_zero] at e3
  rw [hh, zero_mul, neg_zero] at e4
  have e5 : bf u⁻¹ (θ ∘ k) (v ᵥ* N.map θ) = -(v ⬝ᵥ (θ ∘ q)) := by
    unfold bf
    rw [(leafBaseOverGaussField_holds.1 Λ A θ g n u0⁻¹ u⁻¹ hreli hui).2.2, ← ringHom_comp_mulVec₂, hk2]
    conv_rhs => rw [← vecMul_map_vecMul_map_of_mul_eq_one θ hN v]
    rw [← dotProduct_mulVec (v ᵥ* N.map θ), ← ringHom_comp_mulVec₂, ← dotProduct_neg]
    congr 1
    funext t
    exact map_neg θ _
  rw [e2]
  unfold bf at e3 e4 e5 ⊢
  rw [add_dotProduct, smul_dotProduct, e3, smul_zero, add_zero]
  linear_combination e4 - e5

theorem exists_linear_form_cusp_value {u0 : Gen g 1 → Λˣ} (hrel : surfaceRelator₄ u0 = 1) (hc : ∀ c, u0 (gx c) = 1)
    {N : Matrix (Fin R) (Gen g 1) Λ} {Dm : Matrix (Gen g 1) (Fin R) Λ} (hN : N * Dm = 1)
    (hker : ∀ h : Gen g 1 → Λ, h ᵥ* Dm = 0 → ∃ f : Λ, h = f • rho u0) (t : Gen g 1) :
    ∃ la : Fin R → Λ, Dm (gx 0) ⬝ᵥ la = bd u0⁻¹ t := by
  classical
  let b : Gen g 1 → Λ := bd u0⁻¹ t • Pi.single (gx 0) 1 - rho u0 (gx 0) • ChainToCochainMatrix u0 t
  have h1 : ChainToCochainMatrix u0 t ⬝ᵥ rho u0 = bd u0⁻¹ t := by
    have q := (openSubgroupFormulation_holds₃ Λ g 1 u0 hrel).2.2.2.2.2.1 (Pi.single t 1)
    rw [bf, single_dotProduct, one_mul, dotProduct_single, mul_one] at q
    exact q
  have h2 : ChainToCochainMatrix u0 t (gx 0) = 0 := by
    have q := bf_eq_zero_of_cusp_chain_left compactSupportCohomologyCone_holds u0 hrel hc (k := Pi.single (gx 0) 1)
      ⟨fun i => by simp, fun i => by simp⟩ (Pi.single t 1)
    rw [bf, single_dotProduct, one_mul, mulVec_single_one] at q
    exact q
  have h3 : rho u0 ⬝ᵥ b = 0 := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_comm, h1]
    simp only [smul_eq_mul]
    ring
  obtain ⟨f, hf⟩ := hker (Pi.single (gx 0) 1 - Dm (gx 0) ᵥ* N) (by
    rw [sub_vecMul, vecMul_vecMul, hN, vecMul_one, single_one_vecMul]
    exact sub_self _)
  refine ⟨N *ᵥ b, ?_⟩
  have h4 := congrArg (· ⬝ᵥ b) hf
  simp only [sub_dotProduct, smul_dotProduct, h3, smul_zero, single_dotProduct, one_mul] at h4
  rw [dotProduct_mulVec, ← sub_eq_zero.mp h4]
  simp [b, h2]

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
