import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.SesquilinearDefect

namespace AbsoluteGrothendieck.ConstantClassPlane.Dual
open AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix
noncomputable section
variable {Λ A : Type} [CommRing Λ] [CommRing A] {g n R : ℕ}

def formMatrixInBasis (u0 : Gen g n → Λˣ) (N : Matrix (Fin R) (Gen g n) Λ) (iZ : Λ →+* Λ) : Matrix (Fin R) (Fin R) Λ :=
  N * (ChainToCochainMatrix u0)ᵀ * (N.map iZ)ᵀ

theorem ringHom_comp_vecMul₂ {m k : Type} [Fintype m] (ι : Λ →+* A) (v : m → Λ) (N : Matrix m k Λ) :
    ι ∘ (v ᵥ* N) = (ι ∘ v) ᵥ* N.map ι := funext fun i => RingHom.map_vecMul ι N v i

theorem ringHom_comp_mulVec₂ {m k : Type} [Fintype k] (ι : Λ →+* A) (v : k → Λ) (N : Matrix m k Λ) :
    ι ∘ (N *ᵥ v) = N.map ι *ᵥ (ι ∘ v) := funext fun i => RingHom.map_mulVec ι N v i

theorem ringHom_comp_dotProduct {m : Type} [Fintype m] (ι : Λ →+* A) (x y : m → Λ) : (ι ∘ x) ⬝ᵥ (ι ∘ y) = ι (x ⬝ᵥ y) := by
  simp [dotProduct, map_sum, map_mul]

theorem ringHom_comp_boundary (θ : Λ →+* A) {u0 : Gen g n → Λˣ} {u : Gen g n → Aˣ} (hu : ∀ t, θ (u0 t) = u t) :
    θ ∘ bd u0 = bd u := funext fun t => by simp [bd, hu]

theorem ringHom_map_inv_units_apply (θ : Λ →+* A) {u0 : Gen g n → Λˣ} {u : Gen g n → Aˣ} (hu : ∀ t, θ (u0 t) = u t) (t : Gen g n) :
    θ (u0⁻¹ t) = u⁻¹ t := by
  have e : u t = Units.map (θ : Λ →* A) (u0 t) := Units.ext (hu t).symm
  rw [Pi.inv_apply, Pi.inv_apply, e]
  rfl

theorem relation_eq_one_of_map (θ : Λ →+* A) {u0 : Gen g n → Λˣ} {u : Gen g n → Aˣ} (hu : ∀ t, θ (u0 t) = u t)
    (hrel : surfaceRelator₄ u0 = 1) : surfaceRelator₄ u = 1 := by
  have e : u = Units.map (θ : Λ →* A) ∘ u0 := funext fun t => Units.ext (hu t).symm
  have : surfaceRelator₄ (Units.map (θ : Λ →* A) ∘ u0) = Units.map (θ : Λ →* A) (surfaceRelator₄ u0) := by
    unfold surfaceRelator₄
    simp only [map_mul, map_inv, map_list_prod, List.map_ofFn, Function.comp_def]
  rw [e, this, hrel, map_one]

theorem relation_inv_eq_one {u0 : Gen g n → Λˣ} (hrel : surfaceRelator₄ u0 = 1) : surfaceRelator₄ u0⁻¹ = 1 := by
  have : surfaceRelator₄ (invMonoidHom ∘ u0) = invMonoidHom (surfaceRelator₄ u0) := by
    unfold surfaceRelator₄
    simp only [map_mul, map_inv, map_list_prod, List.map_ofFn, Function.comp_def]
  rw [hrel, map_one] at this
  exact this

theorem map_bf_eq_bf_comp (θ : Λ →+* A) {u0 : Gen g n → Λˣ} {u : Gen g n → Aˣ} (hu : ∀ t, θ (u0 t) = u t)
    (hrel : surfaceRelator₄ u0 = 1) (h h' : Gen g n → Λ) : θ (bf u0 h h') = bf u (θ ∘ h) (θ ∘ h') := by
  unfold bf
  rw [(leafBaseOverGaussField_holds.1 Λ A θ g n u0 u hrel hu).2.2, ← ringHom_comp_mulVec₂, ringHom_comp_dotProduct]

theorem dotProduct_map_formMatrix_eq_bf (θ : Λ →+* A) (iZ : Λ →+* Λ) (ι : A →+* A) (hι : ∀ f, θ (iZ f) = ι (θ f)) {u0 : Gen g n → Λˣ}
    {u : Gen g n → Aˣ} (hu : ∀ t, θ (u0 t) = u t) (hrel : surfaceRelator₄ u0 = 1) (N : Matrix (Fin R) (Gen g n) Λ)
    (v v' : Fin R → A) :
    v ⬝ᵥ ((formMatrixInBasis u0 N iZ).map θ *ᵥ (ι ∘ v')) = bf u (v ᵥ* N.map θ) (ι ∘ (v' ᵥ* N.map θ)) := by
  have e : (N.map iZ).map θ = (N.map θ).map ι := by
    ext i j
    exact hι _
  unfold bf formMatrixInBasis
  rw [(leafBaseOverGaussField_holds.1 Λ A θ g n u0 u hrel hu).2.2, Matrix.map_mul, Matrix.map_mul, transpose_map, transpose_map, e,
    ringHom_comp_vecMul₂, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, mulVec_transpose,
    dotProduct_comm, ← dotProduct_mulVec]

theorem vecMul_map_vecMul_map_of_mul_eq_one (θ : Λ →+* A) {N : Matrix (Fin R) (Gen g n) Λ} {Dm : Matrix (Gen g n) (Fin R) Λ} (hN : N * Dm = 1)
    (v : Fin R → A) : (v ᵥ* N.map θ) ᵥ* Dm.map θ = v := by
  rw [vecMul_vecMul, ← Matrix.map_mul, hN, Matrix.map_one θ (map_zero θ) (map_one θ), vecMul_one]

theorem boundary_dotProduct_eq_vecMul_dotProduct (θ : Λ →+* A) {u0 : Gen g n → Λˣ} {u : Gen g n → Aˣ} (hu : ∀ t, θ (u0 t) = u t)
    {Dm : Matrix (Gen g n) (Fin R) Λ} {φ : Fin R → Λ} (hφ : Dm *ᵥ φ = bd u0) (h : Gen g n → A) :
    bd u ⬝ᵥ h = (h ᵥ* Dm.map θ) ⬝ᵥ (θ ∘ φ) := by
  rw [← dotProduct_mulVec, ← ringHom_comp_mulVec₂, hφ, ringHom_comp_boundary θ hu, dotProduct_comm]

theorem exists_cycle_formMatrixInBasis_eq_mul_coord (θ : Λ →+* A) (iZ : Λ →+* Λ) (ι : A →+* A) (hι : ∀ f, θ (iZ f) = ι (θ f)) (hιι : ∀ a, ι (ι a) = a)
    {u0 : Gen g n → Λˣ} {u : Gen g n → Aˣ} (hu : ∀ t, θ (u0 t) = u t) (hιu : ∀ t, ι (u t) = u⁻¹ t)
    (hrel : surfaceRelator₄ u0 = 1) {N : Matrix (Fin R) (Gen g n) Λ} {Dm : Matrix (Gen g n) (Fin R) Λ} (hN : N * Dm = 1)
    (hρ : rho u0 ᵥ* Dm = 0) (hker : ∀ h : Gen g n → A, h ᵥ* Dm.map θ = 0 → ∃ f : A, h = f • (θ ∘ rho u0))
    {φ : Fin R → Λ} (hφ : Dm *ᵥ φ = bd u0) (q : Λ) (hq : ∀ c, bd u0 (gx c) ∣ q) (r0 : Fin R) :
    ∃ η : Fin R → Λ, (θ ∘ η) ⬝ᵥ (θ ∘ φ) = 0 ∧ ∀ v : Fin R → A, v ⬝ᵥ (θ ∘ φ) = 0 →
      v ⬝ᵥ ((formMatrixInBasis u0 N iZ).map θ *ᵥ (ι ∘ (θ ∘ η))) = θ q * v r0 := by
  have hrelA := relation_eq_one_of_map θ hu hrel
  have hreli := relation_inv_eq_one hrel
  obtain ⟨k, hk1, hk2⟩ := ((compactSupportCohomologyCone_holds Λ g n u0⁻¹ hreli).2.2.2.2.2.1 (fun t => -q * Dm t r0)).2 ⟨by
    rw [inv_inv, (openSubgroupFormulation_holds₃ Λ g n u0 hrel).1]
    have := congrFun hρ r0
    simp only [vecMul, dotProduct, Pi.zero_apply] at this ⊢
    rw [← mul_zero (-q), ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring, fun c => by
    rw [inv_inv]
    exact Dvd.dvd.mul_right (dvd_neg.2 (hq c)) _⟩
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
  have e5 : bf u⁻¹ (θ ∘ k) (v ᵥ* N.map θ) = -(θ q * v r0) := by
    unfold bf
    rw [(leafBaseOverGaussField_holds.1 Λ A θ g n u0⁻¹ u⁻¹ hreli hui).2.2, ← ringHom_comp_mulVec₂, hk2]
    conv_rhs => rw [← vecMul_map_vecMul_map_of_mul_eq_one θ hN v]
    generalize v ᵥ* N.map θ = w
    simp only [vecMul, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Function.comp_apply, map_mul, map_neg, Matrix.map_apply]
    ring
  rw [e2]
  unfold bf at e3 e4 e5 ⊢
  rw [add_dotProduct, smul_dotProduct, e3, smul_zero, add_zero]
  linear_combination e4 - e5

end
end AbsoluteGrothendieck.ConstantClassPlane.Dual
