import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.LeibnizExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.CuspChains

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Du
open AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ConstantClassPlane.Dual Matrix
noncomputable section
variable {Λ : Type} [CommRing Λ] {g R : ℕ}

def generatorChainMatrix (Λ : Type) [CommRing Λ] (ε : Fin R → Gen g 1) : Matrix (Fin R) (Gen g 1) Λ :=
  Matrix.of fun r t => if t = ε r then 1 else 0

theorem generatorChainMatrix_mul_apply {m : Type} (ε : Fin R → Gen g 1) (A : Matrix (Gen g 1) m Λ) (r : Fin R) (k : m) :
    (generatorChainMatrix Λ ε * A) r k = A (ε r) k := by
  simp [generatorChainMatrix, mul_apply]

theorem Bz_apply_eq_Bf (ε : Fin R → Gen g 1) (u0 : Gen g 1 → Λˣ) (iZ : Λ →+* Λ) (r r' : Fin R) :
    formMatrixInBasis u0 (generatorChainMatrix Λ ε) iZ r r' = ChainToCochainMatrix u0 (ε r') (ε r) := by
  rw [formMatrixInBasis, Matrix.mul_assoc, generatorChainMatrix_mul_apply]
  simp [generatorChainMatrix, mul_apply, apply_ite iZ]

theorem Bf_cusp_column_eq_zero {u0 : Gen g 1 → Λˣ} (hrel : surfaceRelator₄ u0 = 1) (hc : ∀ c, u0 (gx c) = 1) (t : Gen g 1) :
    ChainToCochainMatrix u0 t (gx 0) = 0 := by
  have q := ClosedSurfaceGroupGalois.Du.bf_eq_zero_of_cusp_chain_left compactSupportCohomologyCone_holds u0 hrel hc (k := Pi.single (gx 0) 1)
    ⟨fun i => by simp, fun i => by simp⟩ (Pi.single t 1)
  rw [bf, single_dotProduct, one_mul, mulVec_single_one] at q
  exact q

theorem exists_formMatrix_mul_eq_one {ε : Fin R → Gen g 1} (hinj : Function.Injective ε)
    (hsum : ∀ f : Gen g 1 → Λ, ∑ t, f t = ∑ r, f (ε r) + f (gx 0)) {u0 : Gen g 1 → Λˣ} (hrel : surfaceRelator₄ u0 = 1)
    (hc : ∀ c, u0 (gx c) = 1) (hj : ∀ r, jd u0 (ε r) = 1) (iZ : Λ →+* Λ) :
    ∃ C : Matrix (Fin R) (Fin R) Λ, formMatrixInBasis u0 (generatorChainMatrix Λ ε) iZ * C = 1 := by
  refine ⟨Matrix.of fun r r' => CupProductMatrix u0 (ε r') (ε r), mul_eq_one_comm.1 ?_⟩
  have e : ChainToCochainMatrix u0 * CupProductMatrix u0 = diagonal (jd u0) := by
    rw [ChainToCochainMatrix, Matrix.mul_assoc, nonsing_inv_mul _ (openSubgroupFormulation_holds₃ Λ g 1 u0 hrel).2.2.2.2.1, Matrix.mul_one]
  ext r r'
  have e1 := congrFun (congrFun e (ε r')) (ε r)
  rw [mul_apply, hsum, Bf_cusp_column_eq_zero hrel hc, zero_mul, add_zero, diagonal_apply, hj] at e1
  rw [mul_apply, one_apply]
  simp only [Bz_apply_eq_Bf, of_apply, hinj.eq_iff] at e1 ⊢
  rw [show (if r = r' then (1 : Λ) else 0) = if r' = r then 1 else 0 from if_congr eq_comm rfl rfl, ← e1]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem pairing_cuspVector_eq_unit_smul_boundary {ε : Fin R → Gen g 1}
    (hsum : ∀ f : Gen g 1 → Λ, ∑ t, f t = ∑ r, f (ε r) + f (gx 0)) {u0 : Gen g 1 → Λˣ} (hrel : surfaceRelator₄ u0 = 1)
    (hc : ∀ c, u0 (gx c) = 1) (iZ : Λ →+* Λ) (hι : ∀ t, iZ (u0 t : Λ) = u0⁻¹ t)
    {Dm : Matrix (Gen g 1) (Fin R) Λ} (hD : ∀ r, Dm (ε r) = Pi.single r 1) (hρ : rho u0 ᵥ* Dm = 0)
    {φ : Fin R → Λ} (hφ : Dm *ᵥ φ = bd u0) :
    ∃ c ci : Λ, c * ci = 1 ∧ iZ ∘ φ = -c • (Dm (gx 0) ᵥ* formMatrixInBasis u0 (generatorChainMatrix Λ ε) iZ) := by
  obtain ⟨-, -, F3, -, -, F6, -⟩ := openSubgroupFormulation_holds₃ Λ g 1 u0 hrel
  obtain ⟨ci, hci⟩ := (F3 0).exists_right_inv
  refine ⟨_, ci, hci, funext fun r' => ?_⟩
  have h1 : ∀ r, rho u0 (ε r) = -rho u0 (gx 0) * Dm (gx 0) r := fun r => by
    have q := congrFun hρ r
    rw [vecMul, dotProduct, hsum] at q
    simp only [hD, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Pi.zero_apply] at q
    linear_combination q
  have h2 : φ r' = bd u0 (ε r') := by
    rw [← hφ, mulVec, hD, single_dotProduct, one_mul]
  have h3 := F6 (Pi.single (ε r') 1)
  rw [bf, single_dotProduct, one_mul, dotProduct_single, mul_one, mulVec, dotProduct, hsum, Bf_cusp_column_eq_zero hrel hc,
    zero_mul, add_zero] at h3
  have h4 : iZ (bd u0 (ε r')) = bd u0⁻¹ (ε r') := by rw [bd, bd, map_sub, map_one, hι]
  rw [Function.comp_apply, h2, h4, ← h3, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Bz_apply_eq_Bf, h1]
  ring

theorem koszul_cycles_pairing_eq_wedge_coordinates {B C : Matrix (Fin R) (Fin R) Λ} (hC : B * C = 1) (iZ : Λ →+* Λ) (hιι : ∀ a, iZ (iZ a) = a)
    {c ci : Λ} (hc : c * ci = 1) {φ cu : Fin R → Λ} (hφ : iZ ∘ φ = -c • (cu ᵥ* B)) (i j : Fin R) :
    ∃ a : Fin R → Fin R → Λ, B *ᵥ (iZ ∘ ∑ r, ∑ l, a r l • (φ r • (Pi.single l 1 : Fin R → Λ) -
      φ l • (Pi.single r 1 : Fin R → Λ))) = cu j • (Pi.single i 1 : Fin R → Λ) - cu i • Pi.single j 1 := by
  refine ⟨fun r l => iZ (ci * C r i * C l j), ?_⟩
  have h1 : ∀ k, ci * ∑ r, iZ (φ r) * C r k = -cu k := fun k => by
    have q : (iZ ∘ φ) ᵥ* C = -c • cu := by rw [hφ, smul_vecMul, vecMul_vecMul, hC, vecMul_one]
    have q1 : ∑ r, iZ (φ r) * C r k = -c * cu k := congrFun q k
    rw [q1]
    linear_combination (-cu k) * hc
  have h2 : (iZ ∘ ∑ r, ∑ l, iZ (ci * C r i * C l j) • (φ r • (Pi.single l 1 : Fin R → Λ) -
      φ l • (Pi.single r 1 : Fin R → Λ))) =
      C *ᵥ (cu j • (Pi.single i 1 : Fin R → Λ) - cu i • Pi.single j 1) := by
    funext m
    have e1 : ∑ r, ∑ l, ci * C r i * C l j * (iZ (φ r) * if m = l then 1 else 0) = -cu i * C m j := by
      rw [← h1 i, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    have e2 : ∑ r, ∑ l, ci * C r i * C l j * (iZ (φ l) * if m = r then 1 else 0) = -cu j * C m i := by
      rw [← h1 j, Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    rw [mulVec_sub, mulVec_smul, mulVec_smul, mulVec_single_one, mulVec_single_one]
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_sum, map_mul iZ,
      map_sub, hιι, Pi.single_apply, apply_ite iZ, map_one, map_zero, mul_sub, Finset.sum_sub_distrib, col_apply]
    rw [e1, e2]
    ring
  rw [h2, mulVec_mulVec, hC, one_mulVec]

theorem form_antiHermitian_on_cycles {A : Type} [CommRing A] {n : ℕ} (θ : Λ →+* A) (iZ : Λ →+* Λ) (ι : A →+* A)
    (hι : ∀ f, θ (iZ f) = ι (θ f)) (hιι : ∀ a, ι (ι a) = a) {u0 : Gen g n → Λˣ} (hrel : surfaceRelator₄ u0 = 1)
    (hi : ∀ t, iZ (u0 t : Λ) = u0⁻¹ t) {N : Matrix (Fin R) (Gen g n) Λ} {Dm : Matrix (Gen g n) (Fin R) Λ}
    (hN : N * Dm = 1) {φ : Fin R → Λ} (hφ : Dm *ᵥ φ = bd u0) (v v' : Fin R → A) (hv : v ⬝ᵥ (θ ∘ φ) = 0) :
    v ⬝ᵥ ((formMatrixInBasis u0 N iZ).map θ *ᵥ (ι ∘ v')) = -ι (v' ⬝ᵥ ((formMatrixInBasis u0 N iZ).map θ *ᵥ (ι ∘ v))) := by
  obtain ⟨u, hu⟩ : ∃ u : Gen g n → Aˣ, ∀ t, θ (u0 t) = u t :=
    ⟨fun t => Units.map (θ : Λ →* A) (u0 t), fun _ => rfl⟩
  have hιu : ∀ t, ι (u t : A) = u⁻¹ t := fun t => by rw [← ringHom_map_inv_units_apply θ hu, ← hu t, ← hι, hi]
  rw [dotProduct_map_formMatrix_eq_bf θ iZ ι hι hu hrel, dotProduct_map_formMatrix_eq_bf θ iZ ι hι hu hrel]
  refine leafBaseOverGaussField_holds.2 _ ι g n u (relation_eq_one_of_map θ hu hrel) hιι hιu _ _ ?_
  rw [boundary_dotProduct_eq_vecMul_dotProduct θ hu hφ, vecMul_map_vecMul_map_of_mul_eq_one θ hN, hv]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Du
