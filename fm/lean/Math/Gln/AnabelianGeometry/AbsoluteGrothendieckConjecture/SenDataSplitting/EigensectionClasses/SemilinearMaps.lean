import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.AdaptedBasis

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)}

def rescaleMapHom (σ : CC →+* CC) (χ : CC) : PowerSeries CC →+* PowerSeries CC := (rescale χ).comp (PowerSeries.map σ)

theorem A_coeff (σ : CC →+* CC) (χ : CC) (f : PowerSeries CC) (n : ℕ) :
    coeff n (rescaleMapHom σ χ f) = χ ^ n * σ (coeff n f) := by simp [rescaleMapHom, coeff_rescale]

theorem semilinearMap_es (σ : CC →+* CC) (χ y : CC) : rescaleMapHom σ χ (es y) = es (χ * σ y) := by
  ext n
  simp [A_coeff, es, coeff_rescale, coeff_exp, mul_pow, mul_assoc]

theorem rescaleMapHom_C (σ : CC →+* CC) (χ c : CC) : rescaleMapHom σ χ (C c) = C (σ c) := by
  ext n
  rw [A_coeff, coeff_C, coeff_C]
  split_ifs with hn <;> simp [hn]

theorem A_X (σ : CC →+* CC) (χ : CC) : rescaleMapHom σ χ X = C χ * X := by
  ext n
  rw [A_coeff, coeff_C_mul, coeff_X]
  split_ifs with hn <;> simp [hn]

theorem semilinearMap_X_mul_derivative (σ : CC →+* CC) (χ : CC) (f : PowerSeries CC) :
    rescaleMapHom σ χ (X * derivative (R := CC) f) = X * derivative (R := CC) (rescaleMapHom σ χ f) := by
  ext n
  rw [A_coeff]
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul, coeff_derivative, A_coeff, mul_assoc]

theorem A_hol {σ : CC →+* CC} (hσ : ∀ a, ‖σ a‖ = ‖a‖) {χ : CC} (hχ : ‖χ‖ = 1)
    (hb : ∀ a, ∃ a', χ * σ (β a) = β a') (hc : holomorphicClosureProperties β) {f : PowerSeries CC} (hf : Hol β f) :
    Hol β (rescaleMapHom σ χ f) := by
  intro r hr
  obtain ⟨S, g, e, hg⟩ := hf r hr
  rw [e, map_sum]
  refine (holomorphicOnRadiusSubring hc r hr).sum_mem fun a ha => ?_
  obtain ⟨a', ha'⟩ := hb a
  rw [map_mul, semilinearMap_es, ha']
  refine (holomorphicOnRadiusSubring hc r hr).mul_mem (eigensection_holR_es r a') (holR_poly hc.zero r _ ?_)
  simpa [Conv, A_coeff, hσ, hχ] using hg a ha

theorem eigensectionClass_trans (σ : CC ≃+* CC) (hσ : ∀ a, ‖σ a‖ = ‖a‖) {χ : CC} (hχ : ‖χ‖ = 1)
    (hb : ∀ a, ∃ a', χ * σ (β a) = β a') (hc : holomorphicClosureProperties β) {U V : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    (hUV : U * V = 1) (hU : ∀ i j, Hol β (U i j))
    (hT : U * T.map (rescaleMapHom σ χ) = U.map (fun f => X * derivative (R := CC) f) + T * U) (y : CC)
    [FiniteDimensional CC (Eig β T y)] [FiniteDimensional CC (Eig β T (χ * σ y))] :
    Module.finrank CC (Eig β T y) ≤ Module.finrank CC (Eig β T (χ * σ y)) := by
  let A := rescaleMapHom (σ : CC →+* CC) χ
  have hE : ∀ v, IsEig β T y v → IsEig β T (χ * σ y) (U *ᵥ fun r => A (v r)) := fun v hv => by
    refine ⟨mulVec_apply_mem_of_mem (holomorphicSubring hc) hU fun r => A_hol hσ hχ hb hc (hv.1 r), fun i => ?_⟩
    have h1 : (fun r => X * derivative (R := CC) (A (v r))) + T.map A *ᵥ (fun r => A (v r)) =
        (1 + C (χ * σ y) * X : PowerSeries CC) • fun r => A (v r) := by
      funext r
      have h2 := congrArg A (hv.2 r)
      simp only [ThetaConnection, map_add, map_mul A (1 + C y * X), map_mul A (C y), map_one, A, semilinearMap_X_mul_derivative, rescaleMapHom_C, A_X] at h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul, A]
      have h0 : (T.map (rescaleMapHom (σ : CC →+* CC) χ) *ᵥ fun r => rescaleMapHom (σ : CC →+* CC) χ (v r)) r =
          rescaleMapHom (σ : CC →+* CC) χ ((T *ᵥ v) r) := by simp [Matrix.mulVec, dotProduct]
      rw [h0, h2]
      simp only [RingHom.coe_coe]
      ring
    have h3 := congrFun (congrArg (fun z => U *ᵥ z) h1) i
    simp only [mulVec_add, mulVec_smul, mulVec_mulVec, A, hT, add_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h3
    simp only [ThetaConnection, mulVec_mulVec, A]
    rw [← h3, ← add_assoc]
    congr 1
    simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
      Matrix.map_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  let k := Module.finBasis CC (Eig β T y)
  let g : Fin (Module.finrank CC (Eig β T y)) → Eig β T (χ * σ y) := fun i =>
    ⟨_, (mem_Eig hc T _ _).mpr (hE _ ((mem_Eig hc T _ _).mp (k i).2))⟩
  have hli : LinearIndependent CC g := by
    rw [Fintype.linearIndependent_iff]
    intro c hcg i
    have h1 : U *ᵥ (∑ i, c i • fun r => A ((k i).1 r)) = 0 := by
      have h2 := congrArg Subtype.val hcg
      rw [Submodule.coe_sum] at h2
      rw [mulVec_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
      rw [mulVec_smul]
      rfl
    have h3 := congrArg (fun z => V *ᵥ z) h1
    simp only [mulVec_mulVec, mul_eq_one_comm.mp hUV, one_mulVec, mulVec_zero] at h3
    have h4 : ∑ i, σ.symm (c i) • k i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      funext r
      ext n
      have h5 := congrArg (coeff n) (congrFun h3 r)
      simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, A, A_coeff, smul_eq_mul, Pi.zero_apply,
        map_zero, RingHom.coe_coe] at h5
      have χ0 : χ ^ n ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (hχ ▸ one_pos))
      apply σ.injective
      apply mul_left_cancel₀ χ0
      simp only [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, map_sum, map_smul, smul_eq_mul, map_mul,
        RingEquiv.apply_symm_apply, Finset.mul_sum, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, mul_zero]
      rw [← h5]
      exact Finset.sum_congr rfl fun j _ => by ring
    simpa using Fintype.linearIndependent_iff.mp k.linearIndependent _ h4 i
  simpa using hli.fintype_card_le_finrank

end
end AbsoluteGrothendieck.W71.Ch
