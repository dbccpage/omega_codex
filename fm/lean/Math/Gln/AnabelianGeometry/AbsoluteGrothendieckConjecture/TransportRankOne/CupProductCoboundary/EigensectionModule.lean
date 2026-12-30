import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.JetsInKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Basic

namespace AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.W71.Ch PowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}

def kernelEigensectionModule (β0 : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → PowerSeries CC) :
    Submodule CC (Fin R → PowerSeries CC) := ⨆ y : CC, EigensectionsInKernelDelta p β0 T δ y

variable (β0 : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → PowerSeries CC)

theorem N_pred (Q : (Fin R → PowerSeries CC) → Prop) (h0 : Q 0) (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hsm : ∀ (c : CC) a, Q a → Q (c • a)) (hgen : ∀ y w, IsEig β0 T y w → δ ⬝ᵥ w = 0 → Q w) :
    ∀ w ∈ kernelEigensectionModule β0 T δ, Q w := by
  intro w hw
  refine Submodule.iSup_induction _ (motive := Q) hw (fun y x hx => ?_) h0 hadd
  induction hx using Submodule.span_induction with
  | mem x hx => exact hgen y x hx.1 hx.2
  | zero => exact h0
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul c a _ ha => exact hsm c a ha

theorem KZ_le_eigensectionModule (y : CC) : EigensectionsInKernelDelta p β0 T δ y ≤ kernelEigensectionModule β0 T δ := le_iSup (fun y => EigensectionsInKernelDelta p β0 T δ y) y

theorem mem_kernelEigensectionModule_of_isEig {y : CC} {w : Fin R → PowerSeries CC} (hw : IsEig β0 T y w) (hd : δ ⬝ᵥ w = 0) :
    w ∈ kernelEigensectionModule β0 T δ := KZ_le_eigensectionModule β0 T δ y (Submodule.subset_span ⟨hw, hd⟩)

theorem kernelEigensectionModule_map_mem (f : (Fin R → PowerSeries CC) →+ (Fin R → PowerSeries CC)) (τ : CC → CC)
    (hsm : ∀ (c : CC) w, f (c • w) = τ c • f w)
    (hf : ∀ y w, IsEig β0 T y w → δ ⬝ᵥ w = 0 → f w ∈ kernelEigensectionModule β0 T δ) :
    ∀ w ∈ kernelEigensectionModule β0 T δ, f w ∈ kernelEigensectionModule β0 T δ :=
  N_pred β0 T δ (fun w => f w ∈ kernelEigensectionModule β0 T δ) (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [hsm]; exact Submodule.smul_mem _ _ ha) hf

theorem dotProduct_eq_zero_of_mem_kernelEigensectionModule : ∀ w ∈ kernelEigensectionModule β0 T δ, δ ⬝ᵥ w = 0 :=
  N_pred β0 T δ _ (dotProduct_zero _) (fun a b ha hb => by rw [dotProduct_add, ha, hb, add_zero])
    (fun c a ha => by rw [dotProduct_smul, ha, smul_zero]) fun _ _ _ hd => hd

theorem N_c0 : ∀ w ∈ kernelEigensectionModule β0 T δ, ∀ r, coeff 0 (ThetaConnection T w r) = coeff 0 (w r) :=
  N_pred β0 T δ _ (fun r => by simp [ThetaConnection])
    (fun a b ha hb r => by
      have := congrFun ((thetaLinearMap₂ T).map_add a b) r
      simp only [thetaLinearMap₂, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [this, Pi.add_apply, Pi.add_apply, map_add, map_add, ha, hb])
    (fun c a ha r => by
      have := congrFun ((thetaLinearMap₂ T).map_smul c a) r
      simp only [thetaLinearMap₂, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply] at this
      rw [this, Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, ha])
    fun y w hw _ r => by
      rw [hw.2 r, powerSeries_coeff_zero_mul]
      simp

theorem dividedConnection_mem_eigensectionModule : ∀ w ∈ kernelEigensectionModule β0 T δ, dividedConnection T w ∈ kernelEigensectionModule β0 T δ :=
  kernelEigensectionModule_map_mem β0 T δ (dividedConnection T).toAddMonoidHom id (fun c w => (dividedConnection T).map_smul c w)
    fun y w hw hd => by
      show dividedConnection T w ∈ _
      rw [dividedConnection_eq_smul_of_Th_eq T hw.2]
      exact Submodule.smul_mem _ _ (mem_kernelEigensectionModule_of_isEig β0 T δ hw hd)

theorem N_Z : ∀ w ∈ kernelEigensectionModule β0 T δ, isKernelOneJet δ (oneJetMap T w) := by
  intro w hw
  have h1 := dotProduct_eq_zero_of_mem_kernelEigensectionModule β0 T δ w hw
  have h2 := dotProduct_eq_zero_of_mem_kernelEigensectionModule β0 T δ _ (dividedConnection_mem_eigensectionModule β0 T δ w hw)
  have e0 := congrArg (coeff 0) h1
  have e1 := congrArg (coeff 1) h1
  have e2 := congrArg (coeff 0) h2
  simp only [dotProduct, map_sum, powerSeries_coeff_zero_mul, powerSeries_coeff_one_mul₂, map_zero] at e0 e1 e2
  refine ⟨by simpa [oneJetMap_inl] using e0, ?_⟩
  simp only [oneJetMap_inl, oneJetMap_inr, mul_sub]
  rw [Finset.sum_congr rfl fun r _ => show coeff 1 (δ r) * coeff 0 (w r) + (coeff 0 (δ r) * coeff 1 (w r) -
    coeff 0 (δ r) * coeff 0 (dividedConnection T w r)) = (coeff 0 (δ r) * coeff 1 (w r) + coeff 1 (δ r) * coeff 0 (w r)) -
    coeff 0 (δ r) * coeff 0 (dividedConnection T w r) by ring, Finset.sum_sub_distrib, e1, e2, sub_zero]

end
end AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
