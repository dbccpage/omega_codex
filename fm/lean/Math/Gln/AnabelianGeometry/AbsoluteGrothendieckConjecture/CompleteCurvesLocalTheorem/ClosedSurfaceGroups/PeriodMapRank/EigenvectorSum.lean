import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary AbsoluteGrothendieck.W71.Ch PowerSeries
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}

def isThetaEigenvectorWith (Hp : (Fin R → PowerSeries CC) → Prop) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (x : CC)
    (w : Fin R → PowerSeries CC) : Prop := Hp w ∧ ∀ i, ThetaConnection T w i = (1 + C x * X) * w i

def kernelEigenSpan (Hp : (Fin R → PowerSeries CC) → Prop) (T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (δ : Fin R → PowerSeries CC) (x : CC) : Submodule CC (Fin R → PowerSeries CC) :=
  Submodule.span CC {w | isThetaEigenvectorWith Hp T x w ∧ δ ⬝ᵥ w = 0}

def kernelEigenSum (Hp : (Fin R → PowerSeries CC) → Prop) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → PowerSeries CC) :
    Submodule CC (Fin R → PowerSeries CC) := ⨆ y : CC, kernelEigenSpan Hp T δ y

variable (Hp : (Fin R → PowerSeries CC) → Prop) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → PowerSeries CC)

theorem kernelEigenSum_induction (Q : (Fin R → PowerSeries CC) → Prop) (h0 : Q 0) (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hsm : ∀ (c : CC) a, Q a → Q (c • a)) (hgen : ∀ y w, isThetaEigenvectorWith Hp T y w → δ ⬝ᵥ w = 0 → Q w) :
    ∀ w ∈ kernelEigenSum Hp T δ, Q w := by
  intro w hw
  refine Submodule.iSup_induction _ (motive := Q) hw (fun y x hx => ?_) h0 hadd
  induction hx using Submodule.span_induction with
  | mem x hx => exact hgen y x hx.1 hx.2
  | zero => exact h0
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul c a _ ha => exact hsm c a ha

theorem kernelEigenSpan_le_kernelEigenSum (y : CC) : kernelEigenSpan Hp T δ y ≤ kernelEigenSum Hp T δ := le_iSup (fun y => kernelEigenSpan Hp T δ y) y

theorem mem_kernelEigenSum_of_eigenvector {y : CC} {w : Fin R → PowerSeries CC} (hw : isThetaEigenvectorWith Hp T y w) (hd : δ ⬝ᵥ w = 0) :
    w ∈ kernelEigenSum Hp T δ := kernelEigenSpan_le_kernelEigenSum Hp T δ y (Submodule.subset_span ⟨hw, hd⟩)

theorem semilinear_mem_kernelEigenSum (f : (Fin R → PowerSeries CC) →+ (Fin R → PowerSeries CC)) (τ : CC → CC)
    (hsm : ∀ (c : CC) w, f (c • w) = τ c • f w)
    (hf : ∀ y w, isThetaEigenvectorWith Hp T y w → δ ⬝ᵥ w = 0 → f w ∈ kernelEigenSum Hp T δ) :
    ∀ w ∈ kernelEigenSum Hp T δ, f w ∈ kernelEigenSum Hp T δ :=
  kernelEigenSum_induction Hp T δ (fun w => f w ∈ kernelEigenSum Hp T δ) (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [hsm]; exact Submodule.smul_mem _ _ ha) hf

theorem dotProduct_eq_zero_of_mem_kernelEigenSum : ∀ w ∈ kernelEigenSum Hp T δ, δ ⬝ᵥ w = 0 :=
  kernelEigenSum_induction Hp T δ _ (dotProduct_zero _) (fun a b ha hb => by rw [dotProduct_add, ha, hb, add_zero])
    (fun c a ha => by rw [dotProduct_smul, ha, smul_zero]) fun _ _ _ hd => hd

theorem coeff_zero_theta_of_mem_kernelEigenSum : ∀ w ∈ kernelEigenSum Hp T δ, ∀ r, coeff 0 (ThetaConnection T w r) = coeff 0 (w r) :=
  kernelEigenSum_induction Hp T δ _ (fun r => by simp [ThetaConnection])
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

theorem nabla_mem_kernelEigenSum : ∀ w ∈ kernelEigenSum Hp T δ, dividedConnection T w ∈ kernelEigenSum Hp T δ :=
  semilinear_mem_kernelEigenSum Hp T δ (dividedConnection T).toAddMonoidHom id (fun c w => (dividedConnection T).map_smul c w)
    fun y w hw hd => by
      show dividedConnection T w ∈ _
      rw [dividedConnection_eq_smul_of_Th_eq T hw.2]
      exact Submodule.smul_mem _ _ (mem_kernelEigenSum_of_eigenvector Hp T δ hw hd)

theorem ev_cycle_of_mem_kernelEigenSum : ∀ w ∈ kernelEigenSum Hp T δ, isKernelOneJet δ (oneJetMap T w) := by
  intro w hw
  have h1 := dotProduct_eq_zero_of_mem_kernelEigenSum Hp T δ w hw
  have h2 := dotProduct_eq_zero_of_mem_kernelEigenSum Hp T δ _ (nabla_mem_kernelEigenSum Hp T δ w hw)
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
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
