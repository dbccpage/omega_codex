import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CoefficientLifting.DeRhamCompleteness
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.BdRPlusMapByLevels
open scoped TensorProduct
namespace ArtinGaloisProofs.lim178
noncomputable section
attribute [local instance] ArtinGalois.BdRPlusMapByLevels.padicIntAlgebraBdRPlus

theorem main (p : ℕ) [Fact p.Prime] : Lim178 p := by
  intro E hE
  let bE := Module.finBasis ℚ_[p] E
  let e : Fin (Module.finrank ℚ_[p] E) → Qp p := fun i => (bE i : Qp p)
  have he : LinearIndependent ℚ_[p] e :=
    bE.linearIndependent.map' E.val.toLinearMap (LinearMap.ker_eq_bot.2 fun x y h => Subtype.ext h)
  have heE : ∀ i, e i ∈ E := fun i => (bE i).2
  have sep : ∀ x ∈ CoeffTensorSubmodule p E (BdRPlus p), (∀ k (r : BdRPlus p →ₐ[ℤ_[p]] BdRPlusTruncation p k),
      (∀ b, r b = Ideal.Quotient.mk _ b) →
      Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) r x = 0) → x = 0 := by
    intro x hx h
    obtain ⟨m, rfl⟩ := coeffTensorSubmodule_cov unit_B E bE x hx
    have hm : ∀ i k, m i ∈ ThetaKernelPower p k := by
      intro i k
      have h1 := h k (Ideal.Quotient.mkₐ ℤ_[p] (ThetaKernelPower p k)) (fun b => rfl)
      rw [map_Phi] at h1
      have h3 := congrFun (Phi_zero (unit_D k) e he _ h1) i
      exact Ideal.Quotient.eq_zero_iff_mem.1 h3
    have h0 : m = 0 := funext fun i => eq_zero_of_forall_mem_deRhamIdeal _ (hm i)
    rw [h0]; simp [Phi]
  refine ⟨sep, ?_⟩
  intro R _ J hJ hc
  have cov : ∀ y k, ∃ m : Fin (Module.finrank ℚ_[p] E) → BdRPlusTruncation p k, J k y = Phi e m :=
    fun y k => coeffTensorSubmodule_cov (unit_D k) E bE _ (hJ k y)
  choose c hcJ using cov
  have ccomp : ∀ y i k (b : BdRPlus p), Ideal.Quotient.mk (ThetaKernelPower p (k + 1)) b = c y (k + 1) i →
      Ideal.Quotient.mk (ThetaKernelPower p k) b = c y k i := by
    intro y i k b hb
    let r : BdRPlusTruncation p (k + 1) →ₐ[ℤ_[p]] BdRPlusTruncation p k := Ideal.Quotient.factorₐ ℤ_[p] (deRhamIdeal_antitone (Nat.le_succ k))
    have hr : ∀ b, r (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ b := fun b => rfl
    have h1 := hc k r hr y
    rw [hcJ y (k + 1), hcJ y k, map_Phi] at h1
    have h2 := congrFun (Phi_inj (unit_D k) e he _ _ h1) i
    calc Ideal.Quotient.mk (ThetaKernelPower p k) b = r (Ideal.Quotient.mk (ThetaKernelPower p (k + 1)) b) := rfl
      _ = r (c y (k + 1) i) := by rw [hb]
      _ = c y k i := h2
  choose b hb using fun y i => exists_lift_of_compatible_deRhamIdeal (fun k => c y k i) (fun k x hx => ccomp y i k x hx)
  let F : R → Qp p ⊗[ℤ_[p]] BdRPlus p := fun y => Phi e (b y)
  have hF : ∀ y, F y ∈ CoeffTensorSubmodule p E (BdRPlus p) := fun y => Phi_mem E e heE _
  have hFk : ∀ y k (r : BdRPlus p →ₐ[ℤ_[p]] BdRPlusTruncation p k), (∀ b, r b = Ideal.Quotient.mk _ b) →
      Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) r (F y) = J k y := by
    intro y k r hr
    simp only [F]
    rw [map_Phi, hcJ y k]
    congr 1
    funext i
    rw [hr]
    exact hb y i k
  refine ⟨{ toFun := F, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    fun y => hF y, fun k r hr y => hFk y k r hr⟩
  · refine sub_eq_zero.1 (sep _ (Submodule.sub_mem _ (hF 1) (one_mem_coeffTensorSubmodule E)) fun k r hr => ?_)
    rw [map_sub, hFk 1 k r hr, map_one, map_one, sub_self]
  · intro y y'
    refine sub_eq_zero.1 (sep _ (Submodule.sub_mem _ (hF _) (coeffTensorSubmodule_mul E _ _ (hF y) (hF y')))
      fun k r hr => ?_)
    rw [map_sub, map_mul, hFk _ k r hr, hFk y k r hr, hFk y' k r hr, map_mul, sub_self]
  · refine sep _ (hF 0) fun k r hr => ?_
    rw [hFk 0 k r hr, map_zero]
  · intro y y'
    refine sub_eq_zero.1 (sep _ (Submodule.sub_mem _ (hF _) (Submodule.add_mem _ (hF y) (hF y')))
      fun k r hr => ?_)
    rw [map_sub, map_add, hFk _ k r hr, hFk y k r hr, hFk y' k r hr, map_add, sub_self]

end
end ArtinGaloisProofs.lim178

theorem ArtinGalois.PadicHodgeTateDualityStatements.lim178C_holds : ArtinGalois.PadicHodgeTateDualityStatements.Lim178C := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.Lim178C
  intro q _
  exact ArtinGaloisProofs.lim178.main q
