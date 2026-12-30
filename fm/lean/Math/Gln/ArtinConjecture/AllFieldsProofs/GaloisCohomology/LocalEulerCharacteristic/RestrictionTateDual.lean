import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.RestrictionMatrix
set_option autoImplicit false

open ArtinSoluble.P PadicHodge ArtinGalois.TateEulerLimit

namespace ArtinGaloisProofs.CohomologyRestrictScalars₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Fin
variable {E : IntermediateField ℚ_[p] (Qp p)} [FiniteDimensional ℚ_[p] E] {V : Type} [AddCommGroup V] [Module E V]
  [Module ℚ_[p] V] [IsScalarTower ℚ_[p] E V] [FiniteDimensional E V] {m : ℕ} {H : Subgroup (Γ p)} {w : Fin m → V}
  {ρ : Γ p → Module.End E V}

theorem continuousOn_integralBasisMatrix (hw : IntBasis H w ρ) (hc : ∀ (φ : Module.Dual E V) (u : V), ContinuousOn (fun g => φ (ρ g u)) H) :
    ContinuousOn (integralBasisMatrix hw) H := by
  let ψ := LinearEquiv.ofBijective (psiL (p := p) w) (basisCombinationMap_bijective hw)
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  have hI : Topology.IsInducing (fun x : ℤ_[p] => (x : ℚ_[p])) := ⟨rfl⟩
  have key : ∀ g ∈ H, ((integralBasisMatrix hw g i j : ℤ_[p]) : ℚ_[p]) =
      ((LinearMap.proj i).comp ψ.symm.toLinearMap) (ρ g (w j)) := by
    intro g hg
    have e : ρ g (w j) = ψ (fun k => ((integralBasisMatrix hw g k j : ℤ_[p]) : ℚ_[p])) := by rw [apply_eq_sum_integralBasisMatrix hw hg]; rfl
    rw [e]; simp
  refine hI.continuousOn_iff.2 (ContinuousOn.congr ?_ fun g hg => key g hg)
  exact (cont_iff (H : Set (Γ p)) (fun g => ρ g (w j))).1 (fun φ => hc φ (w j)) _

theorem exists_lam : ∃ l : Module.Dual ℚ_[p] E, l 1 ≠ 0 := by
  by_contra h
  simp only [not_exists, ne_eq, not_not] at h
  exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℚ_[p] (1 : E)).1 h)

def dT (l : Module.Dual ℚ_[p] E) (w : Fin m → V) : Module.Dual E V →ₗ[ℚ_[p]] Module.Dual ℚ_[p] (Fin m → ℚ_[p]) where
  toFun φ := (l.comp (φ.restrictScalars ℚ_[p])).comp (psiL w)
  map_add' φ χ := LinearMap.ext fun a => by simp
  map_smul' c φ := LinearMap.ext fun a => by simp

theorem dualTransfer_apply (l : Module.Dual ℚ_[p] E) (φ : Module.Dual E V) (a : Fin m → ℚ_[p]) :
    dT l w φ a = l (φ (psiL w a)) := rfl

theorem dualMap_bijective_of_intBasis (hw : IntBasis H w ρ) {l : Module.Dual ℚ_[p] E} (hl : l 1 ≠ 0) : Function.Bijective (dT l w) := by
  have hinj : Function.Injective (dT l w) := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    have h0 : ∀ v, l (φ v) = 0 := by
      intro v
      obtain ⟨a, rfl⟩ := (basisCombinationMap_bijective hw).2 v
      rw [← dualTransfer_apply, hφ]; rfl
    refine LinearMap.ext fun v => ?_
    by_contra hv
    apply hl
    have := h0 ((φ v)⁻¹ • v)
    rwa [map_smul, smul_eq_mul, inv_mul_cancel₀ hv] at this
  have hV : Module.finrank ℚ_[p] V = m := by
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective (psiL (p := p) w) (basisCombinationMap_bijective hw)), Module.finrank_fin_fun]
  have hdim : Module.finrank ℚ_[p] (Module.Dual E V) = Module.finrank ℚ_[p] (Module.Dual ℚ_[p] (Fin m → ℚ_[p])) := by
    rw [finrank_padic_eq_mul_finrank (E := E) (Module.Dual E V), Subspace.dual_finrank_eq, Subspace.dual_finrank_eq, Module.finrank_fin_fun, ← hV, finrank_padic_eq_mul_finrank (E := E) V]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

theorem dualMap_twistedDualRep (hw : IntBasis H w ρ) (l : Module.Dual ℚ_[p] E) {g : Γ p} (hg : g ∈ H) (φ : Module.Dual E V) :
    dT l w (twistedDualRepOverField (cyclotomicCharInExtension E) ρ g φ) = twistedDualRepOverField (cyclotomicCharPadic₂ p) (integralMatrixRep p (integralBasisMatrix hw)) g (dT l w φ) := by
  refine LinearMap.ext fun a => ?_
  show l ((cyclotomicCharInExtension E g • (ρ g⁻¹).dualMap φ) (psiL w a)) =
    (cyclotomicCharPadic₂ p g • (integralMatrixRep p (integralBasisMatrix hw) g⁻¹).dualMap (dT l w φ)) a
  rw [LinearMap.smul_apply, LinearMap.dualMap_apply, LinearMap.smul_apply, LinearMap.dualMap_apply, dualTransfer_apply,
    psi_comm hw (H.inv_mem hg), show cyclotomicCharInExtension E g = algebraMap ℚ_[p] E (cyclotomicCharPadic₂ p g) from rfl, algebraMap_smul, map_smul]

end Fin

theorem resE_holds : EulerFormulaRestrictScalars p := by
  intro hQ E H V _ _ _ ρ m w fdE hH hρ hw
  letI : Module ℚ_[p] V := Module.compHom V (algebraMap ℚ_[p] E)
  haveI : IsScalarTower ℚ_[p] E V := ⟨fun c e v => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  obtain ⟨hfin, hrank⟩ := hQ H m (integralBasisMatrix hw) hH (integralBasisMatrix_one hw hρ.1) (fun a ha b hb => integralBasisMatrix_mul hw hρ.2.1 ha hb)
    (continuousOn_integralBasisMatrix hw hρ.2.2)
  let ψ := LinearEquiv.ofBijective (psiL (p := p) w) (basisCombinationMap_bijective hw)
  have hf : ∀ g ∈ H, ∀ v, ψ.symm (ρ g v) = integralMatrixRep p (integralBasisMatrix hw) g (ψ.symm v) := by
    intro g hg v
    refine ψ.injective ?_
    rw [LinearEquiv.apply_symm_apply]
    show _ = psiL w _
    rw [psi_comm hw hg]
    exact congrArg (ρ g) (ψ.apply_symm_apply v).symm
  obtain ⟨l, hl⟩ := exists_lam (E := E)
  let T := LinearEquiv.ofBijective (dT l w) (dualMap_bijective_of_intBasis hw hl)
  obtain ⟨hfinE, h1⟩ := h1_tr H ρ (integralMatrixRep p (integralBasisMatrix hw)) ψ.symm hf hfin
  have h0 := h0_tr H ρ (integralMatrixRep p (integralBasisMatrix hw)) ψ.symm hf
  have h0d := h0_tr H (twistedDualRepOverField (cyclotomicCharInExtension E) ρ) (twistedDualRepOverField (cyclotomicCharPadic₂ p) (integralMatrixRep p (integralBasisMatrix hw))) T
    (fun g hg φ => dualMap_twistedDualRep hw l hg φ)
  have hm : m = Module.finrank ℚ_[p] E * Module.finrank E V := by
    rw [← finrank_padic_eq_mul_finrank (E := E) V, ← LinearEquiv.finrank_eq ψ, Module.finrank_fin_fun]
  refine ⟨hfinE, Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ_[p]) (M := E)) ?_⟩
  rw [← h1, hrank, h0, h0d, hm]
  ring

end
end ArtinGaloisProofs.CohomologyRestrictScalars₂
