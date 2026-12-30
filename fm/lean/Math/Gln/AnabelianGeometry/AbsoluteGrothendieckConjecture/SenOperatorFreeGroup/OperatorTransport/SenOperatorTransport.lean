import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.GaloisTransport.HomTransport

namespace AbsoluteGrothendieck.SenOperatorFreeProP.SenOperatorTransport₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem inertiaCyclotomicChar_conj (s t : padicInertiaSubgroup p) : inertiaCyclotomicChar p (s⁻¹ * t * s) = inertiaCyclotomicChar p t := by
  rw [map_mul, map_mul, map_inv, mul_comm _ (inertiaCyclotomicChar p s), ← mul_assoc, mul_inv_cancel,
    one_mul]

theorem inertia_smul_intCast (s : padicInertiaSubgroup p) (k : ℤ) : s • (k : ℂ_[p]) = (k : ℂ_[p]) := by
  have h : (k : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (k : ℚ_[p]) := by rw [map_intCast]
  rw [h]
  exact padicAbsGalois_smul_algebraMap _ _

theorem sen_operator_spec_conjugateEnd {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    {ρ : H0 →* MulAut F} (hc : ∀ σ : H0, Continuous (ρ σ)) (τ : H0) (N : Subgroup F)
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hTh : ThSpec p ρ N Th) :
    ThSpec p ρ (preimageSubgroup ρ τ N) (conjugateEnd τ hc Th) := by
  intro H k φ hHo hHH0 hK hE
  set s : padicInertiaSubgroup p := (τ : padicInertiaSubgroup p) with hs
  set H' : Subgroup (padicInertiaSubgroup p) := H.comap (MulAut.conj s⁻¹).toMonoidHom with hH'
  have hmemH' : ∀ t : padicInertiaSubgroup p, t ∈ H' ↔ s⁻¹ * t * s ∈ H := by
    intro t; simp [hH', Subgroup.mem_comap]
  have hH'o : IsOpen (H' : Set (padicInertiaSubgroup p)) := by
    rw [hH', Subgroup.coe_comap]
    refine hHo.preimage ?_
    have : (⇑(MulAut.conj s⁻¹).toMonoidHom) = fun t => s⁻¹ * t * s := by
      funext t; simp
    rw [this]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hH'H0 : H' ≤ H0 := by
    intro t ht
    have h1 := hHH0 ((hmemH' t).1 ht)
    have : t = s * (s⁻¹ * t * s) * s⁻¹ := by group
    rw [this]
    exact H0.mul_mem (H0.mul_mem τ.2 h1) (H0.inv_mem τ.2)
  have hconj : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H' →
      ((τ⁻¹ * σ * τ : H0) : padicInertiaSubgroup p) ∈ H ∧
      ((τ⁻¹ * σ * τ : H0) : padicInertiaSubgroup p) = s⁻¹ * (σ : padicInertiaSubgroup p) * s ∧
      ∀ u : F, ρ τ⁻¹ (ρ σ u) = ρ (τ⁻¹ * σ * τ) (ρ τ⁻¹ u) := by
    intro σ hσ
    have hcc : ((τ⁻¹ * σ * τ : H0) : padicInertiaSubgroup p) = s⁻¹ * (σ : padicInertiaSubgroup p) * s := by simp [hs]
    refine ⟨hcc ▸ (hmemH' _).1 hσ, hcc, fun u => ?_⟩
    rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul]
    congr 2
    group
  have hin : ∀ x : F, x ∈ N ↔ ρ τ⁻¹ x ∈ preimageSubgroup ρ τ N := by
    intro x; rw [mem_preimageSubgroup_iff₂, action_apply_inv_apply (ρ := ρ) τ x]
  have hmi : ∀ y : N, ρ τ⁻¹ (y : F) ∈ preimageSubgroup ρ τ N := fun y => (hin y).1 y.2
  have hK' : actionPreservesSubgroup p ρ H' N := by
    intro σ hσ u
    obtain ⟨h1, -, h3⟩ := hconj σ hσ
    rw [hin, h3, hK _ h1, ← hin]
  have hE' : isCyclotomicEigenHom p ρ N H' k ((transportHomInv τ hc φ : ContinuousPadicComplexHoms p N) : N → ℂ_[p]) := by
    refine ⟨(transportHomInv τ hc φ).2, fun σ hσ u hu => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hconj σ hσ
    have hw : ρ (τ⁻¹ * σ * τ) (ρ τ⁻¹ (u : F)) ∈ preimageSubgroup ρ τ N := (hK _ h1 _).2 (hmi u)
    have hpt : (⟨ρ τ⁻¹ (ρ σ (u : F)), hmi ⟨_, hu⟩⟩ : preimageSubgroup ρ τ N) =
        ⟨ρ (τ⁻¹ * σ * τ) (ρ τ⁻¹ (u : F)), hw⟩ := Subtype.ext (h3 u)
    have hev := hE.2 _ h1 ⟨ρ τ⁻¹ (u : F), hmi u⟩ hw
    change s • (φ : preimageSubgroup ρ τ N → ℂ_[p]) ⟨ρ τ⁻¹ (ρ σ (u : F)), hmi ⟨_, hu⟩⟩ =
      (rankOneBaseCp p).ι ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) ^ k : ℤ_[p]ˣ) : ℤ_[p]) *
        ((σ : padicInertiaSubgroup p) • (s • (φ : preimageSubgroup ρ τ N → ℂ_[p]) ⟨ρ τ⁻¹ (u : F), hmi u⟩))
    rw [hpt, hev, h2, inertiaCyclotomicChar_conj, padicInertia_smul_mul, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_padicInt_coe, ← inertia_mul_smul,
      ← inertia_mul_smul, show s * (s⁻¹ * (σ : padicInertiaSubgroup p) * s) = (σ : padicInertiaSubgroup p) * s by group]
  have hTψ := hTh H' k (transportHomInv τ hc φ) hH'o hH'H0 hK' hE'
  show transportHom τ hc (Th (transportHomInv τ hc φ)) = (k : ℂ_[p]) • φ
  rw [hTψ, transportHom_smul, inertia_smul_intCast, transportHom_transportHomInv]

end
end AbsoluteGrothendieck.SenOperatorFreeProP.SenOperatorTransport₂
