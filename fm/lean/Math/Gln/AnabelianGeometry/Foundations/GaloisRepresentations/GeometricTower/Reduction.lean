import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.Statements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.CosetRepresentatives
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.RestrictionToStableField
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.IntegralRepresentation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.GeometricSubgroup

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

open B CurveTraceFormula GeometricTowerFields FunctionFieldLFunctionRoots

theorem existsTowerSetup_of (hF : ExistsStableFunctionField) (hS : TowerStableUnderGroup) (hFr : RestrictsToFrobenius) (hP : ExistsFrobeniusLift)
    (hO : ExistsIntegralOrder) (hK : NormalizedRepTrivialOverTower) (hOp : TowerRepOpenKernels) (hI : OpenSubgroupHasFiniteIndex) : ExistsTowerSetup := by
  intro l p _ hp hlp ka K _ _ _ _ _ hKf pi hpi E _ _ _ _ _ j W hW hDeg s hs hs2 hs1 f ch et hf hch hGal
  obtain ⟨L', iL, hc, hk1, hk2, hFun, hCl, hAlg, hl0, hHyp, hNe, hRestrictionMapsStabilizers, hFixU, hFixB⟩ :=
    hF l p hp hlp ka K hKf f hf et.ker inferInstance hGal.1
  let T := twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')
  obtain ⟨act, hact⟩ := exists_ringAut_action_of_stable L' T (hS l p hp hlp ka K hKf f L' hc hFun hRestrictionMapsStabilizers)
  obtain ⟨ph0, hph0⟩ := hP p hp ka K hKf
  have : et.ker.FiniteIndex := hI K et.ker hGal.1
  obtain ⟨Γ, iG, iF, lift, σΓ, hl1, hl2, hl3, hl4, hl5⟩ := exists_quotient_representatives_conj et.ker (GeometricSubgroup₂ p K) ph0
  obtain ⟨O, i1, i2, i3, i4, i5, ι, hι, hn, hr⟩ := hO l K E j W hW s hs hs2 hs1
  have hR : ∀ h i i', (NormalizedRepGLHom j W s h : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) i i' ∈ Set.range ι :=
    fun h i i' => hr h i i'
  have hlift : ∀ g : towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L'), ∃ σ : HE.GK K,
      ∀ x : T, ((g x : T) : HE.Cl K) = σ (x : HE.Cl K) := fun g => exists_algEquiv_lift_of_intermediate L' T g
  have hwd : ∀ (g : towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')) (σ σ' : HE.GK K),
      (∀ x : T, ((g x : T) : HE.Cl K) = σ (x : HE.Cl K)) →
      (∀ x : T, ((g x : T) : HE.Cl K) = σ' (x : HE.Cl K)) → NormalizedRepGLHom j W s σ = NormalizedRepGLHom j W s σ' := by
    intro g σ σ' h h'
    have hτ : NormalizedRepGLHom j W s (σ⁻¹ * σ') = 1 := by
      apply Units.ext
      rw [normalizedRepGLHom_val]
      apply hK l p hp hlp ka K hKf E j W hW s hs hs2 hs1 f L' hc hFun hRestrictionMapsStabilizers
      intro x
      rw [AlgEquiv.mul_apply, ← h' x, h x, AlgEquiv.aut_inv]
      exact σ.symm_apply_apply _
    calc NormalizedRepGLHom j W s σ = NormalizedRepGLHom j W s σ * NormalizedRepGLHom j W s (σ⁻¹ * σ') := by rw [hτ, mul_one]
      _ = NormalizedRepGLHom j W s σ' := by rw [← map_mul, mul_inv_cancel_left]
  obtain ⟨ρ, hρ⟩ := IntegralMatrixRepresentationTower.exists_representation_compatible_of_rel ι hι (NormalizedRepGLHom j W s) hR
    (fun (g : towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')) (σ : HE.GK K) =>
      ∀ x : T, ((g x : T) : HE.Cl K) = σ (x : HE.Cl K)) hlift hwd (fun x => rfl)
    (fun g g' σ σ' h h' x => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h (g' x), h' x])
  obtain ⟨Ψ, hΨ⟩ := exists_order_rep_of_entries_mem_range ι hι (NormalizedRepGLHom j W s) hR
  letI : Fintype ka := Fintype.ofFinite ka
  obtain ⟨nq, -, hq⟩ := FiniteField.card ka p
  have hq' : Nat.card ka = p ^ (nq : ℕ) := by rw [Nat.card_eq_fintype_card, hq]
  refine ⟨L', iL, PlacesOverFinsetOfPlaces (p := p) f L', O, i1, i2, i3, i4, i5, ι, ρ, act, Ψ,
    et.ker ⊓ GeometricSubgroup₂ p K, Γ, iG, iF, lift, σΓ, ph0, hc, rfl, hk1, hk2, hFun, hCl, hAlg, hl0,
    hHyp, hNe, hι, hn, ?_, hact, fun g σ h => hρ g σ h, fun σ => hΨ σ, ?_,
    fun σ g => exists_algEquiv_eq_conj_action L' T act hact hRestrictionMapsStabilizers σ g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hl3, hl4, hl5, ?_⟩
  · exact fun c => hOp l p hp hlp ka K hKf E j W hW s hs hs2 hs1 f L' hc hFun hRestrictionMapsStabilizers O ι hι hn ρ
      hlift (fun g σ h => hρ g σ h) c
  · intro σ g g' hcj v
    obtain ⟨τ, hτ⟩ := hlift g
    refine rep_conj_compat_of_rel ι hι (NormalizedRepGLHom j W s) ρ Ψ
      (fun (g : towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')) (σ : HE.GK K) =>
        ∀ x : T, ((g x : T) : HE.Cl K) = σ (x : HE.Cl K)) hρ hΨ σ τ g g' hτ ?_ v
    intro x
    have h0 := hact σ ((act σ).symm x)
    rw [RingEquiv.apply_symm_apply] at h0
    rw [hcj x, hact, hτ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    conv_rhs => rw [h0, AlgEquiv.symm_apply_apply]
  · intro u hu; exact (geometricSubgroup₂_mem u).1 hu.2
  · intro u hu; exact hu.1
  · intro u hu; exact hFixU u hu.1 ((geometricSubgroup₂_mem u).1 hu.2)
  · intro σ hσ h; exact ⟨hFixB σ hσ h, (geometricSubgroup₂_mem σ).2 hσ⟩
  · intro u hu; exact exists_algEquiv_eq_action_of_fixed L' T act hact u (hFixU u hu.1 ((geometricSubgroup₂_mem u).1 hu.2))
  · intro γ; exact (geometricSubgroup₂_mem _).1 (hl1 γ)
  · intro σ hσ; exact hl2 σ ((geometricSubgroup₂_mem σ).2 hσ)
  · intro m hm γ
    have hdm : 1 ≤ (nq : ℕ) * m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero nq.ne_zero (by omega))
    rw [hq', ← pow_mul]
    apply hFr l p hp hlp ka K hKf f L' hc hFun hRestrictionMapsStabilizers act hact _ _ hdm
    intro c
    rw [AlgEquiv.mul_apply, pow_apply_constant_eq_pow_pow ph0 (Nat.card ka) hph0 m c, map_pow, geometricSubgroup₂_fix (hl1 γ) c,
      hq', ← pow_mul]

end G
end PadicSections
