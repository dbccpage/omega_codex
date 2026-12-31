import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ : H0 →* MulAut F}

theorem u0_tr_cyc_iff (hA : isJointlyContinuousAction p H0 F ρ) (τ : H0) (x z : F) :
    z ∈ Cyc (ρ τ⁻¹ x) ↔ ρ τ z ∈ Cyc x := by
  constructor
  · intro h
    have h' : ρ τ z ∈ Cyc (ρ τ (ρ τ⁻¹ x)) := map_mem_cyc_map _ (continuous_action_mulAut p hA τ) h
    rwa [action_apply_inv_apply₂] at h'
  · intro h
    have h' : ρ τ⁻¹ (ρ τ z) ∈ Cyc (ρ τ⁻¹ x) := map_mem_cyc_map _ (continuous_action_mulAut p hA τ⁻¹) h
    rwa [action_inv_apply_apply₂] at h'

theorem u0_tr_chi_conj (τ σ : padicInertiaSubgroup p) : inertiaCyclotomicChar p (τ * σ * τ⁻¹) = inertiaCyclotomicChar p σ := by
  rw [map_mul, map_mul, map_inv, mul_comm (inertiaCyclotomicChar p τ) (inertiaCyclotomicChar p σ), mul_assoc,
    mul_inv_cancel, mul_one]

theorem hasWeightIn_of_action_inv (hG : GalHypS p H0 F ρ) (τ : H0) (W W' : Subgroup F)
    (memW' : ∀ u : F, u ∈ W' ↔ ρ τ u ∈ W) (y : F) (w : ℤ)
    (hW : hasWeightIn p ρ W' (ρ τ⁻¹ y) w) : hasWeightIn p ρ W y w := by
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  have hH0o : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hG.2.1
  intro H k φ hy hHo hHle hK hE hne
  let H' : Subgroup (padicInertiaSubgroup p) := H.comap (MulAut.conj ((τ : H0) : padicInertiaSubgroup p)).toMonoidHom ⊓ H0
  have memH' : ∀ x : padicInertiaSubgroup p, x ∈ H' ↔ ((τ : H0) : padicInertiaSubgroup p) * x * ((τ : H0) : padicInertiaSubgroup p)⁻¹ ∈ H ∧ x ∈ H0 := fun x => Iff.rfl
  have hH'o : IsOpen (H' : Set (padicInertiaSubgroup p)) := by
    have hc : Continuous fun x : padicInertiaSubgroup p => ((τ : H0) : padicInertiaSubgroup p) * x * ((τ : H0) : padicInertiaSubgroup p)⁻¹ := by fun_prop
    exact IsOpen.inter (hHo.preimage hc) hH0o
  have hH'le : H' ≤ H0 := fun x hx => hx.2
  have hconj : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H' → ((τ * σ * τ⁻¹ : H0) : padicInertiaSubgroup p) ∈ H := by
    intro σ hσ
    have := ((memH' _).1 hσ).1
    simpa using this
  have hrho : ∀ (σ : H0) (u : F), ρ τ (ρ σ u) = ρ (τ * σ * τ⁻¹) (ρ τ u) := by
    intro σ u
    simp only [map_mul, MulAut.mul_apply, action_inv_apply_apply₂]
  have hK' : actionPreservesSubgroup p ρ H' W' := by
    intro σ hσ u
    rw [memW', memW', hrho]
    exact hK _ (hconj σ hσ) (ρ τ u)
  have hyW' : ρ τ⁻¹ y ∈ W' := by rw [memW', action_apply_inv_apply₂]; exact hy
  let φ' : W' → ℂ_[p] := fun u => (((τ : H0) : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • φ ⟨ρ τ u, (memW' u).1 u.2⟩
  have hsc : Continuous fun z : ℂ_[p] => (((τ : H0) : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • z := by
    show Continuous fun z : ℂ_[p] => ((((τ : H0) : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • z
    exact continuous_const_smul _
  have hE' : isCyclotomicEigenHom p ρ W' H' k φ' := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h1 : Continuous fun u : W' => (⟨ρ τ u, (memW' u).1 u.2⟩ : W) :=
        Continuous.subtype_mk ((continuous_action_mulAut p hA τ).comp continuous_subtype_val) _
      exact hsc.comp (hE.1.1.comp h1)
    · intro u v
      have e : (⟨ρ τ ((u * v : W') : F), (memW' _).1 (u * v).2⟩ : W) =
          ⟨ρ τ u, (memW' u).1 u.2⟩ * ⟨ρ τ v, (memW' v).1 v.2⟩ := by
        apply Subtype.ext
        simp
      show (((τ : H0) : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • φ ⟨ρ τ ((u * v : W') : F), (memW' _).1 (u * v).2⟩ = _
      rw [e, hE.1.2]
      exact smul_add _ _ _
    · intro σ hσ u h
      have h2 : ρ (τ * σ * τ⁻¹) (ρ τ (u : F)) ∈ W := by rw [← hrho]; exact (memW' _).1 h
      have e : (⟨ρ τ (ρ σ (u : F)), (memW' _).1 h⟩ : W) = ⟨ρ (τ * σ * τ⁻¹) (ρ τ (u : F)), h2⟩ :=
        Subtype.ext (hrho σ u)
      have hE2 := hE.2 (τ * σ * τ⁻¹) (hconj σ hσ) ⟨ρ τ u, (memW' u).1 u.2⟩ h2
      show (((τ : H0) : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • φ ⟨ρ τ (ρ σ (u : F)), (memW' _).1 h⟩ = _
      rw [e, hE2]
      have hc : ((τ * σ * τ⁻¹ : H0) : padicInertiaSubgroup p) = ((τ : H0) : padicInertiaSubgroup p) * (σ : padicInertiaSubgroup p) * ((τ : H0) : padicInertiaSubgroup p)⁻¹ := by simp
      rw [hc, u0_tr_chi_conj]
      have step : ∀ (c : ℤ_[p]) (a b : padicInertiaSubgroup p) (z : ℂ_[p]),
          a • ((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι c * b • z) = (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι c * ((a * b) • z) := by
        intro c a b z
        have h1 : a • ((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι c * b • z) =
            a • (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι c * a • b • z := smul_mul' a _ _
        have h2 : a • (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι c = (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι c :=
          AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) a c
        have h3 : a • b • z = (a * b) • z := smul_smul a b z
        rw [h1, h2, h3]
      rw [step]
      show _ = _ * ((σ : padicInertiaSubgroup p) • (((τ : H0) : padicInertiaSubgroup p)⁻¹ • φ ⟨ρ τ u, (memW' u).1 u.2⟩))
      have h4 : (σ : padicInertiaSubgroup p) • (((τ : H0) : padicInertiaSubgroup p)⁻¹ • φ ⟨ρ τ u, (memW' u).1 u.2⟩) =
          ((σ : padicInertiaSubgroup p) * ((τ : H0) : padicInertiaSubgroup p)⁻¹) • φ ⟨ρ τ u, (memW' u).1 u.2⟩ := smul_smul _ _ _
      rw [h4]
      congr 2
      group
  have hne' : φ' ⟨ρ τ⁻¹ y, hyW'⟩ ≠ 0 := by
    have e : (⟨ρ τ (ρ τ⁻¹ y), (memW' _).1 hyW'⟩ : W) = ⟨y, hy⟩ := Subtype.ext (action_apply_inv_apply₂ p τ y)
    show (((τ : H0) : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • φ ⟨ρ τ (ρ τ⁻¹ y), (memW' _).1 hyW'⟩ ≠ 0
    rw [e]
    exact (smul_ne_zero_iff_ne _).2 hne
  exact hW H' k φ' hyW' hH'o hH'le hK' hE' hne'

end

theorem u0_tr_iwahori_invariant : actionKeepsWeight p := by
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e hL τ d w hd
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  intro c hc hdc W hWn hWo y hy
  obtain ⟨t, ht⟩ := hy
  apply hasWeightIn_of_action_inv p hG τ W (W.comap ((ρ τ : MulAut F) : F →* F)) (fun u => Iff.rfl) y w
  have hc' : MaxCyc (ρ τ⁻¹ c) := maxCyc_action p hA τ⁻¹ hc
  have hdc' : d ∈ Cyc (ρ τ⁻¹ c) := by
    rw [u0_tr_cyc_iff p hA]; exact hdc
  have hWn' : (W.comap ((ρ τ : MulAut F) : F →* F)).Normal := hWn.comap _
  have hWo' : IsOpen ((W.comap ((ρ τ : MulAut F) : F →* F) : Subgroup F) : Set F) :=
    hWo.preimage (continuous_action_mulAut p hA τ)
  refine hd (ρ τ⁻¹ c) hc' hdc' _ hWn' hWo' (ρ τ⁻¹ y) ⟨ρ τ⁻¹ t, ?_⟩
  have e : ρ τ⁻¹ t * ρ τ⁻¹ c * (ρ τ⁻¹ t)⁻¹ = ρ τ⁻¹ (t * c * t⁻¹) := by simp [map_mul, map_inv]
  ext z
  rw [e, Subgroup.mem_inf, u0_tr_cyc_iff p hA, u0_tr_cyc_iff p hA, ht, Subgroup.mem_inf]
  rfl

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
