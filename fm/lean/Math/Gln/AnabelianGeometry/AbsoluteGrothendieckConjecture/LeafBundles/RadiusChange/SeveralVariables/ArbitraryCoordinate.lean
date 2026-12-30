import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.SeveralVariables.PermutedStableBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.FirstVariable.Statement

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

def renameDerivation (σ : Fin g ≃ Fin g) (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) :
    Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C') :=
  Derivation.mk' ((renameEquiv C' σ).toLinearMap ∘ₗ d.toLinearMap ∘ₗ (renameEquiv C' σ).symm.toLinearMap)
    (fun a b => by
      change renameEquiv C' σ (d ((renameEquiv C' σ).symm (a * b))) =
        a • renameEquiv C' σ (d ((renameEquiv C' σ).symm b)) + b • renameEquiv C' σ (d ((renameEquiv C' σ).symm a))
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul])

theorem renameDerivation_apply (σ : Fin g ≃ Fin g)
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) (f : MvPowerSeries (Fin g) C') :
    renameDerivation σ d f = renameEquiv C' σ (d ((renameEquiv C' σ).symm f)) := rfl

theorem renameData_Dκ (σ : Fin g ≃ Fin g) (ρ τ : Fin g → ℝ) (h : ∀ i, τ (σ i) = ρ i) [Fact (∀ i, 0 < ρ i)]
    [Fact (∀ i, 0 < τ i)] {n m : ℕ} (Z : gaussPointOperatorData (C' := C') ρ n m)
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) (κ : C')
    (hZD : ∀ f, (Z.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) (f : polyradiusTateAlgebra C' g τ) :
    ((renameData σ ρ τ h Z).D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * renameDerivation σ d f := by
  have hC : renameEquiv C' σ (MvPowerSeries.C κ) = MvPowerSeries.C κ := by
    rw [MvPowerSeries.c_eq_algebraMap]
    exact AlgEquiv.commutes _ _
  change renameEquiv C' σ (Z.D ((tateRenameEquiv (C' := C') σ ρ τ h).symm f) : MvPowerSeries (Fin g) C') = _
  rw [hZD, map_mul, hC, renameDerivation_apply]
  rfl

theorem radiusChangeCoordinate_of (h0 : radiusChangeFirstVariable) : radiusChangeCoordinate := by
  intro C' _ _ _ _ _ g r r' hr' hrr hr1 har har' n m d κ hdb ρ ρ' _ _ i hρ hρ' hoff hi Z Z' hZD hZ'D he hU
    heR hUR hε hε0 hε1 hc0 hκ b A hst b' A' hst' k q hq hq' hq1 hqc
  obtain ⟨G, rfl⟩ : ∃ G, g = G + 1 := ⟨g - 1, by have := i.pos; omega⟩
  obtain ⟨σ, hσ0, hσi⟩ : ∃ σ : Fin (G + 1) ≃ Fin (G + 1), σ.symm 0 = i ∧ ∀ x, σ.symm x = i → x = 0 := by
    refine ⟨Equiv.swap 0 i, by rw [Equiv.symm_swap, Equiv.swap_apply_left], fun x hx => ?_⟩
    rw [Equiv.symm_swap, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hx
    exact hx
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin (G + 1) → ℝ, ∀ j, τ (σ j) = ρ j := ⟨fun j => ρ (σ.symm j), fun j => by simp⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ : Fin (G + 1) → ℝ, ∀ j, τ (σ j) = ρ' j := ⟨fun j => ρ' (σ.symm j), fun j => by simp⟩
  have hτx : ∀ x, τ x = ρ (σ.symm x) := fun x => (inv_rad σ hτ x).symm
  have hτx' : ∀ x, τ' x = ρ' (σ.symm x) := fun x => (inv_rad σ hτ' x).symm
  have : Fact (∀ j, 0 < τ j) := ⟨fun x => by rw [hτx]; exact (Fact.out : ∀ j, 0 < ρ j) _⟩
  have : Fact (∀ j, 0 < τ' j) := ⟨fun x => by rw [hτx']; exact (Fact.out : ∀ j, 0 < ρ' j) _⟩
  have hval : ∀ x : ℝ, (x = r ∨ x = r') → ∃ c : C', ‖c‖ = x := by
    rintro x (rfl | rfl)
    exacts [har, har']
  have key := h0 C' G n m (renameDerivation σ d) κ τ τ'
    (fun j => by
      rw [hτx, hτx']
      refine hoff _ fun heq => Fin.succ_ne_zero j (hσi _ heq))
    (by rw [hτx, hτx', hσ0]; exact hi) (by rw [hτx]; exact hval _ (hρ _)) (by rw [hτx']; exact hval _ (hρ' _))
    (renameData σ ρ τ hτ Z) (renameData σ ρ' τ' hτ' Z')
    (renameData_Dκ σ ρ τ hτ Z d κ hZD) (renameData_Dκ σ ρ' τ' hτ' Z' d κ hZ'D)
    (fun l j => by rw [renameData_e, renameData_e, he])
    (fun j l => by rw [renameData_operatorColumn, renameData_operatorColumn, hU]) hε
    _ _ (tr_stable σ ρ τ hτ Z hst) _ _ (tr_stable σ ρ' τ' hτ' Z' hst') k (renameEquiv C' σ q)
    (renameEquiv_mem_tateAlgebra σ hτ hq) (renameEquiv_mem_tateAlgebra σ hτ' hq')
    ((norm_sub_charpoly_coeff_rename σ ρ τ hτ ⟨q, hq⟩ A k).trans_le hqc)
  exact (norm_sub_charpoly_coeff_rename σ ρ' τ' hτ' ⟨q, hq'⟩ A' k).symm.trans_le key

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
