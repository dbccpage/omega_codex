import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.SesquilinearBaseChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.InversionEquivariant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.InversionEulerOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.BoundaryMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.GaloisSpanningFamily

namespace AbsoluteGrothendieck.W71.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
  AbsoluteGrothendieck.W71.Sn MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def higherOrderIdeal (h k : ℕ) : Ideal (padicComplexPowerSeries p h) where
  carrier := {f | mvSeriesVanishesToOrder k f}
  add_mem' := fun ha hb => mvSeriesVanishesToOrder_add k _ _ ha hb
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := fun c f hf => mvSeriesVanishesToOrder_mul_left k c f hf

theorem sub_C_mul_mem_higherOrderIdeal_iff {h k : ℕ} (f g : padicComplexPowerSeries p h) (c : ℂ_[p]) :
    f - C c * g ∈ higherOrderIdeal h k ↔ ∀ I, multiIndexTotalDegree I ≤ k → coeff I f = c * coeff I g := by
  refine forall_congr' fun I => forall_congr' fun _ => ?_
  rw [map_sub, coeff_C_mul, sub_eq_zero]

theorem inversion_mem_higherOrderIdeal {h k : ℕ} : ∀ x ∈ higherOrderIdeal (p := p) h k, inversionRingHom x ∈ higherOrderIdeal h k := fun x hx => by
  rw [inversionHom_apply_eq_invA]
  exact invA_preserves_vanishing k x hx

theorem actV_eq_map_mulVec {h R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p)
    (v : Fin R → padicComplexPowerSeries p h) : semilinearVectorAction₂ p act U σ v =
      (U σ).map (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) *ᵥ (powerSeriesActionRingHom act σ ∘ v) := by
  unfold semilinearVectorAction₂ cocycleOverPadicComplex
  rw [rankOneBaseCp_iota_eq]
  congr 1
  exact funext fun r => action_eq_powerSeriesActionRingHom act σ _

theorem chi_inertia_ne_zero (σ : padicInertiaSubgroup p) : chi p (σ : padicAbsGaloisGroup p) ≠ 0 :=
  ((Units.isUnit _).map (GaussFieldAbelConverse.zc p)).ne_zero

theorem horizontal_of_equivariant_form (hJ : ThetaEigenvalueOnJets p) (hFJ : EulerEigenvalueOnFunctionJets p) (hp : 3 ≤ p) {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hB : Bare p d e R act c up U T)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (φ : Fin R → padicComplexPowerSeries p (d + 1 + e)) (B : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (hφ : ∀ σ ∈ H, φ ᵥ* (U σ).map (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) = powerSeriesActionRingHom act σ ∘ φ)
    (hE : ∀ σ ∈ H, ∀ a b a' b' : Fin R → padicComplexPowerSeries p (d + 1 + e),
      (inversionRingHom ∘ semilinearVectorAction₂ p act U σ (koszulVector₂ φ a' b')) ⬝ᵥ (B *ᵥ semilinearVectorAction₂ p act U σ (koszulVector₂ φ a b)) =
        C (chi p (σ : padicAbsGaloisGroup p)) * powerSeriesActionRingHom act σ ((inversionRingHom ∘ koszulVector₂ φ a' b') ⬝ᵥ (B *ᵥ koszulVector₂ φ a b)))
    (r0 : Fin R) (hr0 : φ r0 ≠ 0) (v v' : Fin R → padicComplexPowerSeries p (d + 1 + e)) (hv : φ ⬝ᵥ v = 0) (hv' : φ ⬝ᵥ v' = 0) :
    (inversionRingHom ∘ v') ⬝ᵥ ((B.map (senDerivation₂ p d e c t) + B - B * T - (T.map inversionRingHom)ᵀ * B) *ᵥ v) = 0 := by
  classical
  have hιE : ∀ a, senDerivation₂ p d e c t (inversionRingHom a) = inversionRingHom (senDerivation₂ p d e c t a) := fun a => by
    rw [inversionHom_apply_eq_invA, inversionHom_apply_eq_invA, eulerOperator_comm_invA hB.1 hL]
  have hιC : ∀ x : ℂ_[p], inversionRingHom (C x : padicComplexPowerSeries p (d + 1 + e)) = C x := fun x => by rw [inversionHom_apply_eq_invA, invA_C]
  refine bilinear_cycles_eq_zero_of_koszulVector _ φ (inversionRingHom ∘ φ) r0 hr0 (fun h0 => hr0 (inversionHom_injective (h0.trans (map_zero _).symm)))
    (fun a b a' b' => ?_) v (inversionRingHom ∘ v') hv (by rw [← ringHom_map_dotProduct_comp, hv', map_zero])
  ext1 I
  set k := multiIndexTotalDegree I
  suffices hmem : koszulVector₂ (inversionRingHom ∘ φ) a' b' ⬝ᵥ ((B.map (senDerivation₂ p d e c t) + B - B * T - (T.map inversionRingHom)ᵀ * B) *ᵥ
      koszulVector₂ φ a b) ∈ higherOrderIdeal (d + 1 + e) k from (hmem I le_rfl).trans (map_zero _).symm
  obtain ⟨Hz, Nk, M, w, hHz, -, heig, -, hsp⟩ := AbsoluteGrothendieck.W71.Js.galois_exists_pure_weight_family_spanning_jets hp hB k
  have hSp : spansModIdeal (higherOrderIdeal (d + 1 + e) k) M := fun x => by
    obtain ⟨μ, hμ⟩ := hsp x
    exact ⟨fun l => C (μ l), hμ⟩
  refine bilinear_koszulVector_mem_of_span hSp (spansModIdeal_involution hSp inversionRingHom (fun x => by rw [inversionHom_apply_eq_invA, inversionHom_apply_eq_invA, invA_invA]) inversion_mem_higherOrderIdeal)
    _ _ _ (fun l1 l2 l3 l4 => ?_) a b a' b'
  have hHo : IsOpen ((H ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter hHz
  have hW : ∀ l l', ∀ σ ∈ H ⊓ Hz, ∀ r, semilinearVectorAction₂ p act U σ (koszulVector₂ φ (M l) (M l')) r -
      C (chi p (σ : padicAbsGaloisGroup p) ^ (w l + w l')) * koszulVector₂ φ (M l) (M l') r ∈ higherOrderIdeal (d + 1 + e) k := by
    intro l l' σ hσ r
    rw [actV_eq_map_mulVec, koszulVector_equivariant _ _ _ (hφ σ hσ.1), ← actV_eq_map_mulVec, ← actV_eq_map_mulVec, pow_add, map_mul]
    exact koszulVector_congr_mod_ideal φ (heig σ hσ.2 l) (heig σ hσ.2 l') r
  have hΘ : ∀ l l' r, (senDerivation₂ p d e c t ∘ koszulVector₂ φ (M l) (M l') + T *ᵥ koszulVector₂ φ (M l) (M l')) r -
      C (((w l + w l' : ℕ) : ℤ) : ℂ_[p]) * koszulVector₂ φ (M l) (M l') r ∈ higherOrderIdeal (d + 1 + e) k := by
    intro l l' r
    rw [sub_C_mul_mem_higherOrderIdeal_iff]
    refine hJ hp d e R act c up U T hB (H ⊓ Hz) _ _ k hHo (fun σ hσ r => ?_) t u hL r
    rw [zpow_natCast]
    exact (sub_C_mul_mem_higherOrderIdeal_iff _ _ _).1 (hW l l' σ hσ r)
  rw [← map_koszulVector, ← derivation_defect_eq_dotProduct_mulVec _ (eulerOperator_add₃ c t) (eulerOperator_mul₃ c t) inversionRingHom hιE]
  set W := koszulVector₂ φ (M l1) (M l2) with hWd
  set W' := koszulVector₂ φ (M l3) (M l4) with hWd'
  set f := (inversionRingHom ∘ W') ⬝ᵥ (B *ᵥ W) with hf
  have hrefl : ∀ (x : Fin R → padicComplexPowerSeries p (d + 1 + e)) r, x r - 1 * x r ∈ higherOrderIdeal (d + 1 + e) k := fun x r => by
    rw [one_mul, sub_self]; exact Ideal.zero_mem _
  have h1 := b_cong inversionRingHom inversion_mem_higherOrderIdeal B (map_one _) (hΘ l1 l2) (hrefl W')
  have h2 := b_cong inversionRingHom inversion_mem_higherOrderIdeal B (hιC _) (hrefl W) (hΘ l3 l4)
  have h3 : senDerivation₂ p d e c t f - C ((((w l1 + w l2 + (w l3 + w l4) : ℕ) : ℤ) - 1 : ℤ) : ℂ_[p]) * f ∈
      higherOrderIdeal (d + 1 + e) k := by
    rw [sub_C_mul_mem_higherOrderIdeal_iff]
    refine hFJ hp d e act c up hB.1 (H ⊓ Hz) f _ k hHo (fun σ hσ I' hI' => ?_) t u hL
    have h4 := b_cong inversionRingHom inversion_mem_higherOrderIdeal B (hιC _) (hW l1 l2 σ hσ) (hW l3 l4 σ hσ)
    rw [hE σ hσ.1, ← map_mul, ← pow_add, sub_C_mul_mem_higherOrderIdeal_iff] at h4
    have h5 := h4 I' hI'
    rw [coeff_C_mul] at h5
    rw [action_eq_powerSeriesActionRingHom, zpow_sub₀ (chi_inertia_ne_zero σ), zpow_natCast, zpow_one, div_mul_eq_mul_div,
      eq_div_iff (chi_inertia_ne_zero σ), mul_comm]
    exact h5
  convert Ideal.sub_mem _ (Ideal.sub_mem _ h3 h1) h2 using 1
  push_cast
  simp only [map_add, map_sub, map_one]
  ring

end
end AbsoluteGrothendieck.W71.Du
