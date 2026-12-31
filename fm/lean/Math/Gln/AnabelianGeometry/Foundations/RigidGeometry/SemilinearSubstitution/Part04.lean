import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.PointwiseReading
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
section U5Ul0
variable {l : ℕ} [Fact l.Prime]

theorem iterate_frobeniusTwistMap_id_two (m : ℕ) (c : ℂ_[l]) : (RingHomPrimePowerMap (RingHom.id ℂ_[l]) 2)^[m] c = c ^ l ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, RingHomPrimePowerMap, RingHom.id_apply, ← pow_mul, ← pow_add]
    congr 2 <;> ring

theorem frobeniusTwistMap_frobeniusTwistMap_symm (σ : Au l) (m : ℕ) (c : ℂ_[l]) :
    RingHomPrimePowerMap (σ : ℂ_[l] ≃+* ℂ_[l]).toRingHom m (RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m c) = c ^ l ^ (2 * m) := by
  simp only [RingHomPrimePowerMap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_pow, RingEquiv.apply_symm_apply]
  rw [← pow_mul, ← pow_add]; congr 2 <;> ring

end U5Ul0
section U5Ul
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem at_sub_pow_smul_mem_small (hN1 : N1) (hG1 : G1) (E : El P b a ε) (σ : Au l) (hσ : Iso σ) (m : ℕ)
    (gE : E.C.toCe.Z l →+ E.C.toCe.Z l) (hL : E.C.LiftsCoefficientMap E.C (RingHomPrimePowerMap (σ : ℂ_[l] ≃+* ℂ_[l]).toRingHom m) ρ gE)
    (h4 : E.C.LiftsCoefficientMap E.C (RingHomPrimePowerMap (RingHom.id ℂ_[l]) 2) ρ (((ε : ℤ) * l) • AddMonoidHom.id (E.C.toCe.Z l)))
    (y' y : E.C.toCe.Z l) (n : ℕ) {ι : Type} (F : Finset ι) (mm : ι → ℤ) (D' D : ι → Pt E.la.1)
    (hD' : ∀ q ∈ F, D' q ∈ NearOriginSubgroup E.la.1 1) (hD : ∀ q ∈ F, D q ∈ NearOriginSubgroup E.la.1 1)
    {δ1 δ2 η : ℝ} (hδ10 : 0 ≤ δ1) (hδ11 : δ1 < 1) (hδ20 : 0 ≤ δ2) (hδ21 : δ2 < 1) (hη0 : 0 ≤ η)
    (hR' : E.γ (E.C.toCe.at y' n) - ∑ q ∈ F, mm q • D' q ∈ NearOriginSubgroup E.la.1 δ2)
    (hR : E.γ (E.C.toCe.at y n) - ∑ q ∈ F, mm q • D q ∈ NearOriginSubgroup E.la.1 δ1)
    (hq : ∀ q ∈ F, ‖tc (D' q) - RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m (tc (D q))‖ ≤ η) :
    E.C.toCe.at (gE y') n - E.C.toCe.at ((((ε : ℤ) * l) ^ m) • y) n ∈
      E.C.toCe.G (max (max ρ δ2) (max (max ρ δ1) η)) := by
  have hρl : (l : ℝ)⁻¹ ≤ ρ := P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast (Fact.out : l.Prime).pos)) hρl
  have hiσ := norm_apply_of_isometry σ hσ
  obtain ⟨ht', hA'⟩ := sub_sum_pointClass_param_mem hG1 E y' n F mm D' hD' hδ20 hδ21.le hR'
  obtain ⟨ht, hA⟩ := sub_sum_pointClass_param_mem hG1 E y n F mm D hD hδ10 hδ11.le hR
  have hct := isNormContracting_frobeniusTwistMap (σ : ℂ_[l] ≃+* ℂ_[l]).toRingHom hiσ m
  have hB' := map_sub_sum_cl_pt_mem_G_max E.C hN1 hρ0 hρ1 (nh_frobeniusTwistMap _ hiσ m hρl) hct gE hL y' n F mm (fun _ => 0)
    (fun q => tc (D' q)) (fun q => RingHomPrimePowerMap (σ : ℂ_[l] ≃+* ℂ_[l]).toRingHom m (tc (D' q))) ht'
    (fun q hq => lt_of_le_of_lt (hct.2.1 _ (ht' q hq).le) (ht' q hq))
    (fun q hq => by rw [sub_self, norm_zero]; exact hρ0.le) hδ20 hδ21 hA'
  have hB := iterate_sub_sum_pointClass_mem E.C hN1 hρ0 hρ1 (nh_frobeniusTwistMap (RingHom.id ℂ_[l]) (fun _ => rfl) 2 hρl)
    (isNormContracting_frobeniusTwistMap (RingHom.id ℂ_[l]) (fun _ => rfl) 2) _ h4 n F mm (fun _ => 0) (fun q => tc (D q)) ht hδ10 hδ11 m y hA
  rw [iterate_zsmul_id_apply] at hB
  simp only [iterate_frobeniusTwistMap_id_two] at hB
  have hC : ∑ q ∈ F, mm q • (E.C.toCe.cl (E.C.pt 0 (RingHomPrimePowerMap (σ : ℂ_[l] ≃+* ℂ_[l]).toRingHom m (tc (D' q)))) -
      E.C.toCe.cl (E.C.pt 0 (tc (D q) ^ l ^ (2 * m)))) ∈ E.C.toCe.G η := by
    refine sum_mem fun q hqF => zsmul_mem ?_ _
    have hT := isNormContracting_frobeniusTwistMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom (norm_symm_apply_of_isometry σ hσ) m
    have hTn : ‖RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m (tc (D q))‖ < 1 :=
      lt_of_le_of_lt (hT.2.1 _ (ht q hqF).le) (ht q hqF)
    rw [← frobeniusTwistMap_frobeniusTwistMap_symm σ m]
    refine pointClass_sub_mem_of_norm_sub_le hN1 E.toSv 0 (lt_of_le_of_lt (hct.2.1 _ (ht' q hqF).le) (ht' q hqF))
      (lt_of_le_of_lt (hct.2.1 _ hTn.le) hTn) ?_
    exact (norm_frobeniusTwistMap_sub_le _ hiσ m (ht' q hqF).le hTn.le).trans (hq q hqF)
  have key : E.C.toCe.at (gE y') n - E.C.toCe.at ((((ε : ℤ) * l) ^ m) • y) n =
      (E.C.toCe.at (gE y') n - ∑ q ∈ F, mm q • E.C.toCe.cl (E.C.pt ((fun _ => (0 : Fin 1)) q)
        (RingHomPrimePowerMap (σ : ℂ_[l] ≃+* ℂ_[l]).toRingHom m (tc (D' q))))) +
      ∑ q ∈ F, mm q • (E.C.toCe.cl (E.C.pt 0 (RingHomPrimePowerMap (σ : ℂ_[l] ≃+* ℂ_[l]).toRingHom m (tc (D' q)))) -
        E.C.toCe.cl (E.C.pt 0 (tc (D q) ^ l ^ (2 * m)))) -
      (E.C.toCe.at ((((ε : ℤ) * l) ^ m) • y) n - ∑ q ∈ F, mm q • E.C.toCe.cl (E.C.pt ((fun _ => (0 : Fin 1)) q)
        (tc (D q) ^ l ^ (2 * m)))) := by
    simp only [smul_sub, Finset.sum_sub_distrib]; abel
  rw [key]
  refine sub_mem (add_mem (classFiltration_mono₂ E.C.toCe (le_max_left _ _) hB') (classFiltration_mono₂ E.C.toCe ?_ hC))
    (classFiltration_mono₂ E.C.toCe (le_max_of_le_right (le_max_left _ _)) hB)
  exact le_max_of_le_right (le_max_right _ _)

end U5Ul
end PadicSections.G.LocalCurveModels
