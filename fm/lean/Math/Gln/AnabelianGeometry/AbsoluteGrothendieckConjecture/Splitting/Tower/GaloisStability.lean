import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.Floors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.ExtensionByZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.CommonKernel

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ : H0 →* MulAut F}

theorem tw_phi_conj {W : Subgroup F} {φ : W → ℂ_[p]} (hm : ∀ a b : W, φ (a * b) = φ a + φ b) (a b : W) :
    φ (a * b * a⁻¹) = φ b := by
  have h1 : φ 1 = 0 := by
    have := hm 1 1
    simp only [mul_one] at this
    linear_combination -this
  have h2 := hm a a⁻¹
  rw [mul_inv_cancel, h1] at h2
  rw [hm, hm]
  linear_combination -h2

theorem conj_mem_weight_one_homs [CompactSpace F] (hG : GalHypS p H0 F ρ) {W : Subgroup F} (hW : IsOpen (W : Set F)) {v : F}
    (hv : ∀ y, v * y * v⁻¹ ∈ W ↔ y ∈ W) {φ : W → ℂ_[p]} (hφ : φ ∈ HomsOfWeight₂ p ρ W 1) :
    (fun u : W => φ ⟨v * u * v⁻¹, (hv u).2 u.2⟩) ∈ HomsOfWeight₂ p ρ W 1 := by
  obtain ⟨H, ho, hH0, ⟨hc, hm⟩, he⟩ := hφ
  obtain ⟨K, hKo, -, hK⟩ := SenOperatorOnFunctions.OrderOneCase.tgt_grp p ρ hG.2.2.2.2.1 hG.2.1 W hW
  refine ⟨H ⊓ K, by rw [Subgroup.coe_inf]; exact ho.inter hKo, inf_le_left.trans hH0,
    ⟨hc.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _),
      fun a b => ?_⟩, fun σ hσ u hu => ?_⟩
  · show φ _ = φ _ + φ _
    rw [← hm]
    congr 1
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    group
  · have hac : SenOperatorOnFunctions.ac p ρ (σ : padicInertiaSubgroup p) v = ρ σ v := by simp [SenOperatorOnFunctions.ac]
    have hz : v * (ρ σ v)⁻¹ ∈ W := by
      have := W.inv_mem (hK σ hσ.2 v)
      rw [hac] at this
      simpa using this
    have hx : ρ σ (v * u * v⁻¹) ∈ W := by
      have e : ρ σ (v * u * v⁻¹) = (v * (ρ σ v)⁻¹)⁻¹ * (v * ρ σ u * v⁻¹) * (v * (ρ σ v)⁻¹) := by
        simp only [map_mul, map_inv]
        group
      rw [e]
      exact W.mul_mem (W.mul_mem (W.inv_mem hz) ((hv _).2 hu)) hz
    have h1 := he σ hσ.1 ⟨v * u * v⁻¹, (hv u).2 u.2⟩ hx
    have e2 : (⟨v * ρ σ u * v⁻¹, (hv _).2 hu⟩ : W) =
        ⟨v * (ρ σ v)⁻¹, hz⟩ * ⟨ρ σ (v * u * v⁻¹), hx⟩ * (⟨v * (ρ σ v)⁻¹, hz⟩ : W)⁻¹ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      group
    show φ ⟨v * ρ σ u * v⁻¹, _⟩ = _
    rw [e2, tw_phi_conj hm]
    exact h1

theorem galois_mem_weight_one_homs (hA : isJointlyContinuousAction p H0 F ρ) {W : Subgroup F} (σ : H0) (hσ : ∀ y, ρ σ y ∈ W ↔ y ∈ W) {φ : W → ℂ_[p]}
    (hφ : φ ∈ HomsOfWeight₂ p ρ W 1) :
    (fun u : W => ((σ : padicInertiaSubgroup p)⁻¹) • φ ⟨ρ σ u, (hσ u).2 u.2⟩) ∈ HomsOfWeight₂ p ρ W 1 := by
  obtain ⟨H, ho, hH0, ⟨hc, hm⟩, he⟩ := hφ
  let H' : Subgroup (padicInertiaSubgroup p) := H.comap (MulAut.conj (σ : padicInertiaSubgroup p)).toMonoidHom
  have hmem : ∀ τ : padicInertiaSubgroup p, τ ∈ H' ↔ (σ : padicInertiaSubgroup p) * τ * (σ : padicInertiaSubgroup p)⁻¹ ∈ H := fun τ => Iff.rfl
  have ho' : IsOpen (H' : Set (padicInertiaSubgroup p)) :=
    ho.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hle : H' ≤ H0 := by
    intro τ hτ
    have h1 := hH0 ((hmem τ).1 hτ)
    have e : τ = (σ : padicInertiaSubgroup p)⁻¹ * ((σ : padicInertiaSubgroup p) * τ * (σ : padicInertiaSubgroup p)⁻¹) * (σ : padicInertiaSubgroup p) := by group
    rw [e]
    exact H0.mul_mem (H0.mul_mem (H0.inv_mem σ.2) h1) σ.2
  have hsc : Continuous fun x : ℂ_[p] => ((σ : padicInertiaSubgroup p)⁻¹) • x :=
    galoisExtendCompletion_continuous (((σ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)
  refine ⟨H', ho', hle, ⟨hsc.comp (hc.comp (((hA.comp (Continuous.prodMk_right σ)).comp continuous_subtype_val).subtype_mk _)),
    fun a b => ?_⟩, fun τ hτ u hu => ?_⟩
  · show _ • φ _ = _ • φ _ + _ • φ _
    rw [← SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_smul_add, ← hm]
    congr 2
    apply Subtype.ext
    simp only [Subgroup.coe_mul, map_mul]
  · let τ' : H0 := σ * τ * σ⁻¹
    have hτ' : (τ' : padicInertiaSubgroup p) ∈ H := by
      have := (hmem τ).1 hτ
      simpa [τ'] using this
    have hρ : ρ σ (ρ τ u) = ρ τ' (ρ σ u) := by
      simp [τ', map_mul, MulAut.mul_apply]
    have hin : ρ τ' (ρ σ (u : F)) ∈ W := by rw [← hρ]; exact (hσ _).2 hu
    have h1 := he τ' hτ' ⟨ρ σ u, (hσ u).2 u.2⟩ hin
    have hchi : inertiaCyclotomicChar p (τ' : padicInertiaSubgroup p) = inertiaCyclotomicChar p (τ : padicInertiaSubgroup p) := by
      simp only [τ', Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      rw [mul_right_comm, mul_inv_cancel, one_mul]
    show ((σ : padicInertiaSubgroup p)⁻¹) • φ ⟨ρ σ (ρ τ u), _⟩ = _ * ((τ : padicInertiaSubgroup p) • (((σ : padicInertiaSubgroup p)⁻¹) • φ ⟨ρ σ u, _⟩))
    have e1 : (⟨ρ σ (ρ τ u), (hσ _).2 hu⟩ : W) = ⟨ρ τ' (ρ σ u), hin⟩ := Subtype.ext hρ
    rw [e1, h1, hchi, SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_smul_mul, SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_fix_chi]
    have e3 : ∀ X : ℂ_[p], ((σ : padicInertiaSubgroup p)⁻¹) • ((τ' : padicInertiaSubgroup p) • X) =
        (τ : padicInertiaSubgroup p) • (((σ : padicInertiaSubgroup p)⁻¹) • X) := fun X => by
      calc ((σ : padicInertiaSubgroup p)⁻¹) • ((τ' : padicInertiaSubgroup p) • X) = (((σ : padicInertiaSubgroup p)⁻¹) * (τ' : padicInertiaSubgroup p)) • X :=
            (mul_smul _ _ _).symm
        _ = ((τ : padicInertiaSubgroup p) * ((σ : padicInertiaSubgroup p)⁻¹)) • X := by
            congr 1
            simp only [τ', Subgroup.coe_mul, Subgroup.coe_inv]
            group
        _ = (τ : padicInertiaSubgroup p) • (((σ : padicInertiaSubgroup p)⁻¹) • X) := mul_smul _ _ _
    rw [e3]

variable (hG : GalHypS p H0 F ρ) {W : Subgroup F} (L : SurfaceTowerFloor p ρ W)
include hG

theorem tw_ab_conj [CompactSpace F] (hW : IsOpen (W : Set F)) {v : F} (hv : ∀ y, v * y * v⁻¹ ∈ W ↔ y ∈ W) {y : F} (hy : y ∈ W)
    (h0 : L.ab y = 0) : L.ab (v * y * v⁻¹) = 0 :=
  (floor_map_eq_zero_iff_weight_one_homs_vanish L ((hv y).2 hy)).2 fun φ hφ => (floor_map_eq_zero_iff_weight_one_homs_vanish L hy).1 h0 _ (conj_mem_weight_one_homs hG hW hv hφ)

theorem tw_ab_gal (σ : H0) (hσ : ∀ y, ρ σ y ∈ W ↔ y ∈ W) {y : F} (hy : y ∈ W) (h0 : L.ab y = 0) :
    L.ab (ρ σ y) = 0 := by
  refine (floor_map_eq_zero_iff_weight_one_homs_vanish L ((hσ y).2 hy)).2 fun φ hφ => ?_
  have h1 := (floor_map_eq_zero_iff_weight_one_homs_vanish L hy).1 h0 _ (galois_mem_weight_one_homs hG.2.2.2.2.1 σ hσ hφ)
  calc φ ⟨ρ σ y, (hσ y).2 hy⟩ = (σ : padicInertiaSubgroup p) • (((σ : padicInertiaSubgroup p)⁻¹) • φ ⟨ρ σ y, (hσ y).2 hy⟩) :=
        (SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_smul_inv_smul p _ _).symm
    _ = (σ : padicInertiaSubgroup p) • (0 : ℂ_[p]) := by
        rw [show ((σ : padicInertiaSubgroup p)⁻¹) • φ ⟨ρ σ y, (hσ y).2 hy⟩ = 0 from h1]
    _ = 0 := SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_smul_zero p _

theorem map_mem_nextFloor_of_preserves_kernel (f : F →* F) (hf : ∀ y, f y ∈ W ↔ y ∈ W) (hk : ∀ y ∈ W, L.ab y = 0 → L.ab (f y) = 0) :
    ∀ y ∈ nxt p ρ W, f y ∈ nxt p ρ W := by
  intro y hy
  obtain ⟨hyW, hd⟩ := (mem_nextFloor_iff L y).1 hy
  choose b hb using hd
  obtain ⟨w, hw, hwb⟩ := L.onto b
  have hz : y * (w ^ p)⁻¹ ∈ W := W.mul_mem hyW (W.inv_mem (W.pow_mem hw p))
  have h0 : L.ab (y * (w ^ p)⁻¹) = 0 := by
    rw [tw_ab_mul L hyW (W.inv_mem (W.pow_mem hw p)), tw_ab_inv L (W.pow_mem hw p), tw_ab_pow L hw, hwb]
    funext j; simp [hb j]
  have h1 := hk _ hz h0
  have hw' : f w ∈ W := (hf w).2 hw
  have e : f y = f (y * (w ^ p)⁻¹) * (f w) ^ p := by rw [← map_pow, ← map_mul]; congr 1; group
  refine (mem_nextFloor_iff L _).2 ⟨(hf y).2 hyW, fun j => ?_⟩
  rw [e, tw_ab_mul L ((hf _).2 hz) (W.pow_mem hw' p), h1, zero_add, tw_ab_pow L hw']
  simp only [Pi.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
