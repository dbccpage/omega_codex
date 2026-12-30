import Gln.AnabelianGeometry.PadicSection.Covers.Statements
import Gln.AnabelianGeometry.PadicSection.Covers.Basic
import Gln.AnabelianGeometry.PadicSection.Covers.Procyclic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {B Z : X.Cover} {v z : ValuationSubring X.Ω}
  {Q : Type} [Group Q]

theorem exists_isRational (hZ : X.IsEtale Z) (hz : IsPlace X.k z) :
    ∃ W, Z ≤ W ∧ X.IsEtale W ∧ X.IsRational W z := by
  have := hZ.finite
  obtain ⟨K, hK, hf, -, hr, -⟩ := exists_residue_cover Z hz
  exact ⟨_, le_sup_left, hZ.sup ⟨hf, hK.trans X.geometric_le_universalCover⟩, hr⟩

theorem apply_conj_of_isGalois [IsGalois X.F Z] {ρ : geometricGroup X B →* Q}
    (h : ∀ σ, σ.1 ∈ Z.fixingSubgroup → ρ σ = 1) {δ : B.fixingSubgroup} (hδ : δ.1 ∈ Z.fixingSubgroup)
    (σ : geometricGroup X B) : ρ (conj δ σ) = ρ σ := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  refine h _ ?_
  simpa only [Subgroup.coe_mul, coe_conj, Subgroup.coe_inv, mul_assoc] using
    mul_mem hδ ((normal_fixingSubgroup Z).conj_mem _ (inv_mem hδ) σ.1)

theorem apply_conj_inv {ρ : geometricGroup X B →* Q} {δ : B.fixingSubgroup}
    (h : ∀ σ, ρ (conj δ σ) = ρ σ) (σ : geometricGroup X B) : ρ (conj δ⁻¹ σ) = ρ σ := by
  rw [← h, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

def descentGroup (ρ : geometricGroup X B →* Q) (D : Subgroup X.Galois) : Subgroup X.Galois where
  carrier := {τ | ∃ (δ : B.fixingSubgroup) (κ : geometricGroup X B), δ.1 ∈ D ∧
    (∀ σ, ρ (conj δ σ) = ρ σ) ∧ ρ κ = 1 ∧ δ.1 * κ.1 = τ}
  one_mem' := ⟨1, 1, one_mem _, by simp, map_one _, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨δ, κ, hD, hδ, hκ, rfl⟩ ⟨ε, μ, hD', hε, hμ, rfl⟩
    refine ⟨δ * ε, conj ε⁻¹ κ * μ, mul_mem hD hD', by simp [hδ, hε], ?_, ?_⟩
    · rw [map_mul, apply_conj_inv hε, hκ, hμ, one_mul]
    · simp only [Subgroup.coe_mul, coe_conj, Subgroup.coe_inv]
      group
  inv_mem' := by
    rintro _ ⟨δ, κ, hD, hδ, hκ, rfl⟩
    refine ⟨δ⁻¹, conj δ κ⁻¹, inv_mem hD, apply_conj_inv hδ, by simp [hδ, hκ], ?_⟩
    simp only [coe_conj, Subgroup.coe_inv]
    group

theorem exists_descent {ρ : geometricGroup X B →* Q} (hρ : IsUnramified v ρ) (hZ : X.IsEtale Z)
    (hB : B ≤ Z) (hz : IsPlace X.k z) : ∃ Y, IsCoverOf ρ Y ∧
      Y.fixingSubgroup = descentGroup ρ (Z.fixingSubgroup ⊓ MulAction.stabilizer X.Galois z) := by
  obtain ⟨Z₀, hZ₀, hk⟩ := hρ.etale
  obtain ⟨N, hle, hN, _⟩ := (hZ₀.sup hZ).exists_isGalois
  obtain ⟨W, hNW, hW, hr⟩ := exists_isRational hN hz
  have hk' (σ) (h : σ.1 ∈ N.fixingSubgroup) : ρ σ = 1 :=
    hk σ (le_iff_fixingSubgroup_le.1 (le_sup_left.trans hle) h)
  have toN := le_iff_fixingSubgroup_le.1 hNW
  have toZ := toN.trans (le_iff_fixingSubgroup_le.1 (le_sup_right.trans hle))
  have toB := toZ.trans (le_iff_fixingSubgroup_le.1 hB)
  obtain ⟨Y, hY, e⟩ := exists_isEtale_fixingSubgroup_eq hW
    (S := descentGroup ρ (Z.fixingSubgroup ⊓ MulAction.stabilizer X.Galois z)) fun τ hτ => by
      obtain ⟨δ, hδ, hδz, hc⟩ := isGaloisFixed_iff.1 hr.isGaloisFixed τ hτ
      have hκ := mul_mem (inv_mem hδ) hτ
      exact ⟨⟨δ, toB hδ⟩, ⟨δ⁻¹ * τ, mem_geometricGroup.2 ⟨toB hκ, mem_fixingSubgroup_geometric.2
        fun a ha => (AlgEquiv.symm_apply_eq δ).2 (hc a ha).symm⟩⟩, ⟨toZ hδ, hδz⟩,
        apply_conj_of_isGalois hk' (toN hδ), hk' _ (toN hκ), mul_inv_cancel_left _ _⟩
  refine ⟨Y, ⟨hY, le_iff_fixingSubgroup_le.2 (e.trans_le ?_), fun σ => ?_⟩, e⟩
  · rintro _ ⟨δ, κ, -, -, -, rfl⟩
    exact mul_mem δ.2 (mem_geometricGroup.1 κ.2).1
  rw [e]
  refine ⟨?_, fun h => ⟨1, σ, one_mem _, by simp, h, one_mul _⟩⟩
  rintro ⟨δ, κ, hD, -, hκ, h⟩
  rw [eq_mul_inv_of_mul_eq h] at hD
  simpa [hκ] using hk (σ * κ⁻¹) (le_universalCover_iff.1 hZ₀.le z _ hz
    ((inertial_iff hz).2 ⟨hD.2, (mem_geometricGroup.1 (σ * κ⁻¹).2).2⟩))

theorem descent (inertia : InertiaStep) (hB : IsSmoothAt X v B) (hz : IsPlace X.k z)
    (hZ : X.IsEtale Z) : ∃ d : ℕ,
      ∀ (Q : Type) [Group Q] (ρ : geometricGroup X B →* Q) (N : ℕ), IsUnramified v ρ → 0 < N →
        (∀ δ : B.fixingSubgroup, δ.1 ∈ Z.fixingSubgroup → ∀ σ, ρ (conj (δ ^ N) σ) = ρ σ) →
        ∃ Y, IsCoverOf ρ Y ∧ Z ⊓ X.geometric ≤ Y ∧ X.IsRational Y z ∧
          (∀ σ ∈ geometricGroup X B, ∀ f ∈ Y, σ f ∈ Y) ∧
          Module.finrank X.F ↥(Y ⊓ X.geometric) ≤ N * d ∧
          ∀ σ ∈ Y.fixingSubgroup, (∀ a ∈ v, IsAlgebraic X.k a → σ a - a ∈ v.nonunits) →
            ∀ f ∈ Y ⊔ X.geometric, f ∈ v → σ f - f ∈ v.nonunits := by
  obtain ⟨Z₁, hZ₁, hI⟩ := inertia p X v z B hB hz
  obtain ⟨_, Φ, hB⟩ := hB
  obtain ⟨W, hle, hW, hr⟩ := exists_isRational (hB.isEtale.sup (hZ.sup hZ₁)) hz
  rw [sup_le_iff, sup_le_iff] at hle
  have toB := le_iff_fixingSubgroup_le.1 hle.1
  have toZ := le_iff_fixingSubgroup_le.1 hle.2.1
  have toZ₁ := le_iff_fixingSubgroup_le.1 hle.2.2
  refine ⟨Module.finrank X.F W, fun Q _ ρ N hρ hN hpow => ?_⟩
  obtain ⟨Y, hY, e⟩ := exists_descent hρ hW hle.1 hz
  have const (κ : geometricGroup X B) := mem_fixingSubgroup_geometric.1 (mem_geometricGroup.1 κ.2).2
  have mem (δ : B.fixingSubgroup) (hD : δ.1 ∈ W.fixingSubgroup ⊓ MulAction.stabilizer X.Galois z)
      (h : ∀ σ, ρ (conj δ σ) = ρ σ) : δ.1 ∈ Y.fixingSubgroup :=
    e.ge ⟨δ, 1, hD, h, map_one _, mul_one _⟩
  refine ⟨Y, hY, inf_geometric_le_iff.2 fun a ha hk => mem_iff_forall_fixed.2 fun τ hτ => ?_,
    isRational_iff_isGaloisFixed.2 ⟨hz, isGaloisFixed_iff.2 fun τ hτ => ?_⟩,
    fun σ hσ f hf => mem_iff_forall_fixed.2 fun τ hτ => ?_, ?_, fun τ hτ hc f hf hv => ?_⟩
  · obtain ⟨δ, κ, hD, -, -, rfl⟩ := e.le hτ
    rw [AlgEquiv.mul_apply, const κ a hk, mem_iff_forall_fixed.1 ha _ (toZ hD.1)]
  · obtain ⟨δ, κ, hD, hδ, -, rfl⟩ := e.le hτ
    exact ⟨δ, mem δ hD hδ, hD.2, fun a ha => by rw [AlgEquiv.mul_apply, const κ a ha]⟩
  · obtain ⟨δ, κ, hD, hδ, hκ, rfl⟩ := e.le hτ
    refine (AlgEquiv.symm_apply_eq σ).1 (mem_iff_forall_fixed.1 hf (σ⁻¹ * (δ.1 * κ.1) * σ)
      (e.ge ⟨δ, conj δ⁻¹ ⟨σ, hσ⟩⁻¹ * κ * ⟨σ, hσ⟩, hD, hδ, ?_, ?_⟩))
    · rw [map_mul, map_mul, apply_conj_inv hδ, hκ, mul_one, map_inv, inv_mul_cancel]
    · simp only [Subgroup.coe_mul, coe_conj, Subgroup.coe_inv]
      group
  · have := hW.finite
    have := (hY.isEtale.of_le (inf_le_left (b := X.geometric))).finite
    have same {δ τ : X.Galois} (h : X.restrictConstants δ = X.restrictConstants τ)
        (hδ : δ ∈ Y.fixingSubgroup) : τ ∈ (Y ⊓ X.geometric).fixingSubgroup :=
      mem_fixingSubgroup_inf_geometric.2 fun a ha hk =>
        (restrictConstants_eq_iff.1 h a hk).symm.trans (mem_iff_forall_fixed.1 ha δ hδ)
    have key : (Y ⊓ X.geometric).fixingSubgroup.relIndex W.fixingSubgroup ∣ N := by
      refine relIndex_dvd_of_inertia_le Φ.isTypeTwo.isPadic W.fixingSubgroup_isClosed
        (IntermediateField.fixingSubgroup_isOpen _) (fun τ hτ h => ?_) fun τ hτ => ?_ <;>
        obtain ⟨δ, hδ, hδz, hc⟩ := isGaloisFixed_iff.1 hr.isGaloisFixed τ hτ
      · exact same (restrictConstants_eq_iff.2 hc) (mem ⟨δ, toB hδ⟩ ⟨hδ, hδz⟩
          (hI Q ρ _ hρ (toZ₁ hδ) hδz fun a ha hk => hc a hk ▸ h a ha hk).1)
      · exact same (δ := δ ^ N) (by rw [map_pow, map_pow, restrictConstants_eq_iff.2 hc])
          (mem (⟨δ, toB hδ⟩ ^ N) (pow_mem (Subgroup.mem_inf.2 ⟨hδ, hδz⟩) N) (hpow _ (toZ hδ)))
    refine Nat.le_of_dvd (Nat.mul_pos hN Module.finrank_pos) (.trans ?_ (mul_dvd_mul_right key _))
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.finrank_eq_fixingSubgroup_index, ← Subgroup.inf_relIndex_right,
      Subgroup.relIndex_mul_index inf_le_right]
    exact Subgroup.index_dvd_of_le inf_le_left
  · obtain ⟨δ, κ, hD, -, hκ, rfl⟩ := e.le hτ
    rw [AlgEquiv.mul_apply, hY.mem_sup_iff.1 hf κ hκ]
    refine (hI Q ρ δ hρ (toZ₁ hD.1) hD.2 fun a ha hk => ?_).2 f hv (hY.mem_sup_iff.1 hf)
    simpa only [AlgEquiv.mul_apply, const κ a hk] using hc a ha hk

end MainClauses.AnabelianReciprocity.PadicSection.Covers
