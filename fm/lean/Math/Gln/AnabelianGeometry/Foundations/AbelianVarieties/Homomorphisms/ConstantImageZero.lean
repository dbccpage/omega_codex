import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.ImagePointsFixed

noncomputable section

open Classical

namespace PadicSections.G.ReductionFixedConstant

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.PointFieldHomFixed

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem sub_of_le {L : IntermediateField K Ω} {E : IntermediateField k Ω}
    (h : L ≤ E.restrictScalars K) : (L : Set Ω) ⊆ E := fun _ hx => h hx

theorem le_of_sub {L : IntermediateField K Ω} {E : IntermediateField k Ω}
    (h : (L : Set Ω) ⊆ E) : L ≤ E.restrictScalars K := fun _ hx => h hx

theorem bot_sub (E : IntermediateField k Ω) : ((⊥ : IntermediateField K Ω) : Set Ω) ⊆ E := by
  intro x hx
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hx
  rw [IsScalarTower.algebraMap_apply K k Ω]
  exact E.algebraMap_mem _

theorem sub_group {p h h' : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T T' : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') {r : ℕ} (E : Fin r → IntermediateField k Ω)
    (z : Fin r → T.M) :
    0 ∈ H₀ k T T' E z ∧ ∀ u ∈ H₀ k T T' E z, ∀ w ∈ H₀ k T T' E z,
      u + w ∈ H₀ k T T' E z ∧ -u ∈ H₀ k T T' E z := by
  have hm := (PadicSections.G.HomClosureProperties.homClosedUnderOperations_holds p K k Ω hp hU h h' h' T T' T' hT hT' hT').1
  refine ⟨⟨zero_mem_Hom hT', fun i y hy => ?_⟩, fun u hu w hw => ⟨⟨(hm u hu.1 w hw.1).1, ?_⟩,
    ⟨(hm u hu.1 w hw.1).2, ?_⟩⟩⟩
  · have h0 : y ∈ T'.Λ := by
      have := (cl_eq_iff (T := T') y 0).1 (by rw [← hy]; rfl)
      simpa using this
    rw [hT'.o5c y h0]
    exact bot_sub _
  · intro i y hy
    obtain ⟨y₁, hy₁⟩ := QuotientAddGroup.mk_surjective (u (cl T (z i)))
    have hw' : w (cl T (z i)) = cl T' (y - y₁) := by
      have : w (cl T (z i)) = (u + w) (cl T (z i)) - u (cl T (z i)) := by
        rw [AddMonoidHom.add_apply]; abel
      rw [this, hy, ← hy₁]; rfl
    have e : y = (y - y₁) + y₁ := by abel
    rw [e]
    refine sub_of_le ((fieldOfDefinition_add_le₂ hT' _ _).trans (sup_le ?_ ?_))
    · exact le_of_sub (hw.2 i _ hw')
    · exact le_of_sub (hu.2 i _ hy₁.symm)
  · intro i y hy
    have hu' : u (cl T (z i)) = cl T' (-y) := by
      have : u (cl T (z i)) = -((-u) (cl T (z i))) := by
        rw [AddMonoidHom.neg_apply, neg_neg]
      rw [this, hy]; rfl
    have e : y = -(-y) := (neg_neg y).symm
    rw [e]
    exact sub_of_le ((fieldOfDefinition_neg_le₂ hT' _).trans (le_of_sub (hu.2 i _ hu')))

theorem red_fix {p h' : ℕ} {T' : ThetaVarietyData K Ω} (hT' : T'.IsThetaVariety p k h') (hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω)) (y : T'.M)
    (hy : T'.fl y ≤ k0 K k Ω) (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω)) :
    cl T' (T'.red s y) = cl T' y := by
  obtain ⟨l, hl, hfx⟩ := hT'.o6b _ hk0 y hy
  have h1 := (hT'.o6a _ hk0 _ hfx).2 s hs
  rw [map_add] at h1
  have h2 := (hT'.o8 s hs).1 l hl
  rw [cl_eq_iff]
  have e : T'.red s y - y = l - T'.red s l := by
    have : T'.red s y = y + l - T'.red s l := by rw [← h1]; abel
    rw [this]; abel
  rw [e]
  exact T'.Λ.sub_mem hl h2

theorem const_zero {p h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT' : T'.IsThetaVariety p k h') (hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω))
    {r : ℕ} (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M) (hG : PointsGenerateAfterReduction k T E z)
    (u : ThetaQuotientGroup T →+ ThetaQuotientGroup T') (hu : u ∈ Hom k T T')
    (hc : ∀ i (y : T'.M), u (cl T (z i)) = cl T' y → T'.fl y ≤ k0 K k Ω) : u = 0 := by
  let S : AddSubgroup T.M := (u.comp (QuotientAddGroup.mk' T.Λ)).ker
  have hS : ⊤ ≤ S := by
    rw [← hG.2]
    refine sup_le ((AddSubgroup.closure_le _).2 ?_) ?_
    · rintro x ⟨s, i, hs, rfl⟩
      obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (u (cl T (z i)))
      have hfl := hc i y hy.symm
      have hred : ∀ s' : Sp Ω, s'.IsSpecializationOver (k0 K k Ω) → u (cl T (T.red s' (z i))) = cl T' y := by
        intro s' hs'
        rw [((hu (z i) y hy.symm).2 s' hs'), red_fix hT' hk0 y hfl s' hs']
      obtain ⟨s₀, hs₀, hz₀⟩ := (hG.1 i).2.2
      have h0 : cl T' y = 0 := by
        rw [← hred s₀ hs₀]
        have : cl T (T.red s₀ (z i)) = 0 := (QuotientAddGroup.eq_zero_iff _).2 hz₀
        rw [this, map_zero]
      show u (QuotientAddGroup.mk' T.Λ (T.red s (z i))) = 0
      exact (hred s hs).trans h0
    · intro x hx
      show u (QuotientAddGroup.mk' T.Λ x) = 0
      rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]
  ext X
  have := hS (AddSubgroup.mem_top X)
  simpa [S] using this

end PadicSections.G.ReductionFixedConstant
