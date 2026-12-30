import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.GaloisFixedShift
import Gln.AnabelianGeometry.Foundations.Heights.HeightPairing.PointsOverCurve
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.FieldOfDefinition
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Invariance

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.PointsAlgebraicOverParameter

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem isAlgebraic_adjoin_singleton_trans {τ : Ω} (L : IntermediateField K Ω)
    (hL : ∀ b ∈ L, IsAlgebraic (IntermediateField.adjoin k {τ}) b) (a : Ω) (ha : IsAlgebraic L a) :
    IsAlgebraic (IntermediateField.adjoin k {τ}) a := by
  set F := IntermediateField.adjoin k {τ}
  let E : IntermediateField F Ω := IntermediateField.adjoin F (L : Set Ω)
  have hEalg : Algebra.IsAlgebraic F E :=
    IntermediateField.isAlgebraic_adjoin (fun b hb => (hL b hb).isIntegral)
  have hle : ∀ x ∈ L, x ∈ E := fun x hx => IntermediateField.subset_adjoin F _ hx
  let φ : L →+* E :=
    { toFun := fun x => ⟨x, hle x x.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  letI : Algebra L E := φ.toAlgebra
  haveI : IsScalarTower L E Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral E a := (ha.tower_top E).isIntegral
  haveI : Algebra.IsIntegral F E := ⟨fun x => (hEalg.isAlgebraic x).isIntegral⟩
  exact (isIntegral_trans (R := F) a h1).isAlgebraic

theorem Ov_of_proportional_coordinates (hFx : FxP) (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {n n₀ N ν : ℕ} {A A₀ : T.M} {ψ ψ₀ : Fin N → T.M → Ω} (hB : IsBasePointFreeFamily k T n A ψ)
    (hB₀ : IsBasePointFreeFamily k T n₀ A₀ ψ₀) (hpν : ¬ p ∣ ν)
    (hsep : ∀ Y Y' : T.M, (∃ c : Ω, ∀ j, ψ j Y' = c * ψ j Y) → Y' - Y ∈ T.TorsionPreimageSubgroup ν)
    (τ : Ω) (X Y : T.M) (hX : IsAlgebraicOverSimpleExtension k T τ X) (b : Ω) (hb : ∀ j, ψ j Y = b * ψ₀ j X) : IsAlgebraicOverSimpleExtension k T τ Y := by
  have hC := (c0_of p K k Ω hp hU).1
  have hS := (hS0c p K k Ω hp hU h T hT (k0 K k Ω) hC).1
  have hfx0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hνY : ∀ a ∈ T.fl (ν • Y), IsAlgebraic (IntermediateField.adjoin k {τ}) a := by
    intro a ha
    by_contra hna
    obtain ⟨σ, hσ0, hσS, hσa⟩ := hFx p K k Ω hp hU τ (T.fl X) (hT.o5a X) hX a hna
    have hlam : σ • X - X ∈ T.Λ := hT.o5e X σ hσS
    have hq : ∀ j, ψ₀ j (σ • X) = T.cx (σ • X - X) ^ n₀ * T.χx (σ • X - X) (n₀ • X + A₀) * ψ₀ j X := by
      intro j
      have := (hS n₀ A₀ 0 (ψ₀ j) hB₀.1 hB₀.2.1 hfx0 (hB₀.2.2.1 j)).2.2.2 X _ hlam
      rwa [add_sub_cancel] at this
    set q := T.cx (σ • X - X) ^ n₀ * T.χx (σ • X - X) (n₀ • X + A₀)
    obtain ⟨c₁, hc₁⟩ := basePointFree_family_galois_proportional hp hU hT hB σ hσ0 Y
    obtain ⟨c₂, hc₂⟩ := basePointFree_family_galois_proportional hp hU hT hB₀ σ hσ0 X
    have hc₂0 : c₂ ≠ 0 := by
      obtain ⟨j, hj⟩ := hB₀.2.2.2 (σ • X)
      intro h0; apply hj; rw [hc₂ j, h0, zero_mul]
    have hb0 : b ≠ 0 := by
      obtain ⟨j, hj⟩ := hB.2.2.2 Y
      intro h0; apply hj; rw [hb j, h0, zero_mul]
    have hprop : ∀ j, ψ j (σ • Y) = (c₁ * σ b * c₂⁻¹ * q * b⁻¹) * ψ j Y := by
      intro j
      have e1 : σ (ψ₀ j X) = c₂⁻¹ * (q * ψ₀ j X) := by
        rw [eq_inv_mul_iff_mul_eq₀ hc₂0, ← hc₂ j, hq j]
      calc ψ j (σ • Y) = c₁ * σ (ψ j Y) := hc₁ j
        _ = c₁ * (σ b * σ (ψ₀ j X)) := by rw [hb j, map_mul]
        _ = c₁ * (σ b * (c₂⁻¹ * (q * ψ₀ j X))) := by rw [e1]
        _ = (c₁ * σ b * c₂⁻¹ * q * b⁻¹) * ψ j Y := by rw [hb j]; field_simp
    have h1 := hsep Y (σ • Y) ⟨_, hprop⟩
    have h2 : σ • (ν • Y) - ν • Y ∈ T.Λ := by
      have e : σ • (ν • Y) - ν • Y = ν • (σ • Y - Y) := by rw [smul_sub, smul_comm]
      rw [e]; exact h1
    exact hσa (hT.o5f (ν • Y) σ h2 a ha)
  intro a ha
  have hs := hT.o12 ν hpν Y a ha
  exact isAlgebraic_adjoin_singleton_trans (T.fl (ν • Y)) hνY a hs.isIntegral.isAlgebraic

theorem exists_funField_containing_pointFields (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (τ : Ω)
    (hτ : Transcendental k τ) (X Y : T.M) (hX : IsAlgebraicOverSimpleExtension k T τ X) (hY : IsAlgebraicOverSimpleExtension k T τ Y) :
    ∃ E : IntermediateField k Ω, IsFunField k E ∧ τ ∈ E ∧ (∀ a ∈ T.fl X, a ∈ E) ∧
      (∀ a ∈ T.fl Y, a ∈ E) ∧
      IntermediateField.relfinrank (IntermediateField.adjoin k {τ}) E ≠ 0 := by
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  obtain ⟨s, hs⟩ := hT.o5a X
  obtain ⟨s', hs'⟩ := hT.o5a Y
  have hsX : ∀ x ∈ (s : Set Ω), x ∈ T.fl X := by
    intro x hx; rw [← hs]; exact IntermediateField.subset_adjoin _ _ hx
  have hsY : ∀ x ∈ (s' : Set Ω), x ∈ T.fl Y := by
    intro x hx; rw [← hs']; exact IntermediateField.subset_adjoin _ _ hx
  have hle : IntermediateField.adjoin k {τ} ≤
      IntermediateField.adjoin k (insert τ ((s : Set Ω) ∪ (s' : Set Ω))) :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _))
  have hr : IntermediateField.relfinrank (IntermediateField.adjoin k {τ})
      (IntermediateField.adjoin k (insert τ ((s : Set Ω) ∪ (s' : Set Ω)))) ≠ 0 := by
    rw [MarkedLineValuations.relfinrank_adjoin_eq_finrank_adjoin τ _ (Set.mem_insert _ _)]
    have : FiniteDimensional (IntermediateField.adjoin k {τ})
        (IntermediateField.adjoin (IntermediateField.adjoin k {τ})
          (insert τ ((s : Set Ω) ∪ (s' : Set Ω)))) := by
      refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
      rcases hx with rfl | hx | hx
      · exact isIntegral_algebraMap (x := (⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ :
          IntermediateField.adjoin k {x}))
      · exact (hX x (hsX x hx)).isIntegral
      · exact (hY x (hsY x hx)).isIntegral
    exact (Module.finrank_pos).ne'
  refine ⟨IntermediateField.adjoin k (insert τ ((s : Set Ω) ∪ (s' : Set Ω))), ?_, ?_, ?_, ?_, hr⟩
  · exact AdjoinRelativeDegree.fun_le (MarkedLineValuations.isFunField_adjoin_transcendental₂ (mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed₃ (k := k) (Ω := Ω)) hτ) hle hr
  · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  · intro a ha
    have hle2 : T.fl X ≤ (IntermediateField.adjoin k
        (insert τ ((s : Set Ω) ∪ (s' : Set Ω)))).restrictScalars K := by
      rw [← hs, IntermediateField.adjoin_le_iff]
      intro x hx
      exact (IntermediateField.mem_restrictScalars K).2
        (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_union_left _ hx)))
    exact (IntermediateField.mem_restrictScalars K).1 (hle2 ha)
  · intro a ha
    have hle2 : T.fl Y ≤ (IntermediateField.adjoin k
        (insert τ ((s : Set Ω) ∪ (s' : Set Ω)))).restrictScalars K := by
      rw [← hs', IntermediateField.adjoin_le_iff]
      intro x hx
      exact (IntermediateField.mem_restrictScalars K).2
        (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_union_right _ hx)))
    exact (IntermediateField.mem_restrictScalars K).1 (hle2 ha)

theorem mul_height_eq_of_proportional (hHt : HeightStatement) (hS0a : S0a) (hPj : PolarDivisorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {n n₀ N : ℕ} {A A₀ : T.M} {ψ ψ₀ : Fin N → T.M → Ω}
    (hB : IsBasePointFreeFamily k T n A ψ) (hB₀ : IsBasePointFreeFamily k T n₀ A₀ ψ₀) (τ : Ω) (hτ : Transcendental k τ) (X Y : T.M)
    (hX : IsAlgebraicOverSimpleExtension k T τ X) (hY : IsAlgebraicOverSimpleExtension k T τ Y) (b : Ω) (hb : ∀ j, ψ j Y = b * ψ₀ j X) :
    (n : ℚ) * ht k T τ Y = n₀ * ht k T τ X := by
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  obtain ⟨E, hE, hτE, hXE, hYE, hr⟩ := exists_funField_containing_pointFields hU T hT τ hτ X Y hX hY
  obtain ⟨c, a, ha, ha0⟩ := exists_family_value_eq_mul_of_fieldOfDefinition_le (c0_of) hS0a hp hU T hT hB₀ X E hXE
  obtain ⟨D, ⟨hD, -⟩, -⟩ := hPj k Ω E E le_rfl (Fin N) a hE hE ha0
  have h1 := (hHt p K k Ω hp hU h T hT τ hτ X X hX hX).1 E hE hτE hXE n₀ A₀ N ψ₀ c a D hB₀ ha hD
  have h2 := (hHt p K k Ω hp hU h T hT τ hτ Y Y hY hY).1 E hE hτE hYE n A N ψ (b * c) a D hB
    (fun j => by rw [hb j, ha j, mul_assoc]) hD
  have hr' : (IntermediateField.relfinrank (IntermediateField.adjoin k {τ}) E : ℚ) ≠ 0 := by
    exact_mod_cast hr
  have := h2.symm.trans h1
  have h3 : ((n : ℚ) * ht k T τ Y - n₀ * ht k T τ X) *
      (IntermediateField.relfinrank (IntermediateField.adjoin k {τ}) E : ℚ) = 0 := by
    linear_combination this
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linear_combination h4
  · exact absurd h4 hr'

end PadicSections.G.ZarhinThetaJacobians
