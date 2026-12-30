import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
open Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.LB
variable {H : Type} [Group H] {V : Type} [AddCommGroup V] [Module ℂ V]
def cv (π : Representation ℂ H V) (A : Subgroup H) : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ a ∈ A, ∃ ξ, x = π a ξ - ξ}
def fx (π : Representation ℂ H V) (A : Subgroup H) : Submodule ℂ V where
  carrier := {x | ∀ a ∈ A, π a x = x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun h h' a ha => by rw [map_add, h a ha, h' a ha]
  smul_mem' := fun c _ h a ha => by rw [map_smul, h a ha]
variable {π : Representation ℂ H V}
theorem action_sub_mem_coinvariantsKer {A : Subgroup H} {a} (ha : a ∈ A) (ξ) : π a ξ - ξ ∈ cv π A :=
  Submodule.subset_span ⟨a, ha, ξ, rfl⟩
theorem coinvariantsKer_le₂ {A : Subgroup H} {S : Submodule ℂ V} (h : ∀ a ∈ A, ∀ ξ, π a ξ - ξ ∈ S) : cv π A ≤ S :=
  Submodule.span_le.2 (by rintro _ ⟨a, ha, ξ, rfl⟩; exact h a ha ξ)
theorem cv_mono {A B : Subgroup H} (h : A ≤ B) : cv π A ≤ cv π B := coinvariantsKer_le₂ fun a ha ξ => action_sub_mem_coinvariantsKer (h ha) ξ
theorem pi_mul (g h : H) (x : V) : π (g * h) x = π g (π h x) := by rw [map_mul]; rfl
theorem action_mem_coinvariantsKer_of_conj {A B : Subgroup H} {g : H} (h : ∀ a ∈ A, g * a * g⁻¹ ∈ B) {x} (hx : x ∈ cv π A) :
    π g x ∈ cv π B := by
  refine coinvariantsKer_le₂ (S := (cv π B).comap (π g)) (fun a ha ξ => ?_) hx
  have := action_sub_mem_coinvariantsKer (π := π) (h a ha) (π g ξ)
  rw [← pi_mul, inv_mul_cancel_right, pi_mul] at this
  simpa using this
theorem coinvariantsKer_congr {π' : Representation ℂ H V} {A : Subgroup H} (h : ∀ a ∈ A, π a = π' a) :
    cv π A = cv π' A :=
  le_antisymm (coinvariantsKer_le₂ fun a ha ξ => h a ha ▸ action_sub_mem_coinvariantsKer ha ξ) (coinvariantsKer_le₂ fun a ha ξ => h a ha ▸ action_sub_mem_coinvariantsKer ha ξ)
variable [TopologicalSpace H] [IsTopologicalGroup H]
theorem orb_lc (hs : Smooth π) (x : V) : IsLocallyConstant fun g => π g x := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
  have : ∀ᶠ h in 𝓝 g, g⁻¹ * h ∈ {h | π h x = x} :=
    (continuous_const_mul g⁻¹).continuousAt.eventually_mem ((hs x).mem_nhds (by simp))
  filter_upwards [this] with h e
  have := congrArg (π g) e
  rwa [← pi_mul, mul_inv_cancel_left] at this
theorem mean (hs : Smooth π) {J A : Subgroup H} (hJ : IsCompact (J : Set H)) (x : V)
    (h : ∀ j ∈ J, ∃ a ∈ A, π j x = π a x) : ∃ e ∈ fx π J, e - x ∈ cv π A := by
  classical
  have := isCompact_iff_compactSpace.1 hJ
  have hf : (Set.range fun j : J => π j x).Finite :=
    ((orb_lc hs x).comp_continuous continuous_subtype_val).range_finite
  have hc : (hf.toFinset.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨π (1 : J) x, by simp only [Set.Finite.mem_toFinset]; exact ⟨1, rfl⟩⟩).ne'
  have st : ∀ j ∈ J, ∀ y ∈ hf.toFinset, π j y ∈ hf.toFinset := fun j hj y hy => by
    simp only [Set.Finite.mem_toFinset] at hy ⊢
    obtain ⟨k, rfl⟩ := hy
    exact ⟨⟨j, hj⟩ * k, pi_mul _ _ _⟩
  refine ⟨(hf.toFinset.card : ℂ)⁻¹ • ∑ y ∈ hf.toFinset, y, fun j hj => ?_, ?_⟩
  · rw [map_smul, map_sum]
    congr 1
    exact Finset.sum_nbij' (π j) (π j⁻¹) (st j hj) (st _ (inv_mem hj))
      (fun y _ => by simp [← pi_mul]) (fun y _ => by simp [← pi_mul]) fun _ _ => rfl
  · have : (hf.toFinset.card : ℂ)⁻¹ • ∑ y ∈ hf.toFinset, y - x =
        (hf.toFinset.card : ℂ)⁻¹ • ∑ y ∈ hf.toFinset, (y - x) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y hy => ?_)
    simp only [Set.Finite.mem_toFinset] at hy
    obtain ⟨k, rfl⟩ := hy
    obtain ⟨a, ha, e⟩ := h k k.2
    exact (show π k x - x ∈ _ from e ▸ action_sub_mem_coinvariantsKer ha x)
theorem eq_zero_of_fixed_of_mem_coinvariantsKer (hs : Smooth π) {J : Subgroup H} (hJ : IsCompact (J : Set H)) {x : V}
    (h : x ∈ fx π J) (h' : x ∈ cv π J) : x = 0 := by
  have := isCompact_iff_compactSpace.1 hJ
  letI : MeasurableSpace J := borel _
  haveI : BorelSpace J := ⟨rfl⟩
  let μ : Measure J := Measure.haarMeasure ⊤
  have h1 : μ Set.univ = 1 := Measure.haarMeasure_self
  haveI : IsProbabilityMeasure μ := ⟨h1⟩
  refine (Module.forall_dual_apply_eq_zero_iff ℂ x).1 fun φ => ?_
  have hi : ∀ y, Integrable (fun a : J => φ (π (a⁻¹ : J) y)) μ := fun y =>
    (((orb_lc hs y).comp φ).continuous.comp
      (continuous_subtype_val.comp continuous_inv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let I : V →ₗ[ℂ] ℂ :=
    { toFun := fun y => ∫ a : J, φ (π (a⁻¹ : J) y) ∂μ
      map_add' := fun y y' => by simp only [map_add]; exact integral_add (hi y) (hi y')
      map_smul' := fun c y => by simp only [map_smul]; exact integral_smul c _ }
  have h0 : I x = 0 := coinvariantsKer_le₂ (S := LinearMap.ker I) (fun b hb ξ => by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    have := integral_mul_left_eq_self (μ := μ) (fun a : J => φ (π (a⁻¹ : J) ξ)) (⟨b, hb⟩⁻¹ : J)
    simpa [I, pi_mul] using this) h'
  have : ∀ a : J, π (a : H)⁻¹ x = x := fun a => h _ (a⁻¹).2
  simpa [I, this] using h0
theorem exists_proj (hs : Smooth π) {J : Subgroup H} (hJ : IsCompact (J : Set H)) :
    ∃ P : V →ₗ[ℂ] fx π J, (∀ x : fx π J, P x = x) ∧ ∀ x ∈ cv π J, P x = 0 := by
  have : IsCompl (fx π J) (cv π J) := ⟨Submodule.disjoint_def.2 fun x => eq_zero_of_fixed_of_mem_coinvariantsKer hs hJ, by
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨e, he, h⟩ := mean hs hJ x fun j hj => ⟨j, hj, rfl⟩
    exact Submodule.mem_sup.2 ⟨e, he, _, neg_mem h, by abel⟩⟩
  exact ⟨LinearMap.ofIsCompl this LinearMap.id 0, fun x => by simp, fun x hx =>
    LinearMap.ofIsCompl_apply_right this ⟨x, hx⟩⟩
end SymplecticTransfer.LB
