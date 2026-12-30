import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.IndependenceBaseChange

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem functionsOver_bot_le_baseFunctionField (C : Cv K Ω) (hC : C.IsCurveModel) : C.FunctionSubfieldOver ⊥ ≤ C.F₀ := by
  refine Subfield.closure_le.2 ?_
  rintro x (hx | ⟨a, ha, rfl⟩)
  · exact hx
  · obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 ha
    rw [← IsScalarTower.algebraMap_apply]
    exact hC.2.2.2.1 c

theorem exists_div_finiteCombination_unit_denominator (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (s : Sp Ω)
    (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp)
    (E : IntermediateField K Ω) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver E) :
    ∃ Nf Mf : C.F, IsFiniteCombination C E ⊥ Nf ∧ IsFiniteCombination C E ⊥ Mf ∧ Mf ∈ u ∧ Mf⁻¹ ∈ u ∧
      f = Nf / Mf := by
  obtain ⟨N, M, hNr, ⟨ι₂, _, c₂, y₂, hc₂, hy₂, hM1⟩, hM0, hfNM⟩ := exists_isFiniteCombination_eq_div C E ⊥ hf
  obtain ⟨ι', _, c, z, hc, hz, hliz, hM⟩ :=
    exists_linearIndependent_sum_smul_eq placeDivisorFirstStatement_holds hp hU C hC E ⊥ bot_le _ ι₂ rfl c₂ y₂ hc₂ hy₂
  rw [hM1, hM] at hfNM hM0
  have hex : ∃ j, c j ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hM0
    exact Finset.sum_eq_zero fun j _ => by rw [hno j, zero_smul]
  obtain ⟨j₀, hcj0, hcmax⟩ := exists_forall_div_mem_valuationSubring s.w c hex
  have hzk : ∀ j, z j ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun j => FL_mono₂ C bot_le (hz j)
  obtain ⟨v, hvu, hv⟩ := exists_sum_smul_mul_eq_one_of_coeff_eq_one C (k0 K k Ω) s u rd rp hR (fun j => c j / c j₀) z hcmax hzk hliz
    j₀ (by exact div_self hcj0)
  have hM' : ∑ j, (c j / c j₀) • z j = algebraMap Ω C.F (c j₀)⁻¹ * ∑ j, c j • z j :=
    sum_div_smul_eq_inv_mul_sum C c z _
  have hci : algebraMap Ω C.F (c j₀)⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hcj0)
  have hMu : ∑ j, (c j / c j₀) • z j ∈ u := by
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact u.mul_mem _ _ ((hR.2.2.1 _ (hcmax j)).1) ((hR.2.2.2.1 _ (hzk j)).1)
  have hMp0 : ∑ j, (c j / c j₀) • z j ≠ 0 := fun h0 => by rw [h0, zero_mul] at hv; exact zero_ne_one hv
  refine ⟨algebraMap Ω C.F (c j₀)⁻¹ * N, ∑ j, (c j / c j₀) • z j, ?_, ?_, hMu, ?_, ?_⟩
  · have := isFiniteCombination_mul C E ⊥ (isFiniteCombination_smul_single C E ⊥ (inv_mem (hc j₀))
      (Subfield.one_mem (C.FunctionSubfieldOver ⊥))) hNr
    simpa [Algebra.smul_def] using this
  · exact ⟨ι', inferInstance, _, z, fun j => div_mem (hc j) (hc j₀), hz, rfl⟩
  · rw [eq_inv_of_mul_eq_one_right hv] at hvu; exact hvu
  · rw [hfNM, hM', mul_div_mul_left _ _ hci]

theorem exists_common_coordinates_linearIndependent (C : Cv K Ω) (hC : C.IsCurveModel) (E : IntermediateField K Ω) {n : ℕ}
    (y : Fin n → C.F) (hy : ∀ i, IsFiniteCombination C E ⊥ (y i)) :
    ∃ (m : ℕ) (e : Fin m → C.F) (A : Fin n → Fin m → Ω), (∀ α, e α ∈ C.FunctionSubfieldOver ⊥) ∧
      LinearIndependent Ω e ∧ (∀ i α, A i α ∈ E) ∧ ∀ i, y i = ∑ α, A i α • e α := by
  choose ι hι a x ha hx hyx using hy
  set T : Set C.F := ⋃ i, Set.range (x i)
  have hTfin : T.Finite := Set.finite_iUnion fun i => Set.finite_range _
  set U : Submodule K C.F := Submodule.span K T
  haveI : FiniteDimensional K U := FiniteDimensional.span_of_finite K hTfin
  set b := Module.finBasis K U
  set e : Fin (Module.finrank K U) → C.F := fun α => (b α : C.F)
  have hF₀ : ∀ w ∈ U, w ∈ C.F₀ := by
    intro w hw
    refine Submodule.span_induction (fun z hz => ?_) (C.F₀.zero_mem) (fun a b _ _ ha hb => C.F₀.add_mem ha hb)
      (fun c z _ hz => ?_) hw
    · obtain ⟨i, β, rfl⟩ := Set.mem_iUnion.1 hz |>.imp fun i h => h
      exact functionsOver_bot_le_baseFunctionField C hC (hx i β)
    · rw [Algebra.smul_def]; exact C.F₀.mul_mem (hC.2.2.2.1 c) hz
  have heF : ∀ α, e α ∈ C.F₀ := fun α => hF₀ _ (b α).2
  have heli : LinearIndependent Ω e :=
    hC.2.2.2.2.2.1 _ e heF (b.linearIndependent.map' U.subtype (Submodule.ker_subtype U))
  have hxU : ∀ i β, x i β ∈ U := fun i β => Submodule.subset_span (Set.mem_iUnion.2 ⟨i, β, rfl⟩)
  refine ⟨_, e, fun i α => ∑ β, a i β * algebraMap K Ω (b.repr ⟨x i β, hxU i β⟩ α), ?_, heli, ?_, ?_⟩
  · intro α
    exact Subfield.subset_closure (Or.inl (heF α))
  · intro i α
    exact sum_mem fun β _ => mul_mem (ha i β) (IntermediateField.algebraMap_mem _ _)
  · intro i
    rw [hyx i]
    have hrepr : ∀ β, x i β = ∑ α, (b.repr ⟨x i β, hxU i β⟩ α) • e α := by
      intro β
      have := b.sum_repr ⟨x i β, hxU i β⟩
      have h2 := congrArg Subtype.val this
      rw [Submodule.coe_sum] at h2
      simpa [e] using h2.symm
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h3 : a i β • x i β = a i β • ∑ α, (b.repr ⟨x i β, hxU i β⟩ α) • e α :=
      congrArg (fun t => a i β • t) (hrepr β)
    rw [h3, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [mul_smul, algebraMap_smul]

end

end PadicSections.G.Mv
