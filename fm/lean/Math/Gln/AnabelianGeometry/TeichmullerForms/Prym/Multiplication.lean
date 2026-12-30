import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannRoch

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity Module WithZero
open Finsupp (single)

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [IsFunctionField k F]

theorem sections_mul_le (D D' : Divisor k F) : sections D * sections D' ≤ sections (D + D') :=
  Submodule.mul_le.2 fun _ hf _ hf' => mul_mem_sections hf hf'

theorem span_mul_sections {f : F} (hf : f ≠ 0) (D : Divisor k F) :
    (k ∙ f) * sections D = sections (D - principalDivisor k f) := by
  ext u
  obtain ⟨u, rfl⟩ := mul_left_surjective₀ hf u
  simp only [Submodule.mem_span_singleton_mul, mul_right_inj' hf, exists_eq_right]
  by_cases hu : u = 0 <;> simp [mem_sections, hu, hf, Place.ord_mul, add_comm (Place.ord _ f)]

theorem sections_inf (D D' : Divisor k F) : sections (D ⊓ D') = sections D ⊓ sections D' := by
  ext f
  simp only [Submodule.mem_inf, mem_sections, Finsupp.inf_apply, add_min, le_inf_iff, forall_and,
    or_and_left]

theorem mem_sections_sub_single_iff {D : Divisor k F} {f : F} (hf : f ∈ sections D) {v : Place k F} :
    f ∈ sections (D - single v 1) ↔ v.valuation f ≠ exp (D v) := by
  have : v.valuation f ≤ exp (D v - 1) ↔ v.valuation f ≠ exp (D v) := by
    rw [← Place.mem_stalk, Place.mem_stalk_iff_lt, sub_add_cancel, (hf v).lt_iff_ne]
  refine ⟨fun h => this.1 (by simpa using h v), fun h w => ?_⟩
  obtain rfl | hw := eq_or_ne v w
  · simpa using this.2 h
  · simpa [hw] using hf w

variable [IsAlgClosed k]

theorem eventually_finrank_sections_sub_single (D : Divisor k F) :
    ∀ᶠ v in .cofinite, finrank k (sections (D - single v 1)) = finrank k (sections D) - 1 := by
  have hle (v) : D - single v 1 ≤ D := by simp
  by_cases h : sections D = ⊥
  · exact .of_forall fun v => by rw [eq_bot_mono (sections_mono (hle v)) h, h, finrank_bot]
  obtain ⟨f, hf, h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  filter_upwards [(principalDivisor k f + D).support.eventually_cofinite_notMem] with v hv
  have h₁ := Submodule.finrank_lt_finrank_of_lt <| (sections_mono (hle v)).lt_of_not_ge fun h =>
    (mem_sections_sub_single_iff hf).1 (h hf) <| by
      rw [v.valuation_eq_exp h₀, neg_eq_of_add_eq_zero_right (b := D v) (by simpa using hv)]
  have h₂ := finrank_sections_le (hle v)
  rw [sub_sub_cancel, Finsupp.degree_single] at h₂
  omega

theorem exists_general_points (S : Finset (Divisor k F)) (n : ℕ) :
    ∃ s : Finset (Place k F), s.card = n ∧ ∀ D ∈ S, ∀ t ⊆ s,
      finrank k (sections (D - ∑ v ∈ t, single v 1)) = finrank k (sections D) - t.card := by
  classical
  induction n with
  | zero => exact ⟨∅, rfl, fun D _ t ht => by rw [Finset.subset_empty.1 ht, Finset.sum_empty, sub_zero]; rfl⟩
  | succ n ih =>
    obtain ⟨s, rfl, hs⟩ := ih
    obtain ⟨v, hv, h⟩ := (s.eventually_cofinite_notMem.and <| S.eventually_all.2 fun D _ =>
      s.powerset.eventually_all.2 fun t _ =>
        eventually_finrank_sections_sub_single (D - ∑ v ∈ t, single v 1)).exists
    refine ⟨insert v s, Finset.card_insert_of_notMem hv, fun D hD t ht => ?_⟩
    by_cases hvt : v ∈ t
    · rw [Finset.subset_insert_iff] at ht
      rw [← t.sum_erase_add _ hvt, ← sub_sub, h D hD _ (Finset.mem_powerset.2 ht), hs D hD _ ht,
        Nat.sub_sub, t.card_erase_add_one hvt]
    · exact hs D hD t ((Finset.subset_insert_iff_of_notMem hvt).1 ht)

theorem basePointFreePencilTrick {f : F} (hf : f ≠ 0) {A : Divisor k F}
    (hA : (principalDivisor k f)⁻ = A) (D : Divisor k F) :
    2 * finrank k (sections D) ≤ finrank k (sections A * sections D) + finrank k (sections (D - A)) := by
  have := Submodule.finiteDimensional_of_le (sections_mul_le A D)
  have hsub (E : Divisor k F) : finrank k (sections (E - principalDivisor k f)) = finrank k (sections E) := by
    rw [← finrank_sections_add_principalDivisor _ f, sub_add_cancel]
  have hinf : D ⊓ (D - principalDivisor k f) = D - A - principalDivisor k f := by
    ext v
    simp only [← hA, Finsupp.inf_apply, Finsupp.sub_apply, negPart_principalDivisor_apply,
      principalDivisor_apply]
    omega
  have h := (sections D).finrank_sup_add_finrank_inf_eq (sections (D - principalDivisor k f))
  rw [← sections_inf, hinf, hsub, hsub, ← two_mul, ← span_mul_sections hf] at h
  rw [← h, add_le_add_iff_right]
  subst hA
  exact Submodule.finrank_mono <| sup_le
    (le_mul_of_one_le_left' (sections_zero.ge.trans (sections_mono (negPart_nonneg _))))
    (mul_le_mul' (by simpa using mem_sections_negPart f) le_rfl)

variable [CharZero k]

theorem riemann_inequality (D : Divisor k F) : D.degree + 1 - genus k F ≤ finrank k (sections D) := by
  obtain ⟨x, hx, -⟩ := ‹IsFunctionField k F›
  have := riemannRoch hx D
  omega

theorem exists_general_pencil (D : Divisor k F) :
    ∃ (f : F) (A : Divisor k F), f ≠ 0 ∧ (principalDivisor k f)⁻ = A ∧ A.degree = genus k F + 1 ∧
      finrank k (sections A) = 2 ∧
      finrank k (sections (D - A)) = finrank k (sections D) - (genus k F + 1) := by
  classical
  obtain ⟨x, hx, -⟩ := ‹IsFunctionField k F›
  obtain ⟨s, hs, h⟩ := exists_general_points {canonicalDivisor k x, D} (genus k F + 1)
  have hdeg (t : Finset (Place k F)) : (∑ v ∈ t, single v (1 : ℤ)).degree = t.card := by simp
  have hdim (t) (ht : t ⊆ s) : finrank k (sections (∑ v ∈ t, single v 1)) = t.card - genus k F + 1 := by
    have := riemannRoch hx (∑ v ∈ t, single v 1)
    rw [h _ (by simp) t ht, finrank_sections_canonicalDivisor hx, hdeg] at this
    omega
  have h₂ : finrank k (sections (∑ v ∈ s, single v 1)) = 2 := by simp [hdim, hs]
  have h₁ := finrank_sections_zero k F
  obtain ⟨f, hf, hc⟩ : ∃ f ∈ sections (∑ v ∈ s, single v 1), f ∉ sections (0 : Divisor k F) :=
    SetLike.not_le_iff_exists.1 (mt Submodule.finrank_mono (by omega))
  have h₀ : f ≠ 0 := fun h => hc (h ▸ zero_mem _)
  refine ⟨f, _, h₀, Finsupp.ext fun v => ?_, by simp [hs], h₂, hs ▸ h D (by simp) s le_rfl⟩
  rw [negPart_principalDivisor_apply]
  by_cases hv : v ∈ s
  · have : sections 0 = sections (∑ v ∈ s.erase v, single v 1) :=
      Submodule.eq_of_le_of_finrank_eq (sections_mono (Finset.sum_nonneg (by simp)))
        (by rw [h₁, hdim _ (s.erase_subset v)]; simp [hv, hs])
    rw [this, Finset.sum_erase_eq_sub hv, mem_sections_sub_single_iff hf, not_not,
      v.valuation_eq_exp h₀, exp_inj] at hc
    simp [hc, Finsupp.single_apply, hv]
  · simpa [Finsupp.single_apply, hv] using (mem_sections.1 hf).resolve_left h₀ v

theorem sections_le_mul_of_le {A D D' : Divisor k F} (hAD : A ≤ D)
    (hA : finrank k (sections A) = A.degree + 1 - genus k F) (hD' : 2 * (genus k F : ℤ) ≤ D'.degree)
    (h : sections (A + D') ≤ sections A * sections D') : sections (D + D') ≤ sections D * sections D' := by
  classical
  induction hn : finrank k (sections D) using Nat.strong_induction_on generalizing D with | _ n ih
  obtain rfl | hlt := hAD.eq_or_lt
  · exact h
  obtain ⟨-, v, hv⟩ := Finsupp.lt_def.1 hlt
  have hle : A ≤ D - single v 1 := fun w => by
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    grind [hAD w]
  have hdim : finrank k (sections (D - single v 1)) < finrank k (sections D) := by
    have h₁ := finrank_sections_le hle
    have h₂ := riemann_inequality D
    rw [map_sub, map_sub, Finsupp.degree_single] at h₁
    omega
  obtain ⟨f, hf, hfv⟩ := exists_mem_sections_of_finrank_lt hdim
  obtain ⟨f', hf', hfv'⟩ := exists_mem_sections_valuation_eq hD' v
  intro u hu
  obtain ⟨c, hc⟩ := v.exists_sub_smul_mem_stalk (f := f * f') (h := u) (n := (D + D') v - 1)
    (by simp [hfv, hfv']) (by rw [sub_add_cancel]; exact hu v)
  have hmem := Submodule.smul_mem _ c (Submodule.mul_mem_mul hf hf')
  rw [← Submodule.sub_mem_iff_left _ hmem]
  refine mul_le_mul' (sections_mono (by simp)) le_rfl (ih _ (hn ▸ hdim) hle rfl ?_)
  rw [sub_add_eq_add_sub, mem_sections_sub_single_iff (sub_mem hu (sections_mul_le _ _ hmem))]
  exact (lt_of_le_of_lt hc (exp_lt_exp.2 (sub_one_lt _))).ne

theorem sections_mul_sections {D D' : Divisor k F} (hD : 2 * (genus k F : ℤ) < D.degree)
    (hD' : 2 * (genus k F : ℤ) < D'.degree) : sections D * sections D' = sections (D + D') := by
  obtain ⟨f, A, hf, hA, hdeg, hdim, hgen⟩ := exists_general_pencil D'
  have h : sections A * sections D' = sections (A + D') := by
    have h₁ := basePointFreePencilTrick hf hA D'
    have h₂ := finrank_sections_of_lt (D := D') (by omega)
    have h₃ := finrank_sections_of_lt (D := A + D') (by rw [map_add]; omega)
    rw [map_add] at h₃
    exact Submodule.eq_of_le_of_finrank_le (sections_mul_le _ _) (by omega)
  obtain ⟨u, hu, h₀⟩ := (sections (D - A)).exists_mem_ne_zero_of_ne_bot fun h => by
    have := riemann_inequality (D - A)
    rw [h, finrank_bot, map_sub] at this
    omega
  have hle : A ≤ principalDivisor k u + D := fun v => by
    simpa [add_sub] using (mem_sections.1 hu).resolve_left h₀ v
  refine (sections_mul_le D D').antisymm ?_
  simpa [← mul_assoc, span_mul_sections h₀, add_assoc] using
    mul_le_mul' (le_refl (k ∙ u)) (sections_le_mul_of_le hle (by omega) hD'.le h.ge)

end MainClauses.AnabelianReciprocity.Forms.Prym
