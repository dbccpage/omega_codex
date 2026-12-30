import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Divisors

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open IntermediateField WithZero Module
open Finsupp (single)

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

@[elab_as_elim] private theorem le_induction {P : Divisor k F → Prop} {D D' : Divisor k F} (h : D ≤ D')
    (base : P D) (step : ∀ E v, D ≤ E → P E → P (E + single v 1)) : P D' := by
  obtain ⟨n, hn⟩ := exists_nat_gt (D' - D).degree
  induction n generalizing D' with
  | zero => exact absurd (Divisor.degree_nonneg (sub_nonneg.2 h)) hn.not_ge
  | succ n ih =>
    rcases h.eq_or_lt with rfl | h
    · exact base
    obtain ⟨h, v, hv⟩ := Finsupp.lt_def.1 h
    have : D ≤ D' - single v 1 := fun w => by
      rcases eq_or_ne v w with rfl | hw
      · simpa using hv
      · simpa [hw] using h w
    simpa using step _ v this (ih this (by rw [sub_right_comm, map_sub, Finsupp.degree_single]; omega))

private theorem rank_quotient_sup_span {V : Type*} [AddCommGroup V] [Module k V] {W : Submodule k V}
    {a : V} (ha : a ∉ W) : Module.rank k (V ⧸ W) = Module.rank k (V ⧸ W ⊔ k ∙ a) + 1 := by
  rw [← ((k ∙ a).map W.mkQ).rank_quotient_add_rank, (W.quotientQuotientEquivQuotientSup _).rank_eq,
    Submodule.map_span, Set.image_singleton,
    rank_eq_one_iff_finrank_eq_one.2 (finrank_span_singleton (by simpa using ha))]

variable [IsFunctionField k F]

namespace Place
variable (v : Place k F)

def stalk (n : ℤ) : Submodule k F where
  carrier := {f | v.valuation f ≤ exp n}
  zero_mem' := by simp
  add_mem' := v.valuation.map_add_le
  smul_mem' c f hf := by
    simpa [Algebra.smul_def] using mul_le_mul' (v.valuation_le_one_iff.2 (v.algebraMap_mem c)) hf

theorem stalk_mono : Monotone v.stalk := fun _ _ h _ hf => le_trans hf (exp_le_exp.2 h)

variable {v} {m n : ℤ} {f h : F}

theorem mem_stalk : f ∈ v.stalk n ↔ v.valuation f ≤ exp n := Iff.rfl

theorem mem_stalk_zero : f ∈ v.stalk 0 ↔ f ∈ v.ring := v.valuation_le_one_iff

theorem mem_stalk_iff_lt : f ∈ v.stalk n ↔ v.valuation f < exp (n + 1) :=
  (lt_mul_exp_iff_le exp_ne_zero).symm

theorem mem_stalk_of_le (hn : -v.ord f ≤ n) : f ∈ v.stalk n :=
  le_exp_of_log_le (by simpa [ord] using hn)

theorem mul_mem_stalk (hf : f ∈ v.stalk m) (hh : h ∈ v.stalk n) : f * h ∈ v.stalk (m + n) := by
  rw [mem_stalk, map_mul, exp_add]
  exact mul_le_mul' hf hh

theorem exists_sub_smul_mem_stalk [IsAlgClosed k] (hf : v.valuation f = exp (n + 1))
    (hh : h ∈ v.stalk (n + 1)) : ∃ c : k, h - c • f ∈ v.stalk n := by
  have h0 : f ≠ 0 := v.valuation.ne_zero_iff.1 (hf ▸ exp_ne_zero)
  obtain ⟨c, hc, -⟩ := v.existsUnique_value (f := h / f) <| v.valuation_le_one_iff.1 <| by
    rwa [map_div₀, hf, div_le_one₀ exp_pos]
  rw [div_sub' h0, map_div₀, hf, div_lt_one₀ exp_pos, mul_comm, ← Algebra.smul_def] at hc
  exact ⟨c, mem_stalk_iff_lt.2 hc⟩

end Place

def solvable (D : Divisor k F) : Submodule k (Place k F →₀ F) where
  carrier := {a | ∃ f : F, ∀ v : Place k F, f - a v ∈ v.stalk (D v)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨f, hf⟩ ⟨h, hh⟩ =>
    ⟨f + h, fun v => by simpa [add_sub_add_comm] using add_mem (hf v) (hh v)⟩
  smul_mem' := fun c _ ⟨f, hf⟩ =>
    ⟨c • f, fun v => by simpa [smul_sub] using Submodule.smul_mem _ c (hf v)⟩

variable {D D' : Divisor k F} {v : Place k F} {f : F}

theorem solvable_mono (h : D ≤ D') : solvable D ≤ solvable D' :=
  fun _ ⟨f, hf⟩ => ⟨f, fun v => v.stalk_mono (h v) (hf v)⟩

theorem single_mem_solvable (hf : f ∈ v.stalk (D v)) : single v f ∈ solvable D :=
  ⟨0, fun w => by rcases eq_or_ne v w with rfl | h <;> simp [*]⟩

theorem smul_mem_solvable (hf : f ∈ sections D) {a : Place k F →₀ F} (ha : a ∈ solvable D') :
    f • a ∈ solvable (D + D') :=
  let ⟨h, hh⟩ := ha
  ⟨f * h, fun v => by simpa [mul_sub] using Place.mul_mem_stalk (hf v) (hh v)⟩

theorem sections_lt_sections_add_single : sections D < sections (D + single v 1) ↔
    ∃ f ∈ sections (D + single v 1), v.valuation f = exp (D v + 1) := by
  rw [SetLike.lt_iff_le_and_exists, and_iff_right (sections_mono (by simp))]
  refine exists_congr fun f => and_congr_right fun hf =>
    ⟨fun h => ?_, fun h h' => (Place.mem_stalk_iff_lt.1 (h' v)).ne h⟩
  refine eq_of_le_of_not_lt (by simpa using hf v) fun hv => h fun w => ?_
  rcases eq_or_ne v w with rfl | hw
  · exact Place.mem_stalk_iff_lt.2 hv
  · simpa [hw] using hf w

def Divisor.defect (D : Divisor k F) : ℤ := D.degree + 1 - finrank k (sections D)

variable (k F) in
def arithmeticGenus : ℤ := ⨆ D : Divisor k F, D.defect

variable [IsAlgClosed k]

theorem solvable_add_single (hf : v.valuation f = exp (D v + 1)) :
    solvable (D + single v 1) = solvable D ⊔ k ∙ single v f := by
  refine le_antisymm ?_ (sup_le (solvable_mono (by simp)) ?_)
  · rintro a ⟨h, hh⟩
    obtain ⟨c, hc⟩ := Place.exists_sub_smul_mem_stalk hf (h := h - a v) (by simpa using hh v)
    rw [← add_sub_cancel_right a (c • single v f)]
    refine Submodule.sub_mem_sup ⟨h, fun w => ?_⟩ (Submodule.mem_span_singleton.2 ⟨c, rfl⟩)
    rcases eq_or_ne v w with rfl | hw
    · simpa [sub_sub] using hc
    · simpa [hw] using hh w
  · exact (Submodule.span_singleton_le_iff_mem _ _).2
      (single_mem_solvable (by simp [Place.mem_stalk, hf]))

theorem defect_add_single (D : Divisor k F) (v : Place k F) :
    (D + single v 1).defect = D.defect ∧ solvable (D + single v 1) = solvable D ∨
      (D + single v 1).defect = D.defect + 1 ∧
        ∃ a ∉ solvable D, solvable (D + single v 1) = solvable D ⊔ k ∙ a := by
  have hle : D ≤ D + single v 1 := by simp
  rcases (sections_mono hle).lt_or_eq with hD | hD
  · obtain ⟨f, hf, hv⟩ := sections_lt_sections_add_single.1 hD
    refine .inl ⟨?_, ?_⟩
    · have h₁ := Submodule.finrank_lt_finrank_of_lt hD
      have h₂ := finrank_sections_le hle
      simp only [Divisor.defect, map_sub, map_add, Finsupp.degree_single] at h₂ ⊢
      omega
    · rw [solvable_add_single hv, sup_eq_left, Submodule.span_singleton_le_iff_mem]
      refine ⟨f, fun w => ?_⟩
      rcases eq_or_ne v w with rfl | hw
      · simp
      · simpa [hw, Place.mem_stalk] using hf w
  · obtain ⟨f, hv⟩ := v.valuation_surjective (exp (D v + 1))
    refine .inr ⟨?_, _, fun ⟨h, hh⟩ => ?_, solvable_add_single hv⟩
    · rw [Divisor.defect, ← hD, map_add, Finsupp.degree_single, Divisor.defect]
      ring
    · have : v.valuation h = exp (D v + 1) := .trans (v.valuation.map_eq_of_sub_lt
        (by simpa [hv] using Place.mem_stalk_iff_lt.1 (hh v))) hv
      refine hD.not_lt (sections_lt_sections_add_single.2 ⟨h, fun w => ?_, this⟩)
      rcases eq_or_ne v w with rfl | hw
      · simp [this]
      · simpa [hw, Place.mem_stalk] using hh w

theorem defect_mono (h : D ≤ D') : D.defect ≤ D'.defect := by
  have := finrank_sections_le h
  simp only [Divisor.defect, map_sub] at this ⊢
  omega

theorem defect_le_of_finrank_pos (h : 0 < finrank k (sections (D' - D))) : D.defect ≤ D'.defect := by
  obtain ⟨⟨f, hf⟩, h0⟩ := finrank_pos_iff_exists_ne_zero.1 h
  have hf := (mem_sections.1 hf).resolve_left (by simpa using h0)
  have : D ≤ D' + principalDivisor k f := fun v => by
    have := hf v
    simp only [Finsupp.sub_apply, Finsupp.add_apply, principalDivisor_apply] at this ⊢
    omega
  simpa [Divisor.defect, finrank_sections_add_principalDivisor] using defect_mono this

theorem bddAbove_defect : BddAbove (Set.range (Divisor.defect (k := k) (F := F))) := by
  obtain ⟨x, hx, _⟩ := IsFunctionField.exists_transcendental (k := k) (F := F)
  obtain ⟨C, -, hC⟩ := exists_mul_finrank_le_finrank_sections hx
  refine ⟨C.degree + 1, Set.forall_mem_range.2 fun D => (defect_mono (le_posPart D)).trans ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt D⁺.degree
  specialize hC m
  refine (defect_le_of_finrank_pos (D' := m • (principalDivisor k x)⁻ + C) ?_).trans ?_
  · have h₁ := finrank_sections_le (sub_le_self (m • (principalDivisor k x)⁻ + C) (posPart_nonneg D))
    have h₂ := Nat.le_mul_of_pos_right (m + 1) (finrank_pos (R := k⟮x⟯) (M := F))
    rw [sub_sub_cancel] at h₁
    omega
  · rw [Divisor.defect, map_add, map_nsmul, degree_negPart_principalDivisor hx, nsmul_eq_mul]
    linarith

theorem defect_le (D : Divisor k F) : D.defect ≤ arithmeticGenus k F := le_ciSup bddAbove_defect D

variable (k F) in
theorem exists_defect_eq_arithmeticGenus : ∃ D : Divisor k F, D.defect = arithmeticGenus k F :=
  Int.csSup_mem (Set.range_nonempty _) bddAbove_defect

theorem solvable_eq_top (h : arithmeticGenus k F ≤ D.defect) : solvable D = ⊤ := by
  have key {D'} (hD : D ≤ D') : solvable D' = solvable D := by
    refine le_induction hD rfl fun E v hE ih => ?_
    rcases defect_add_single E v with ⟨-, h'⟩ | ⟨h', -⟩
    · exact h'.trans ih
    · linarith [defect_mono hE, defect_le (E + single v 1)]
  refine Submodule.eq_top_iff'.2 fun a => a.induction_linear (zero_mem _) (fun _ _ => add_mem)
    fun v f => ?_
  rw [← key (le_sup_left (b := -principalDivisor k f))]
  exact single_mem_solvable (Place.mem_stalk_of_le (by simp))

theorem exists_solvable_single_eq_top (v : Place k F) : ∃ n, solvable (single v n) = ⊤ := by
  obtain ⟨D, hD⟩ := exists_defect_eq_arithmeticGenus k F
  refine ⟨D.degree + arithmeticGenus k F, solvable_eq_top (hD.ge.trans (defect_le_of_finrank_pos ?_))⟩
  have := defect_le (single v (D.degree + arithmeticGenus k F) - D)
  rw [Divisor.defect, map_sub, Finsupp.degree_single] at this
  omega

theorem rank_quotient_solvable (D : Divisor k F) :
    Module.rank k ((Place k F →₀ F) ⧸ solvable D) = (arithmeticGenus k F - D.defect).toNat := by
  have key {D'} (hD : D ≤ D') : Module.rank k ((Place k F →₀ F) ⧸ solvable D) =
      Module.rank k ((Place k F →₀ F) ⧸ solvable D') + (D'.defect - D.defect).toNat := by
    refine le_induction hD (by simp) fun E v hE ih => ?_
    rcases defect_add_single E v with ⟨h, h'⟩ | ⟨h, a, ha, h'⟩
    · rw [h, h', ih]
    · have := defect_mono hE
      rw [h, h', ih, rank_quotient_sup_span ha, add_assoc]
      congr 1
      norm_cast
      omega
  obtain ⟨E, hE⟩ := exists_defect_eq_arithmeticGenus k F
  have h := hE.ge.trans (defect_mono (le_sup_right (a := D)))
  rw [key (le_sup_left (b := E)), solvable_eq_top h, h.antisymm (defect_le _)]
  simp

end MainClauses.AnabelianReciprocity.Forms.Rigidity
