import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
namespace IsResidueMap₂
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π)
include h
theorem zero : π 0 = 0 := (h.ker 0 O.zero_mem).2 (by simp)
theorem one : π 1 = 1 := by
  have h1 := h.mul 1 O.one_mem 1 O.one_mem
  have h2 : π 1 ≠ 0 := fun e => by simpa using (h.ker 1 O.one_mem).1 e
  rw [mul_one] at h1
  exact (mul_left_cancel₀ h2 (by rw [← h1, mul_one])).symm
def hom : O →+* k where
  toFun a := π a
  map_one' := h.one
  map_zero' := h.zero
  map_add' a b := h.add a a.2 b b.2
  map_mul' a b := h.mul a a.2 b b.2
theorem hom_apply (a : O) : h.hom a = π a := rfl
theorem neg {a : K} (ha : a ∈ O) : π (-a) = -π a := map_neg h.hom ⟨a, ha⟩
theorem sub {a b : K} (ha : a ∈ O) (hb : b ∈ O) : π (a - b) = π a - π b := map_sub h.hom ⟨a, ha⟩ ⟨b, hb⟩
theorem pow {a : K} (ha : a ∈ O) (n : ℕ) : π (a ^ n) = π a ^ n := map_pow h.hom ⟨a, ha⟩ n
theorem nat (n : ℕ) : π n = n := map_natCast h.hom n
theorem int (n : ℤ) : π n = n := map_intCast h.hom n
theorem sum {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ O) : π (∑ i ∈ s, f i) = ∑ i ∈ s, π (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add _ (hf a (by simp)) _ (sum_mem fun i hi => hf i (by simp [hi])),
      ih fun i hi => hf i (by simp [hi])]
theorem prod {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ O) : π (∏ i ∈ s, f i) = ∏ i ∈ s, π (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h.mul _ (hf a (by simp)) _ (prod_mem fun i hi => hf i (by simp [hi])),
      ih fun i hi => hf i (by simp [hi])]
theorem eq_iff {a b : K} (ha : a ∈ O) (hb : b ∈ O) : π a = π b ↔ O.valuation (a - b) < 1 := by
  rw [← h.ker _ (sub_mem ha hb), h.sub ha hb, sub_eq_zero]
theorem ne_zero_iff {a : K} (ha : a ∈ O) : π a ≠ 0 ↔ O.valuation a = 1 := by
  rw [Ne, h.ker a ha, not_lt]
  exact ⟨fun e => le_antisymm ((O.valuation_le_one_iff a).2 ha) e, fun e => e.ge⟩
theorem inv {a : K} (ha : a ∈ O) (h0 : π a ≠ 0) : a⁻¹ ∈ O ∧ π a⁻¹ = (π a)⁻¹ := by
  have h1 := (h.ne_zero_iff ha).1 h0
  have hi : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
  have a0 : a ≠ 0 := fun e => h0 (e ▸ h.zero)
  refine ⟨hi, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← h.mul _ hi _ ha, inv_mul_cancel₀ a0, h.one]
theorem div {a b : K} (ha : a ∈ O) (hb : b ∈ O) (h0 : π b ≠ 0) : a / b ∈ O ∧ π (a / b) = π a / π b := by
  obtain ⟨h1, h2⟩ := h.inv hb h0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨mul_mem ha h1, by rw [h.mul _ ha _ h1, h2]⟩
end IsResidueMap₂
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {M : CoordinatisedFunctionField K} (Φ : Fa O π M T.c T.ρ)
def Fa.RegionSubring (w : Option (T.I × k)) : Subring M.F where
  carrier := Φ.B w
  mul_mem' ha hb := ⟨fun P h => mul_mem (ha.1 P h) (hb.1 P h), fun P h => mul_mem (ha.2 P h) (hb.2 P h)⟩
  add_mem' ha hb := ⟨fun P h => add_mem (ha.1 P h) (hb.1 P h), fun P h => add_mem (ha.2 P h) (hb.2 P h)⟩
  neg_mem' ha := ⟨fun P h => neg_mem (ha.1 P h), fun P h => neg_mem (ha.2 P h)⟩
  one_mem' := ⟨fun _ _ => one_mem _, fun _ _ => one_mem _⟩
  zero_mem' := ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _⟩
theorem mem_BS_iff_mem_B (w : Option (T.I × k)) (f : M.F) : f ∈ Φ.RegionSubring w ↔ f ∈ Φ.B w := Iff.rfl
theorem const_mem_directionRing (w : Option (T.I × k)) {a : K} (ha : a ∈ O) : M.κ a ∈ Φ.B w :=
  ⟨fun P _ => P.2.1 a, fun δ _ => ((Φ.ga δ.1).1 a).2 ha⟩
theorem dw_eq_of_en_eq {δ ε : Φ.GaussFamilyDirection} (h : Φ.en δ = Φ.en ε) : Φ.dw δ = Φ.dw ε := by
  unfold Fa.en at h; unfold Fa.dw; rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
theorem dw_eq_rd_of_en_eq {δ : Φ.GaussFamilyDirection} {j : T.I} {ξ : Option k} (h : Φ.en δ = (j, ξ)) : Φ.dw δ = rd π T j ξ := by
  unfold Fa.en at h; unfold Fa.dw; rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
theorem ed_refl (δ : Φ.GaussFamilyDirection) : Φ.AreEdgeDirections δ δ := ⟨rfl, fun _ _ => rfl⟩
variable {Φ}
theorem Fa.AreEdgeDirections.symm {δ ε : Φ.GaussFamilyDirection} (h : Φ.AreEdgeDirections δ ε) : Φ.AreEdgeDirections ε δ := ⟨h.1.symm, fun f hf => (h.2 f (h.1 ▸ hf)).symm⟩
theorem Fa.AreEdgeDirections.trans {δ ε ζ : Φ.GaussFamilyDirection} (h : Φ.AreEdgeDirections δ ε) (h' : Φ.AreEdgeDirections ε ζ) : Φ.AreEdgeDirections δ ζ :=
  ⟨h.1.trans h'.1, fun f hf => (h.2 f hf).trans (h'.2 f (h.1 ▸ hf))⟩
theorem Fa.SpecializesToDirection.ed {P : M.FunctionFieldPlace} {δ ε : Φ.GaussFamilyDirection} (h : Φ.SpecializesToDirection P δ) (h' : Φ.AreEdgeDirections δ ε) : Φ.SpecializesToDirection P ε :=
  ⟨h'.1 ▸ h.1, fun f hf => (h.2 f (h'.1 ▸ hf)).trans (h'.2 f (h'.1 ▸ hf))⟩
theorem Fa.SpecializesToDirection.edge_of₂ (hu : ∀ x, ∃! w, In O π T w x) {P : M.FunctionFieldPlace} {δ ε : Φ.GaussFamilyDirection} (h : Φ.SpecializesToDirection P δ) (h' : Φ.SpecializesToDirection P ε) : Φ.AreEdgeDirections δ ε := by
  have e := (hu _).unique h.1 h'.1
  exact ⟨e, fun f hf => (h.2 f hf).symm.trans (h'.2 f (e ▸ hf))⟩
theorem ed_class_eq_iff {δ ε : Φ.GaussFamilyDirection} : {ζ | Φ.AreEdgeDirections ζ δ} = {ζ | Φ.AreEdgeDirections ζ ε} ↔ Φ.AreEdgeDirections δ ε :=
  ⟨fun h => (show δ ∈ {ζ | Φ.AreEdgeDirections ζ ε} from h ▸ ed_refl Φ δ), fun h => Set.ext fun _ => ⟨fun a => a.trans h, fun a => a.trans h.symm⟩⟩
theorem ends_of_region_of_rd_eq {j l : T.I} {ξ η : Option k} (hs : ∀ j l, rd π T j none = rd π T l none → j = l) (h : rd π T j ξ = rd π T l η) :
    (j, ξ) = (l, η) ∨ (IsAnnulusDirection π T (rd π T j ξ) ∧ ((ξ = none ∧ η ≠ none ∧ l = T.pa j) ∨ (η = none ∧ ξ ≠ none ∧ j = T.pa l))) := by
  cases ξ with
  | none => cases η with
    | none => exact .inl (by rw [hs j l h])
    | some η =>
      by_cases ho : j = T.o
      · simp [rd, ho] at h
      · exact .inr ⟨⟨j, ho, rfl⟩, .inl ⟨rfl, by simp, by simp [rd, ho] at h; exact h.1.symm⟩⟩
  | some ξ => cases η with
    | none =>
      by_cases ho : l = T.o
      · simp [rd, ho] at h
      · exact .inr ⟨⟨l, ho, h⟩, .inr ⟨rfl, by simp, by simp [rd, ho] at h; exact h.1⟩⟩
    | some η => simp [rd] at h; simp [h]
theorem exists_rd_eq (w : Option (T.I × k)) : ∃ j ξ, rd π T j ξ = w := by
  cases w with
  | none => exact ⟨T.o, none, by simp [rd]⟩
  | some w => exact ⟨w.1, some w.2, rfl⟩
theorem finite_rd_fibre (w : Option (T.I × k)) : {d : T.I × Option k | rd π T d.1 d.2 = w}.Finite := by
  refine ((Set.finite_univ (α := T.I)).prod ((Set.finite_singleton (w.map Prod.snd)).insert none)).subset ?_
  rintro ⟨j, _ | ξ⟩ h
  · simp
  · simp only [rd, Set.mem_setOf_eq] at h; simp [← h]
theorem finite_setOf_An : {w | IsAnnulusDirection π T w}.Finite :=
  (Set.finite_range fun j => rd π T j none).subset fun _ ⟨j, _, h⟩ => ⟨j, h.symm⟩
end
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
theorem functionField_deg_pos (M : CoordinatisedFunctionField k) : 0 < M.deg := Module.finrank_pos
theorem exists_place_over_point₄ (hN : FunctionAndNormValues₂) (M : CoordinatisedFunctionField k) (x : Option k) : ∃ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x := by
  by_contra h
  push Not at h
  have := ((hN k M).2 x).2.1
  have d := functionField_deg_pos M
  simp [h] at this
  omega
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {M : CoordinatisedFunctionField K} (Φ : Fa O π M T.c T.ρ)
theorem mem_R_of_mem_B_rd (hN : FunctionAndNormValues₂) {f : M.F} {v : Φ.V} {ξ : Option k} (hf : f ∈ Φ.B (rd π T (Φ.i v) ξ)) : f ∈ Φ.R v := by
  obtain ⟨P, hP⟩ := exists_place_over_point₄ hN (Φ.F v) ξ
  exact hf.2 ⟨v, P⟩ (by unfold Fa.dw; rw [hP])
theorem finite_setOf_xp_mem (hN : FunctionAndNormValues₂) {S : Set (Option k)} (hS : S.Finite) : {δ : Φ.GaussFamilyDirection | CoordinatisedFunctionField.xp δ.2 ∈ S}.Finite := by
  refine (Set.finite_iUnion fun v : Φ.V => (hS.biUnion fun ξ _ => ((hN k (Φ.F v)).2 ξ).1).image (Sigma.mk v)).subset ?_
  rintro ⟨v, P⟩ h
  exact Set.mem_iUnion.2 ⟨v, P, Set.mem_biUnion h rfl, rfl⟩
theorem finite_dw_fibre (hN : FunctionAndNormValues₂) (w : Option (T.I × k)) : {δ : Φ.GaussFamilyDirection | Φ.dw δ = w}.Finite :=
  (finite_setOf_xp_mem Φ hN ((finite_rd_fibre (π := π) w).image Prod.snd)).subset fun δ h => ⟨Φ.en δ, h, rfl⟩
theorem finite_setOf_dw_mem (hN : FunctionAndNormValues₂) {L : Set (Option (T.I × k))} (hL : L.Finite) : {δ : Φ.GaussFamilyDirection | Φ.dw δ ∈ L}.Finite :=
  (hL.biUnion fun w _ => finite_dw_fibre Φ hN w).subset fun _ h => Set.mem_biUnion h rfl
theorem ch_const_eq_residue (hN : FunctionAndNormValues₂) (δ : Φ.GaussFamilyDirection) {a : K} (ha : a ∈ O) : Φ.ch δ (M.κ a) = π a := by
  unfold Fa.ch; rw [Φ.cs _ a ha]; exact ((hN k _).1 δ.2).2.2 _
def Fa.chH (hN : FunctionAndNormValues₂) (δ : Φ.GaussFamilyDirection) {w : Option (T.I × k)} (hw : Φ.dw δ = w) (h : ∀ f ∈ Φ.B w, Φ.r δ.1 f ∈ δ.2.1) : Φ.RegionSubring w →+* k where
  toFun f := Φ.ch δ f
  map_one' := by
    show CoordinatisedFunctionField.ev δ.2 (Φ.r δ.1 1) = 1
    rw [(Φ.rs _).one, ((hN k _).1 δ.2).1.one]
  map_zero' := by
    show CoordinatisedFunctionField.ev δ.2 (Φ.r δ.1 0) = 0
    rw [(Φ.rs _).zero, ((hN k _).1 δ.2).1.zero]
  map_add' a b := by
    show CoordinatisedFunctionField.ev δ.2 (Φ.r δ.1 (a + b)) = _
    rw [(Φ.rs _).add _ (a.2.2 δ hw) _ (b.2.2 δ hw), ((hN k _).1 δ.2).1.add _ (h _ a.2) _ (h _ b.2)]; rfl
  map_mul' a b := by
    show CoordinatisedFunctionField.ev δ.2 (Φ.r δ.1 (a * b)) = _
    rw [(Φ.rs _).mul _ (a.2.2 δ hw) _ (b.2.2 δ hw), ((hN k _).1 δ.2).1.mul _ (h _ a.2) _ (h _ b.2)]; rfl
def Fa.evH (hN : FunctionAndNormValues₂) (hπ : IsResidueMap₂ O π) (P : M.FunctionFieldPlace) {w : Option (T.I × k)} (hw : In O π T w (CoordinatisedFunctionField.xp P)) (h : ∀ f ∈ Φ.B w, CoordinatisedFunctionField.ev P f ∈ O) : Φ.RegionSubring w →+* k where
  toFun f := π (CoordinatisedFunctionField.ev P f)
  map_one' := by
    show π (CoordinatisedFunctionField.ev P 1) = 1
    rw [((hN K _).1 P).1.one, hπ.one]
  map_zero' := by
    show π (CoordinatisedFunctionField.ev P 0) = 0
    rw [((hN K _).1 P).1.zero, hπ.zero]
  map_add' a b := by
    show π (CoordinatisedFunctionField.ev P (a + b)) = _
    rw [((hN K _).1 P).1.add _ (a.2.1 P hw) _ (b.2.1 P hw), hπ.add _ (h _ a.2) _ (h _ b.2)]
  map_mul' a b := by
    show π (CoordinatisedFunctionField.ev P (a * b)) = _
    rw [((hN K _).1 P).1.mul _ (a.2.1 P hw) _ (b.2.1 P hw), hπ.mul _ (h _ a.2) _ (h _ b.2)]
end
end ProPGrothendieck.NodalCurveReduction
