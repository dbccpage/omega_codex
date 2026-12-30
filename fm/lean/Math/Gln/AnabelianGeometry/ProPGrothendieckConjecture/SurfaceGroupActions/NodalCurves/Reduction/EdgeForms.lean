import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k}

theorem frm_ord {P : M.FunctionFieldPlace} {b : k} (h : CoordinatisedFunctionField.xp P = none ∨ CoordinatisedFunctionField.xp P = some b) :
    ord P (M.x - M.κ b) = (if CoordinatisedFunctionField.xp P = none then -CoordinatisedFunctionField.e P else CoordinatisedFunctionField.e P) ∧ formOrder₂ P (1 : M.F) = ord P (M.x - M.κ b) - 1 := by
  rcases h with h | h
  · have h1 : M.x - M.κ b ∉ P.1 := fun hm => (xp_eq_none_iff_x_not_mem P).1 h (by simpa using P.1.add_mem _ _ hm (const_mem_place₂ P b))
    rw [mem_iff_ord] at h1
    have h2 := (ordw_dx_eq_ord_sub_one P (f := M.x - M.κ b) (by omega)).2
    rw [map_sub, dx_coordinate_eq_one, dx_const_eq_zero, sub_zero] at h2
    have h3 := ordw_one_of_xp_eq_none h
    rw [if_pos h]
    omega
  · rw [ordw_one_of_xp_eq_some h, e_some h, h]
    simp

theorem frm_mem {P : M.FunctionFieldPlace} {b : k} (h : CoordinatisedFunctionField.xp P = none ∨ CoordinatisedFunctionField.xp P = some b) (f : M.F) :
    f * (M.x - M.κ b) ∈ P.1 ↔ -1 ≤ formOrder₂ P f := by
  by_cases h0 : f = 0
  · simp [h0, ordw_zero_eq_zero]
  have h1 := ordw_mul_eq_ord_add_ordw P h0 (one_ne_zero (α := M.F))
  rw [mul_one, (frm_ord h).2] at h1
  rw [mem_iff_ord, ord_mul P h0 (x_sub_const_ne_zero b)]
  omega

theorem frm_reg {P : M.FunctionFieldPlace} (hx : M.x ∈ P.1) (he : CoordinatisedFunctionField.e P = 1) {f : M.F} (hf : 0 ≤ formOrder₂ P f) : f ∈ P.1 := by
  by_cases h0 : f = 0
  · simp [h0]
  have h1 := ordw_mul_eq_ord_add_ordw P h0 (one_ne_zero (α := M.F))
  rw [mul_one, ordw_one_of_xp_eq_some ((xp_eq_some_iff_mem_and_ev_eq P _).2 ⟨hx, rfl⟩)] at h1
  rw [mem_iff_ord]
  omega

theorem frm_res {P : M.FunctionFieldPlace} {b : k} (h : CoordinatisedFunctionField.xp P = none ∨ CoordinatisedFunctionField.xp P = some b) {f : M.F} (hf : f * (M.x - M.κ b) ∈ P.1) :
    placeResidue P f = CoordinatisedFunctionField.ev P (f * (M.x - M.κ b)) * ((if CoordinatisedFunctionField.xp P = none then -CoordinatisedFunctionField.e P else CoordinatisedFunctionField.e P : ℤ) : k) := by
  have h1 := res_mul_dlog_eq_ev_mul_ord P hf (x_sub_const_ne_zero b)
  rw [map_sub, dx_coordinate_eq_one, dx_const_eq_zero, sub_zero, (frm_ord h).1, mul_one_div, mul_div_cancel_right₀ _ (x_sub_const_ne_zero b)] at h1
  exact h1
end
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {B : Finset K}

def isSolePointInEndDiscs (O : ValuationSubring K) (π : K → k) (T : DiscTree₂ K) (B : Finset K) (w : Option (T.I × k)) (b : K) : Prop :=
  (∀ j ξ, rd π T j ξ = w → (b - T.c j) / T.ρ j ∈ O) ∧ ∀ b' ∈ B, In O π T w (some b') → b' = b
def isSolePointWithEndsDirected (O : ValuationSubring K) (π : K → k) (T : DiscTree₂ K) (B : Finset K) (w : Option (T.I × k)) (b : K) : Prop :=
  isSolePointInEndDiscs O π T B w b ∧ ∀ j ξ, rd π T j ξ = w → ξ = none ∨ ξ = some (π ((b - T.c j) / T.ρ j))

theorem frm_out (hT : IsTreeOfFinset O π T B) (j : T.I) : isSolePointWithEndsDirected O π T B (rd π T j none) (T.c j) := by
  have key : ∀ l ξ, rd π T l ξ = rd π T j none → (T.c j - T.c l) / T.ρ l ∈ O ∧ (ξ = none ∨ ξ = some (π ((T.c j - T.c l) / T.ρ l))) := by
    rintro l (_ | ξ) h
    · rw [hT.sb l j h]; simp
    · by_cases ho : j = T.o
      · simp [rd, ho] at h
      · simp only [rd, if_neg ho, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨(hT.up j ho).2, .inr rfl⟩
  exact ⟨⟨fun l ξ h => (key l ξ h).1, fun b hb h => (hT.lv b hb j h).elim⟩, fun l ξ h => (key l ξ h).2⟩

theorem frm_one {i j : T.I} {ξ : k} {η : Option k} (hA : ¬ IsAnnulusDirection π T (some (i, ξ))) (h : rd π T j η = some (i, ξ)) : j = i ∧ η = some ξ := by
  cases η with
  | none =>
    by_cases ho : j = T.o
    · simp [rd, ho] at h
    · exact (hA ⟨j, ho, h.symm⟩).elim
  | some η => simpa [rd] using h

theorem frm_root : rd π T T.o none = none := by simp [rd]

theorem isSolePointWithEndsDirected_of_edge_condition {w : Option (T.I × k)} {x : K} (h : Ce O π T B w (some x)) : isSolePointWithEndsDirected O π T B w x := by
  obtain ⟨hA, hI, hn, hb⟩ := h
  cases w with
  | none => simp at hn
  | some w =>
    obtain ⟨i, ξ⟩ := w
    have h1 := hI.1
    simp only [cl] at h1
    split_ifs at h1 with h2
    refine ⟨⟨fun j η h => ?_, fun b hb' h => (Option.some.inj (hb b hb' h)).symm⟩, fun j η h => ?_⟩
    · rw [(frm_one hA h).1]; exact h2
    · rw [(frm_one hA h).1, (frm_one hA h).2, h1]; exact .inr rfl

theorem direction_eq_none_of_infinity_mem {w : Option (T.I × k)} (h : In O π T w none) : w = none := by
  cases w with
  | none => rfl
  | some w => simp [In, cl] at h

theorem frm_ce' (hT : IsTreeOfFinset O π T B) {w : Option (T.I × k)} {x : Option K} (h : Ce O π T B w x) : ∃ b, isSolePointWithEndsDirected O π T B w b ∧ (x = none ∨ x = some b) := by
  cases x with
  | none => exact ⟨T.c T.o, by rw [direction_eq_none_of_infinity_mem h.2.1, ← frm_root (π := π)]; exact frm_out hT _, .inl rfl⟩
  | some x => exact ⟨x, isSolePointWithEndsDirected_of_edge_condition h, .inr rfl⟩

theorem exists_isSolePointInEndDiscs (hT : IsTreeOfFinset O π T B) (w : Option (T.I × k)) : ∃ b ∈ B, isSolePointInEndDiscs O π T B w b := by
  by_cases hA : IsAnnulusDirection π T w
  · obtain ⟨j, -, rfl⟩ := hA
    exact ⟨_, (hT.ne j).2, (frm_out hT j).1⟩
  cases w with
  | none => exact ⟨_, (hT.ne T.o).2, by rw [← frm_root (π := π)]; exact (frm_out hT _).1⟩
  | some w =>
    by_cases hb : ∃ b ∈ B, In O π T (some w) (some b)
    · obtain ⟨b, hb, h⟩ := hb
      exact ⟨b, hb, (isSolePointWithEndsDirected_of_edge_condition ⟨hA, h, by simp, fun b' hb' h' => by rw [hT.one _ b hb b' hb' h h']⟩).1⟩
    · refine ⟨_, (hT.ne w.1).2, fun j η h => ?_, fun b' hb' h' => (hb ⟨b', hb', h'⟩).elim⟩
      rw [(frm_one hA h).1]; simp

variable {M : CoordinatisedFunctionField K} (Φ : Fa O π M T.c T.ρ)
theorem frm_end (hT : IsTreeOfFinset O π T B) {f : M.F} {v : Φ.V} (hf : Φ.fm f v ∈ Φ.R v) {b : K} (hb : (b - T.c (Φ.i v)) / T.ρ (Φ.i v) ∈ O) :
    f * (M.x - M.κ b) ∈ Φ.R v ∧ Φ.r v (f * (M.x - M.κ b)) = Φ.r v (Φ.fm f v) * ((Φ.F v).x - (Φ.F v).κ (π ((b - T.c (Φ.i v)) / T.ρ (Φ.i v)))) := by
  have hρ : M.κ (T.ρ (Φ.i v)) ≠ 0 := (map_ne_zero _).2 (hT.ne _).1
  have e : f * (M.x - M.κ b) = Φ.fm f v * ((M.x - M.κ (T.c (Φ.i v))) / M.κ (T.ρ (Φ.i v)) - M.κ ((b - T.c (Φ.i v)) / T.ρ (Φ.i v))) := by
    unfold Fa.fm
    rw [map_div₀, map_sub]
    field_simp
    ring
  have h1 : (M.x - M.κ (T.c (Φ.i v))) / M.κ (T.ρ (Φ.i v)) ∈ Φ.R v := by
    have := (Φ.ga v).2 0 O.zero_mem
    rw [map_zero, sub_zero] at this
    exact ((Φ.R v).valuation_le_one_iff _).1 this.le
  have h2 := ((Φ.ga v).1 _).2 hb
  rw [e]
  exact ⟨mul_mem hf (sub_mem h1 h2), by rw [(Φ.rs v).mul _ hf _ (sub_mem h1 h2), (Φ.rs v).sub h1 h2, Φ.tx, Φ.cs v _ hb]⟩
end

theorem frm_of_nrm_ga1_reg_chr_cnt : FunctionAndNormValues₂ → GaussValueGroupApproximation → RegionValuesAndResidues → CharacterMultisetStatement → ReductionCountFormula → LogarithmicFormsReduce := by
  intro _ _ hR hC hN K _ _ _ k _ _ _ O π hπ T B M Φ hT hE f hf hv
  obtain ⟨hu, hR⟩ := hR K k O π hπ T B hT
  obtain ⟨c1, -, c3⟩ := hC K k O π hπ T B M Φ hT hE
  obtain ⟨n1, n2, -⟩ := hN K k O π hπ T B M Φ hT hE
  have hOf : ∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.LiesOutside P B → f ∈ P.1 := fun P h => frm_reg h.1 (hE P h) (by simpa [h] using hf P)
  have hm : ∀ P : M.FunctionFieldPlace, -1 ≤ formOrder₂ P f := fun P => by have := hf P; split_ifs at this <;> omega
  have mem : ∀ w b, isSolePointInEndDiscs O π T B w b → f * (M.x - M.κ b) ∈ Φ.B w := by
    intro w b h
    refine ⟨fun P hP => ?_, fun δ hδ => (frm_end Φ hT (hv δ.1) (h.1 _ _ hδ)).1⟩
    by_cases ho : CoordinatisedFunctionField.LiesOutside P B
    · exact mul_mem (hOf P ho) (sub_mem ho.1 (const_mem_place₂ P b))
    refine (frm_mem ?_ f).2 (hm P)
    by_cases hx : M.x ∈ P.1
    · have hp := (xp_eq_some_iff_mem_and_ev_eq P _).2 ⟨hx, rfl⟩
      have hB : CoordinatisedFunctionField.ev P M.x ∈ B := by_contra fun hn => ho ⟨hx, hn⟩
      rw [hp] at hP ⊢
      exact .inr (by rw [h.2 _ hB hP])
    · exact .inl ((xp_eq_none_iff_x_not_mem P).2 hx)
  have res : ∀ (δ : Φ.GaussFamilyDirection) b, isSolePointWithEndsDirected O π T B (Φ.dw δ) b → -1 ≤ formOrder₂ δ.2 (Φ.r δ.1 (Φ.fm f δ.1)) ∧
      placeResidue δ.2 (Φ.r δ.1 (Φ.fm f δ.1)) = Φ.ch δ (f * (M.x - M.κ b)) * ((if CoordinatisedFunctionField.xp δ.2 = none then -CoordinatisedFunctionField.e δ.2 else CoordinatisedFunctionField.e δ.2 : ℤ) : k) := by
    intro δ b h
    have h1 := (frm_end Φ hT (hv δ.1) (h.1.1 _ _ rfl)).2
    have h2 := (c1 _ _ (mem _ b h.1)).2 δ rfl
    have h3 := h.2 _ _ rfl
    unfold Fa.ch
    rw [h1] at h2 ⊢
    exact ⟨(frm_mem h3 _).1 h2, frm_res h3 h2⟩
  have ex : ∀ w, ∃ b, isSolePointWithEndsDirected O π T B w b := by
    intro w
    by_cases hA : IsAnnulusDirection π T w
    · obtain ⟨j, -, rfl⟩ := hA
      exact ⟨_, frm_out hT j⟩
    · obtain ⟨x, hx⟩ := (hR w).2.1 hA
      obtain ⟨b, hb, -⟩ := frm_ce' hT hx
      exact ⟨b, hb⟩
  have ee : ∀ δ : Φ.GaussFamilyDirection, ∀ x, In O π T (Φ.dw δ) x → ∑ᶠ (P : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ), CoordinatisedFunctionField.e P = CoordinatisedFunctionField.e δ.2 := by
    intro δ x hx
    have : ∀ ε : Φ.GaussFamilyDirection, (Φ.en ε = Φ.en δ ∧ Φ.AreEdgeDirections ε δ) = (ε = δ) := fun ε =>
      propext ⟨fun h => n1 _ _ h.1 h.2, fun h => h ▸ ⟨rfl, ed_refl Φ _⟩⟩
    rw [(c3 δ).2 x hx]
    simp only [this]
    exact finsum_cond_eq_left
  refine ⟨fun P hP => ?_, fun δ => ⟨?_, fun ε hne hd => ?_, fun P hce hs => ?_⟩⟩
  · obtain ⟨w, hw, -⟩ := hu (CoordinatisedFunctionField.xp P)
    obtain ⟨b, hb, h⟩ := exists_isSolePointInEndDiscs hT w
    have := (c1 _ _ (mem w b h)).1 P hw
    rw [place_ev_mul₂ P (hOf P hP) (sub_mem hP.1 (const_mem_place₂ P b)), place_ev_sub₂ P hP.1 (const_mem_place₂ P b), place_ev_const] at this
    exact ⟨b, hb, this⟩
  · obtain ⟨b, hb⟩ := ex (Φ.dw δ)
    exact (res δ b hb).1
  · obtain ⟨b, hb⟩ := ex (Φ.dw δ)
    obtain ⟨x, hx⟩ := (hR (Φ.dw δ)).1
    have he : CoordinatisedFunctionField.e ε.2 = CoordinatisedFunctionField.e δ.2 := by
      rw [← ee δ x hx, ← ee ε x (hd.1 ▸ hx)]
      have : ∀ P : M.FunctionFieldPlace, Φ.SpecializesToDirection P ε = Φ.SpecializesToDirection P δ := fun P => propext ⟨fun h => h.ed hd.symm, fun h => h.ed hd⟩
      simp only [this]
    rw [(res δ b hb).2, (res ε b (hd.1 ▸ hb)).2, ← hd.2 _ (mem _ b hb.1), he]
    rcases ends_of_region_of_rd_eq hT.sb hd.1 with h | ⟨-, ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩⟩
    · exact (hne (n1 _ _ h hd)).elim
    · rw [if_pos h1, if_neg h2]; push_cast; ring
    · rw [if_pos h1, if_neg h2]; push_cast; ring
  · obtain ⟨b, hb, hx⟩ := frm_ce' hT hce
    have ha := mem _ b hb.1
    have he : CoordinatisedFunctionField.e P = CoordinatisedFunctionField.e δ.2 := by
      rw [← ee δ _ hs.1]
      have : ∀ Q : M.FunctionFieldPlace, (CoordinatisedFunctionField.xp Q = CoordinatisedFunctionField.xp P ∧ Φ.SpecializesToDirection Q δ) = (Q = P) := fun Q =>
        propext ⟨fun h => (n2 δ P Q hce h.1 hs h.2).symm, fun h => by rw [h]; exact ⟨rfl, hs⟩⟩
      simp only [this]
      exact finsum_cond_eq_left.symm
    have hn : CoordinatisedFunctionField.xp P = none ↔ CoordinatisedFunctionField.xp δ.2 = none := by
      constructor
      · intro h
        have h1 := direction_eq_none_of_infinity_mem (h ▸ hs.1)
        unfold Fa.dw at h1
        cases h2 : CoordinatisedFunctionField.xp δ.2 with
        | none => rfl
        | some ξ => rw [h2] at h1; simp [rd] at h1
      · intro h
        apply hce.2.2.1
        by_cases ho : Φ.i δ.1 = T.o
        · unfold Fa.dw; rw [h, ho]; exact frm_root
        · exact (hce.1 ⟨_, ho, by unfold Fa.dw; rw [h]⟩).elim
    have hO := (c1 _ _ ha).1 P hs.1
    rw [frm_res hx (ha.1 P hs.1), (res δ b hb).2]
    refine ⟨mul_mem hO (intCast_mem _ _), ?_⟩
    rw [hπ.mul _ hO _ (intCast_mem _ _), hπ.int, hs.2 _ ha, he]
    simp only [hn]

end ProPGrothendieck.NodalCurveReduction
