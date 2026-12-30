import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.TaylorShifts.NormsAndDerivations

open Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.N
variable {q n n' g r : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] {Y : Amb q n g κ} {Y' : Amb q n' g κ}
section
variable (h : Y.Ok)
include h
theorem base_subring_le_chart_subring (s) : Y.X.L ≤ Y.X.B s := fun _ hx => (h.gen s).1 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inl hx))
theorem uB {s i} (hi : i ∈ s) (j) : Y.X.u i j ∈ Y.X.B s := (h.gen s).1 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨i, hi, j, rfl⟩))
theorem chart_subring_le_extended_chart_subring (s) : Y.X.B s ≤ Y.X.G s := fun _ hx => (h.gen s).2 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inl hx))
theorem pG {s i} (hi : i ∈ s) (k) : Y.X.ph i k ∈ Y.X.G s := (h.gen s).2 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨i, hi, k, rfl⟩))
theorem BB {s s'} (hs : s ⊆ s') : Y.X.B s ≤ Y.X.B s' := by
  rw [(h.gen s).1, (h.gen s').1]
  exact closure_mono (Subring.closure_mono (Set.union_subset_union_right _ fun _ ⟨i, a, b⟩ => ⟨i, hs a, b⟩))
theorem ne : (Set.univ : Set κ).Nonempty := h.rules.1.coc.1.elim fun i => ⟨i, trivial⟩
theorem nB {s x} (hx : x ∈ Y.X.B s) : ‖x‖ ≤ 1 := (h.sat.2 _ (ne h)).1.2.1 _ (BB h (Set.subset_univ s) hx)
theorem nu (i j) : ‖Y.X.u i j‖ ≤ 1 := nB h (uB h (Set.mem_univ i) j)
theorem np (i k) : ‖Y.X.ph i k‖ ≤ 1 := (h.sat.2 _ (ne h)).2.1.2.1 _ (pG h (Set.mem_univ i) k)
theorem uinv (i j) : Y.X.u i j * Y.X.u j i = 1 := by rw [h.rules.1.coc.2.2, h.rules.1.coc.2.1]
theorem clB (s) : IsClosed (Y.X.B s : Set Y.A) := (h.gen s).1 ▸ isClosed_closure
theorem clG (s) : IsClosed (Y.X.G s : Set Y.A) := (h.gen s).2 ▸ isClosed_closure
theorem isTwistedDerivation_id (s) : IsTwistedDerivation (.id _) (.id _) (Y.X.d s : Y.A →+ Y.A) := tw_der _ fun x => (h.bd x).1 s
theorem dwB {s x} (hx : x ∈ Y.X.B s) (k) : Y.X.d (wi k) x = 0 :=
  (isTwistedDerivation_id h _).cl0 (h.gen s).1 (by
    rintro x (hx | ⟨i, -, j, rfl⟩)
    exacts [h.rules.1.base.1 _ x hx, (h.rules.1.du i j k).1]) hx
theorem dB {s x} (hx : x ∈ Y.X.B s) (t) : Y.X.d t x ∈ Y.X.B s := by
  refine fcases (fun t => Y.X.d t x ∈ Y.X.B s) (fun k => ?_) (fun k => dwB h hx k ▸ zero_mem _) t
  refine (isTwistedDerivation_id h _).cl (Y.X.B s).toAddSubgroup (clB h s) (h.gen s).1 (fun x a y b => ⟨(Y.X.B s).mul_mem a b, (Y.X.B s).mul_mem a b⟩) ?_ hx
  rintro x (hx | ⟨i, hi, j, rfl⟩)
  · exact (h.rules.1.base.1 _ x hx).symm ▸ (zero_mem _ : (0 : Y.A) ∈ Y.X.B s)
  · exact BB h (by simpa) (h.rules.1.du i j k).2.2
theorem derivation_primitive_mem_chart (i k t) : Y.X.d t (Y.X.ph i k) ∈ Y.X.B {i} :=
  fcases (fun t => Y.X.d t (Y.X.ph i k) ∈ Y.X.B {i}) (fun l => (h.rules.1.dph i l k).2.2)
    (fun l => by rw [(h.rules.1.dph i l k).1]; split_ifs <;> simp) t
theorem dG {s x} (hx : x ∈ Y.X.G s) (t) : Y.X.d t x ∈ Y.X.G s := by
  refine (isTwistedDerivation_id h _).cl (Y.X.G s).toAddSubgroup (clG h s) (h.gen s).2 (fun x a y b => ⟨(Y.X.G s).mul_mem a b, (Y.X.G s).mul_mem a b⟩) ?_ hx
  rintro x (hx | ⟨i, hi, j, rfl⟩)
  · exact chart_subring_le_extended_chart_subring h s (dB h hx t)
  · exact chart_subring_le_extended_chart_subring h s (BB h (by simpa) (derivation_primitive_mem_chart h i j t))
theorem phB (i j k) : Y.X.ph j k - Y.X.ph i k ∈ Y.X.B {i, j} := by
  have : Y.X.ph j k - Y.X.ph i k = Y.X.u j i * Y.X.d (zi k) (Y.X.u i j) := by
    rw [(h.rules.1.du i j k).2.1, ← mul_assoc, uinv h, one_mul]
  rw [this]
  exact mul_mem (uB h (by simp) _) (dB h (uB h (by simp) _) _)
theorem tw_zero {F F' : Amb.Hm Y Y'} {η} (H : IsTwistedDerivation F F' η) (i) (hL : ∀ x ∈ Y.X.L, η x = 0) (hu : ∀ j, η (Y.X.u i j) = 0)
    (hp : ∀ k, η (Y.X.ph i k) = 0) (x) : η x = 0 := by
  have h1 : ∀ x ∈ Y.X.B Set.univ, η x = 0 := fun x => H.cl0 (h.gen _).1 (by
    rintro x (hx | ⟨j, -, k, rfl⟩)
    · exact hL x hx
    · rw [← h.rules.1.coc.2.2 j i k, H.2, hu, H.inv (uinv h j i) (hu j)]; simp)
  have h2 : ∀ x ∈ Y.X.G Set.univ, η x = 0 := fun x => H.cl0 (h.gen _).2 (by
    rintro x (hx | ⟨j, -, k, rfl⟩)
    · exact h1 x hx
    · simpa [hp] using h1 _ (BB h (Set.subset_univ _) (phB h i j k)))
  have := scale h η (c := 0) (fun x hx => (norm_eq_zero.2 (H.cl0 rfl (by
    rintro x (hx | ⟨-, w, hw, e⟩)
    exacts [h2 x hx, H.inv e (h1 w hw)]) (h.top x hx))).le) x
  simpa using this
end

def K2 (x : Y.A) : Prop := ‖x‖ ≤ 1 ∧ ∀ s k, Y.X.d s (Y.X.d (wi k) x) = 0
theorem k2B (h : Y.Ok) {s x} (hx : x ∈ Y.X.B s) : K2 x := ⟨nB h hx, fun s k => by rw [dwB h hx, map_zero]⟩
theorem k2p (h : Y.Ok) (i k) : K2 (Y.X.ph i k) := ⟨np h i k, fun s l => by rw [(h.rules.1.dph i l k).1]; split_ifs <;> simp⟩
theorem ball_le (h : Y.Ok) (S : Subring Y.A) (hS : IsClosed (S : Set Y.A)) (hK : ∀ x, K2 x → x ∈ S) {x} (hx : ‖x‖ ≤ 1) : x ∈ S := by
  refine Subring.topologicalClosure_minimal _ (Subring.closure_le.2 ?_) hS (h.top x hx)
  rintro x (hx | ⟨hx, w, hw, e⟩)
  · rw [(h.gen _).2] at hx
    refine Subring.topologicalClosure_minimal _ (Subring.closure_le.2 ?_) hS hx
    rintro x (hx | ⟨j, -, k, rfl⟩)
    exacts [hK x (k2B h hx), hK _ (k2p h j k)]
  · exact hK x ⟨hx, fun s k => by rw [show Y.X.d (wi k) x = 0 from (isTwistedDerivation_id h _).inv e (dwB h hw k), map_zero]⟩
theorem mon_le (h : Y.Ok) (a x) : ‖mon (fun s => Y.X.d s) a x‖ ≤ ‖x‖ :=
  mon_mem (‖·‖ ≤ ‖x‖) (fun s y hy => ((h.bd y).1 s).trans hy) a le_rfl
theorem k2_le (h : Y.Ok) (h' : Y'.Ok) {F : Amb.Hm Y Y'} (hF : ∀ x, ‖F x‖ ≤ ‖x‖) {t ρ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ qi q) (ht : ∀ k, ‖t (zi k)‖ ≤ ρ)
    {x} (hx : K2 x) {a : Fin (g + g) → ℕ} (h2 : 2 ≤ ∑ s, a s) {j m : ℕ} (hs : j + (m + (∑ s, a s - 1) / 2) ≤ ∑ s, a s) :
    ‖tm Y.X.d F t x a‖ ≤ ρ ^ j * qi q ^ m := by
  by_cases e : ∀ k, a (wi k) = 0
  · exact norm_mul_le_of_le_one_right (dp_le h' h0 hρ (fcases _ (fun k _ => ht k) fun k z => absurd (e k) z) hs) ((hF _).trans ((mon_le h a x).trans hx.1))
  · obtain ⟨k, hk⟩ := not_forall.1 e
    obtain ⟨a, rfl⟩ := split hk
    rw [sum_succ] at h2
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := a) (by omega)
    rw [tm, mon_succ h.rules.1.com.1, mon_kill h.rules.1.com.1 (by simp) hs (hx.2 s k), map_zero, mul_zero, norm_zero]
    exact mul_nonneg (pow_nonneg h0 _) (qp0 _)
theorem low {a : Fin r → ℕ} (h : ¬2 ≤ ∑ s, a s) : a = 0 ∨ ∃ s, a = Pi.single s 1 := by
  induction a using ind with
  | h0 => exact .inl rfl
  | h1 a s _ =>
    rw [sum_succ] at h
    exact .inr ⟨s, by rw [show a = 0 from funext fun s => Finset.sum_eq_zero_iff.1 (show ∑ s, a s = 0 by omega) s (Finset.mem_univ s), zero_add]⟩
theorem fin_low (r m : ℕ) : {a : Fin r → ℕ | ∑ s, a s ≤ m}.Finite :=
  (Set.finite_Iic (fun _ => m)).subset fun a ha s => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans ha

def wt (q g : ℕ) [Fact q.Prime] : Fin (g + g) → ℚ_[q] := Fin.addCases (fun _ => q) fun _ => 1
def nw (q : ℕ) [Fact q.Prime] (a : Fin (g + g) → ℕ) : ℝ := ‖((∏ s, (a s).factorial : ℕ) : ℚ_[q])⁻¹ * ∏ s, wt q g s ^ a s‖
def t0 (Y : Amb q n g κ) (s : Fin (g + g)) : Y.A := algebraMap ℚ_[q] _ (wt q g s)
abbrev E0 (x : Y.A) := tm Y.X.d (.id _) (t0 Y) x
omit [Fintype κ] in
theorem nE0 (x : Y.A) (a) : ‖E0 x a‖ = nw q a * ‖mon (fun s => Y.X.d s) a x‖ := by
  simp only [E0, tm, Amb.dp, t0, ← map_pow, ← map_prod, smul_mul_assoc, ← Algebra.smul_def, smul_smul, norm_smul, nw, RingHom.id_apply]
theorem norm_dividedPower_le (h : Y.Ok) {t : Fin (g + g) → Y.A} (ht : Amb.Sml t) (a) : ‖Y.dp t a‖ ≤ nw q a := by
  haveI : NormOneClass Y.A := ⟨h.odd.2.1⟩
  rw [Amb.dp, nw, norm_smul, norm_mul, norm_prod (α := ℚ_[q])]
  refine mul_le_mul_of_nonneg_left ((Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun s _ => ?_)) (norm_nonneg _)
  rw [norm_pow (wt q g s)]
  refine (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (fcases (fun s => ‖t s‖ ≤ ‖wt q g s‖) (fun k => ?_) (fun k => ?_) s) _)
  · rw [wt, Fin.addCases_left, Padic.norm_p]; exact h.odd.2.2 _ (ht.2 k)
  · rw [wt, Fin.addCases_right, norm_one]; exact (norm_le_pi_norm t _).trans ht.1
def TaylorTermOperator (Y : Amb q n g κ) (a : Fin (g + g) → ℕ) : Y.A →+ Y.A := .mk' (E0 · a) fun x y => taylorTerm_add _ _ _ x y a
section
variable (h : Y.Ok)
include h
theorem t0z (k) : ‖t0 Y (zi k)‖ ≤ qi q := by rw [t0, norm_algebraMap, h.odd.2.1, wt, Fin.addCases_left, Padic.norm_p, mul_one]
theorem k2E {x : Y.A} (hx : K2 x) (a) : ‖E0 x a‖ ≤ 1 := by
  by_cases h2 : 2 ≤ ∑ s, a s
  · simpa using k2_le h h (F := .id _) (fun _ => le_rfl) qi0.le le_rfl (t0z h) hx h2 (j := 0) (m := 0) (by omega)
  · rcases low h2 with rfl | ⟨s, rfl⟩
    · rw [E0, taylorTerm_zero]; exact hx.1
    · rw [E0, taylorTerm_single _ _ h.rules.1.com.1]
      refine nml (fcases (fun s => ‖t0 Y s‖ ≤ 1) (fun k => (t0z h k).trans qi1.le) (fun k => ?_) s) (((h.bd x).1 s).trans hx.1)
      rw [t0, wt, Fin.addCases_right, map_one, h.odd.2.1]
theorem E0_le (x : Y.A) (a) : ‖E0 x a‖ ≤ ‖x‖ := by
  let S : Subring Y.A := { (⨅ a, (bl Y.A zero_le_one).comap (TaylorTermOperator Y a) : AddSubgroup Y.A) with
    one_mem' := AddSubgroup.mem_iInf.2 (k2E h (k2B h (s := ∅) (one_mem _)))
    mul_mem' := fun {x y} hx hy => AddSubgroup.mem_iInf.2 fun a => by
      obtain ⟨a, rfl⟩ := Finsupp.equivFunOnFinite.surjective a
      exact (congrArg norm (taylorTerm_mul _ _ h.rules.1.com.1 x y a)).trans_le
        (nonarchimedean_norm_sum_le₂ zero_le_one fun p _ => nml (AddSubgroup.mem_iInf.1 hx _) (AddSubgroup.mem_iInf.1 hy _)) }
  have hS : IsClosed (S : Set Y.A) := by
    rw [show (S : Set Y.A) = _ from AddSubgroup.coe_iInf]
    exact isClosed_iInter fun a => (isClosed_normBall zero_le_one).preimage (AddMonoidHomClass.continuous_of_bound (TaylorTermOperator Y a) (nw q a) fun x =>
      (nE0 x a).trans_le (mul_le_mul_of_nonneg_left (mon_le h a x) (norm_nonneg _)))
  exact (scale h (TaylorTermOperator Y a) (fun x hx => AddSubgroup.mem_iInf.1 (ball_le h S hS (fun x hx => AddSubgroup.mem_iInf.2 (k2E h hx)) hx) a) x).trans_eq (one_mul _)
theorem E0_sum (x : Y.A) : Summable (E0 x) := by
  have hK : ∀ x : Y.A, K2 x → Summable (E0 x) := fun x hx => by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (qi1 (q := q))
    refine (fin_low _ (2 * m + 2)).subset fun a ha => show ∑ s, a s ≤ 2 * m + 2 from not_lt.1 fun z => ha (lt_of_le_of_lt ?_ hm)
    simpa using k2_le h h (F := .id _) (fun _ => le_rfl) qi0.le le_rfl (t0z h) hx (by omega) (j := 0) (m := m) (a := a) (by omega)
  let S : Subring Y.A :=
    { carrier := {x | Summable (E0 x)}
      one_mem' := hK _ (k2B h (s := ∅) (one_mem _))
      zero_mem' := hK _ (k2B h (s := ∅) (zero_mem _))
      mul_mem' := fun hx hy => (hs_mul _ _ h.rules.1.com.1 hx.hasSum hy.hasSum).summable
      add_mem' := fun {x y} hx hy => (Summable.add hx hy).congr fun a => ((TaylorTermOperator Y a).map_add x y).symm
      neg_mem' := fun {x} hx => (Summable.neg hx).congr fun a => ((TaylorTermOperator Y a).map_neg x).symm }
  have hS : IsClosed (S : Set Y.A) := isClosed_of_closure_subset fun x hx => by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_)
    obtain ⟨y, hy, e⟩ := Metric.mem_closure_iff.1 hx ε hε
    refine (NormedAddGroup.tendsto_nhds_zero.1 (Summable.tendsto_cofinite_zero hy) ε hε).mono fun a ha => ?_
    rw [← sub_add_cancel x y, E0, taylorTerm_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((E0_le h _ a).trans_lt (by rwa [← dist_eq_norm])) ha)
  rcases eq_or_ne x 0 with rfl | hx
  · exact S.zero_mem
  obtain ⟨c, y, hy, rfl⟩ := unit h hx
  exact (Summable.const_smul (c : ℚ_[q]) (ball_le h S hS hK hy.le)).congr fun a => (map_ratCast_smul (TaylorTermOperator Y a) ℚ_[q] ℚ_[q] c y).symm
end

end MumfordTateTateForms.LG.LevelRing.N
