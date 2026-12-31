import Gln.GaussianModel.FormsAsCovers.Cover.Defs

noncomputable section

namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules Lin.Sub Filter FormsAsCovers.Powers.Bands

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {I B : L.Sub Unit} {α : Z → ℝ} {δ : ℝ} {S : Set Site}

variable (c) in
structure IsCell (δ : ℝ) (T : Set Site) (k : L.Sub Unit) : Prop where
  alg : c.Alg k
  bdl : Bdl k
  on : On T k
  lt : rk k < 1
  ht_le : ht k ≤ 2 * δ * (1 - rk k)
  compl : ∃ Q, c.C Q ∧ On T Q ∧ rk (k ⊓ Q) = 0 ∧ rk k + rk Q = 1
  fair {I B : L.Sub Unit} : c.C I → c.C B → On Tᶜ B → (1 - rk k) * exc I B ≤ exc I (k ⊔ B)

theorem exists_excess_le_cells (F : Rules.Factor c.square) (p : IsProfile α) (i : c.C I) (b : c.C B) (o : On F.sitesᶜ B) (n : ℕ) :
    ∃ J, c.square.degree J = n * mass α ∧ exc I (F.van J ⊔ B) ≤ n * exc I (F.K α ⊔ B) := by
  induction n with
  | zero => exact ⟨0, by simp [exc]⟩
  | succ n h =>
    obtain ⟨J, d, l⟩ := h
    have a : c.Alg (F.K α) := F.alg_K α
    obtain ⟨y, ⟨v, add⟩, dI, dB⟩ := ((F.val_K.and (F.van_add_graph J)).and
      (((c.eventually_dom (c.alg_of_const i)).and (c.eventually_dom (c.alg_of_const b))).comap Subtype.val)).exists
    obtain ⟨dK, v⟩ : y.1.Dom (F.K α) ∧ y.1 (F.K α) = _ := v α p
    have e := y.1.emb.exc_apply_apply dI (Class.sup _ dK dB)
    rw [PHom.map_sup _ dK dB, y.1.map_const i, y.1.map_const b, v] at e
    refine ⟨J + c.square.graph y α, by rw [map_add, d, c.square.degree_graph y p]; push_cast; ring, ?_⟩
    grw [add α p, Rules.inf_sup_indep (F.indep (F.on_van _) o) (F.indep (F.on_van _) o), excess_inf_le₂, l, e]
    push_cast; linarith

variable (c) in
theorem exists_cells (count : S.Countable) (pos : 0 < δ) : ∃ (T : Set Site) (k : ℕ → L.Sub Unit), T.Countable ∧ Disjoint S T ∧ (∀ n, IsCell c δ T (k n)) ∧
    ∀ ⦃A P⦄, c.Alg A → On S A → c.C P → On S P → ∃ I, c.C I ∧ δ * exc I P = h0 ⊥ A δ - h0 ⊥ (A ⊓ P) δ ∧
      ∀ ε > 0, ∃ n, exc I (k n ⊔ A) ≤ ε * (1 - rk (k n)) := by
  obtain ⟨F, w, d⟩ := c.square.exists_factor_eq count one_pos
  rw [Nat.cast_one] at w
  obtain ⟨z, ez⟩ : ∃ z, Z.exp z = δ := ⟨Z.real δ.log, by simp [Flow.exp, Real.exp_log pos]⟩
  choose α whole diag using fun n : ℕ => ((c.square.frequently_thin one_pos).and_eventually (c.square.eventually_diagonal (Nat.one_div_pos_of_nat (n := n)))).exists
  choose m one using whole
  have le (n) : mass (α n) ≤ 1 := (le_mul_of_one_le_left (diag n).mass_pos.le (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun e => by simpa [e] using one n))).trans (one n).le
  have rK (n) : 1 - rk (c.tr z (F.K (α n))) = mass (α n) := by
    have := F.rk_K (diag n).thin.profile
    rw [w, max_eq_left (sub_nonneg.2 (le n))] at this
    rw [c.rk_tr]; linarith
  have a (n) : c.Alg (F.K (α n)) := F.alg_K _
  have move {I A} (n) (i : c.C I) (b : c.Alg A) : exc I (c.tr z (F.K (α n)) ⊔ c.tr z A) = exc I (F.K (α n) ⊔ A) := by
    rw [← (c.tr z).exc_apply_apply (c.alg_of_const i) (Class.sup _ (a n) b), PHom.map_sup _ (a n) b, c.tr_const i]
  refine ⟨F.sites, fun n => c.tr z (F.K (α n)), F.countable, d, fun n => ?_, fun A P x oA p oP => ?_⟩
  · have prof := (diag n).thin.profile; have m0 := (diag n).mass_pos
    obtain ⟨b, e⟩ : Bdl (c.tr z _) ∧ ht (c.tr z _) = _ := c.square.ht_tr (a n) (F.bundle_kernel_of_finite (diag n).fin) z
    refine ⟨c.alg_tr z (a n), b, c.square.on_tr (a n) (F.on_K _) z, by linarith [rK n], ?_, ⟨F.T (mass (α n)), F.const_T _, F.on_T _, ?_, ?_⟩, fun {I B} i b o => ?_⟩
    · have h := (F.bundle_kernel_inf_truncation (diag n).fin le_rfl).2
      rw [F.T_width, inf_top_eq, (diag n).comass] at h
      grw [max_le (sub_le_self _ m0.le) F.width_pos.le, (diag n).E_le, div_le_one_of_le₀ (by simp) (by positivity), w] at h
      rw [e, rK, ez]; nlinarith
    · have t : c.C (F.T (mass (α n))) := F.const_T _
      rw [← c.tr_const (u := z) t, ← PHom.map_inf _ (a n) (c.alg_of_const t), F.K_inf_T_eq_bot prof (w ▸ le n) le_rfl]; simp
    · have := F.rk_T (w ▸ le n)
      rw [w, max_eq_left m0.le] at this; linarith [rK n]
    · obtain ⟨J, d, l⟩ := exists_excess_le_cells F prof i b o (m n)
      rw [show F.van J = ⊥ by simpa [d, one, w] using F.rk_van J, bot_sup_eq] at l
      have := move n i (c.alg_of_const b)
      rw [c.tr_const b] at this
      grw [rK, this, l, ← mul_assoc, mul_comm (mass _), one, one_mul]
  have off {A : L.Sub Unit} (x : c.Alg A) (o : On S A) : On F.sitesᶜ (c.tr z⁻¹ A) := c.square.on_tr x (On.mono o d.subset_compl_right) _
  have r {A : L.Sub Unit} (x : c.Alg A) (o : On S A) : h0 ⊥ A δ = δ * rk (F.Γ (c.tr z⁻¹ A)) := by
    have h := F.rk_Γ _ ⟨c.reg_of_alg (c.alg_tr z⁻¹ x), off x o⟩
    have k : h0 ⊥ (c.tr z _) _ = _ := c.square.h0_tr (c.alg_tr z⁻¹ x) z 1
    rw [w, one_mul] at h
    simpa [ez, h] using k
  refine ⟨F.Γ (c.tr z⁻¹ A), F.const_Γ _, ?_, fun ε e => ?_⟩
  · rw [r x oA, r (Class.inf _ x (c.alg_of_const p)) (Class.inf _ oA oP), PHom.map_inf _ x (c.alg_of_const p), c.tr_const p, F.Γ_inf,
      F.Γ_const p (On.mono oP d.subset_compl_right), exc]
    linear_combination δ * rk_sup_add_inf (F.Γ (c.tr z⁻¹ A)) P
  obtain ⟨η, q, h⟩ := F.values (c.alg_tr z⁻¹ x) (off x oA) ε e
  refine (exists_nat_one_div_lt q).imp fun n l => ?_
  simpa [rK n, -Curve.rk_tr] using (move n (F.const_Γ _) (c.alg_tr z⁻¹ x)).trans_le (h _ ((diag n).mono l.le).thin)

end FormsAsCovers.Cover.Hartogs
