import Gln.GaussianModel.AllRanks.Base.Relations
import Gln.GaussianModel.AllRanks.Theta.RatioDivisor
import Gln.GaussianModel.AllRanks.Theta.DivisorProperties
import Gln.GaussianModel.MaassForms.Descent.Limit.Rigidity

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Descent.Limit (Congruent isOpen_congruent exists_list exists_turn)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {I : Type*} {w δ : ℝ}
  {T T' : Frame Ω G P} {B : Ω.Sub Unit} {R : Set Site}

variable (v) in
structure Whole (w : ℝ) (T : Frame Ω G P) : Prop where
  mem : T ∈ v.frames
  width : T.width = w
  top : T.K 0 = ⊤

omit [Complete Ω] in
theorem Whole.pos (h : Whole v w T) : 0 < w := h.width ▸ Maass.Descent.Limit.width_pos h.top

omit [Complete Ω] in
theorem Whole.unit (h : Whole v w T) : T.unit = w⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [h.top, h.width, h.pos.le] using (T.rk_K 0).symm)

theorem Whole.move (h : Whole v w T) (g) : Whole v w (T.move g) := ⟨v.move_mem h.mem g, h.width, by simp [h.top]⟩

variable (v) in
theorem eventually_congruent (w0 : 0 < w) (s : Finset (Profile G)) (p : 0 < δ) : ∀ᶠ α : Profile G in thin G, ∃ u : Profile G, u.mass = w - α.mass ∧
    ∀ {T T'}, Whole v w T → Whole v w T' → Disjoint T'.sites T.sites →
      Congruent s u δ (fun ψ => T.K (ψ.about v.base)) (fun ψ => T'.K (ψ.about v.base)) (T'.D T α) := by
  classical
  obtain ⟨A, a⟩ := exists_profile_mass G w0.le
  let l := insert 0 (s.image (·.about v.base))
  have small {c : ℝ} (h : 0 < c) : ∀ᶠ α in thin G, α.mass < c := tendsto_mass_thin.eventually (gt_mem_nhds h)
  filter_upwards [C.excess_move_zeros_le ((Divisor.Uniform.of_finite l.finite_toSet).union (.smul (.of_finite (Set.finite_singleton (A.about v.base))) 1))
    (w + w) (η := δ * w / 4) (by positivity), thin_mass_pos, small w0,
    l.eventually_all.2 fun E _ => eventually_imp_distrib_left.2 (small (c := w - E.mass))] with α mul pα lα fit
  obtain ⟨u, e⟩ : ∃ u : Profile G, u = (1 - α.mass / w) • A := ⟨_, rfl⟩
  have mu : u.mass = w - α.mass := by rw [e, Divisor.mass_smul, a, max_eq_left (sub_nonneg.2 ((div_le_one w0).2 lα.le))]; field_simp
  have mem : u.about v.base ∈ (l ∪ .image2 (· • ·) (.Iic (1 : ℝ)) {A.about v.base} : Set _) :=
    .inr ⟨_, sub_le_self 1 (div_pos pα w0).le, _, rfl, by rw [e, Divisor.about_smul]⟩
  refine ⟨u, mu, fun {T T'} h h' d => ?_⟩
  have r {T} (h : Whole v w T) : rk (T.K (u.about v.base)) = w⁻¹ * α.mass := by simp [T.rk_K, mu, h.width, h.unit]
  have pos : 0 < δ * rk (T'.K (u.about v.base)) := by rw [r h']; positivity
  have key (E) (m : E ∈ l) : dist (T.K E ⊓ T'.K (u.about v.base) ⊔ T'.D T α) (T'.K E ⊓ T.K (u.about v.base) ⊔ T'.D T α) < δ * rk (T'.K (u.about v.base)) := by
    obtain o | o := le_or_gt w E.mass
    · simpa [T.K_eq_bot.2 (h.width.trans_le o), T'.K_eq_bot.2 (h'.width.trans_le o)] using pos
    have := fit E m (by linarith)
    replace mul := mul T' h'.mem.1 T h.mem.1 d
    simp only [h.width, h'.width, h.unit, h'.unit] at mul
    have h₁ := mul le_rfl E (.inl m) _ mem _ mem E (.inl m) (add_comm ..).le _ ⟨pα.le, le_rfl⟩ (by simp [mu]) (by linarith)
    have h₂ := mul le_rfl _ mem E (.inl m) E (.inl m) _ mem (add_comm ..).le _ ⟨pα.le, le_rfl⟩ (by linarith) (by simp [mu])
    have x (X Y D : Ω.Sub Unit) : exc (X ⊔ D) (Y ⊔ D) = exc X (Y ⊔ D) := by simp only [exc]; congr 2; ac_rfl
    have : w⁻¹ * w⁻¹ * (δ * w / 4 * α.mass + (w + w) * (α.mass - α.mass)) = δ * rk (T'.K (u.about v.base)) / 4 := by rw [r h']; field_simp; ring
    rw [dist_eq_excess_add_excess, x, x, inf_comm (T.K E)]; linarith
  refine ⟨by rw [r h]; positivity, ?_, ?_, by simpa [h.top, h'.top] using key 0 (by simp [l]), fun i => key _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2))⟩
  · rwa [inf_comm, ← T'.D_symm, Frame.D_inf_K d.symm (by simp [mu, h'.width]), rk_bot]
  · rwa [inf_comm, Frame.D_inf_K d (by simp [mu, h.width]), rk_bot]

variable [IsRich Ω]

theorem exists_whole (full : C.IsFull) (p : 0 < w) (c : R.Countable) : ∃ T, Whole v w T ∧ Disjoint T.sites R :=
  let ⟨T, m, e, u, d⟩ := v.exists_frame_unit full p (inv_pos.2 p) (inv_mul_cancel₀ p.ne').le c
  ⟨T, ⟨m, e, rk_eq_card.1 (by simp [T.rk_K, e, u, p.le, p.ne'])⟩, d⟩

theorem Whole.exists_sections (h : Whole v w T) (ψ : Profile G) (p : 0 < δ) (c : R.Countable) :
    ∃ B : Ω.Sub (Unit ⊕ Unit), v.Subbundle₃ B ∧ On Rᶜ B ∧ dist ((v.Γ T B).map .snd) (T.K (ψ.about v.base)) ≤ δ := by
  obtain big | le := le_total T.width ψ.mass
  · exact ⟨⊥, Class.bot _, Class.bot _, by simp [T.K_eq_bot.2 (big.trans (ψ.mass_about v.base).ge), v.Γ_const h.mem (Class.bot _) (Class.bot _), p.le]⟩
  obtain ⟨ψ', e, d⟩ := (ψ.about v.base).exists_disjoint v.base ψ.mass_nonneg
  obtain ⟨ε, z, small⟩ := exists_pos_mul_lt p (T.unit * (3 + 2 * T.width))
  obtain ⟨F, f, div⟩ := exists_hasDiv v.rational_base e.symm (Theta.accuracy_pos ψ.mass_nonneg z)
  obtain ⟨τ, o⟩ := exists_on_compl (c.union T.countable) F.1.graph
  obtain ⟨B, b⟩ := HasDiv.exists_isEquation z d.symm (Auto.graph_copy τ F ▸ v.field.perm_mem τ f) (Auto.graph_copy τ F ▸ div.perm τ)
  rw [← Auto.graph_copy] at o
  exact ⟨B, b.bdl, On.mono (b.on o) (by simp), by linarith [(b.dist_Γ_le h.mem (On.mono o (by simp)) le).2]⟩

theorem Whole.exists_orbit_points_exc_le (h : Whole v w T) (b : v.dom T B) (p : 0 < δ) : ∃ (n : ℕ) (ψ : ℕ → Profile G) (y : ℕ → P), (∀ j, v.Rational (y j)) ∧
    exc ((Finset.range n).inf fun j => T.K ((ψ j).about v.base) ⊔ v.val (y j) B) (v.Γ T B) < δ ∧
      ∀ T, Whole v w T → On T.sitesᶜ B → exc (v.Γ T B) ((Finset.range n).inf fun j => T.K ((ψ j).about v.base) ⊔ v.val (y j) B) ≤ δ := by
  classical
  have w0 := h.pos
  obtain ⟨M, cloud⟩ := v.dist_inf_mark_sections_le h.mem b (half_pos p)
  obtain ⟨α, cloud, jets, pos, one⟩ := ((cloud (|M| + 1)).and <| (v.jets_Γ_val b.1 (ε := δ / (|M| + 1) * w) (by positivity)).and <|
    thin_mass_pos.and (tendsto_mass_thin.eventually_le_const one_pos)).exists
  obtain ⟨y, o, d⟩ := Divisor.exists_disjoint_cells α (Points.unbounded (G := G) v.base)
  choose g o using o
  have inj : y.Injective := fun a b e => by_contra fun n => by
    have d : Disjoint (α.about (y a)) (α.about (y b)) := d n
    rw [e, disjoint_self] at d
    exact pos.ne' ((α.mass_about (y b)).symm.trans (d ▸ Divisor.mass_zero))
  have le : ⌈|M| / α.mass⌉₊ * α.mass ≤ |M| + 1 := by
    linear_combination α.mass * (Nat.ceil_lt_add_one (show 0 ≤ |M| / α.mass by positivity)).le + one + div_mul_cancel₀ |M| pos.ne'
  refine ⟨⌈|M| / α.mass⌉₊, fun j => α.about (g j), y, fun j => o j ▸ v.rational_base.smul _, ?_, fun T h oB => ?_⟩ <;> simp only [Divisor.about_about, o]
  · have := cloud ((Finset.range ⌈|M| / α.mass⌉₊).image y) (by rw [Finset.coe_image, inj.injOn.pairwiseDisjoint_image]; exact d.set_pairwise _)
      (by rw [Finset.card_image_of_injective _ inj, Finset.card_range]; exact ⟨(le_abs_self M).trans ((div_le_iff₀ pos).1 (Nat.le_ceil _)), le⟩)
    exact (excess_le_dist₂ ..).trans_lt (lt_of_le_of_lt (by simpa [Frame.mark, h.top, Function.comp_def] using this) (half_lt_self p))
  refine (Values.excess_finsetInf_le₄ ..).trans ((Finset.sum_le_card_nsmul _ _ (δ / (|M| + 1) * α.mass) fun j _ => ?_).trans ?_)
  · simpa [Frame.jets, Frame.mark, h.top, h.unit, mul_right_comm _ w, w0] using jets T h.mem oB (y j)
  · grw [Finset.card_range, nsmul_eq_mul, mul_left_comm, le, div_mul_cancel₀ _ (by positivity)]

end Grand.Base
