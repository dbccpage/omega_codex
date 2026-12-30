import Gln.GaussianModel.AllRanks.Variety.GenericPoints.Main

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {I K F F' G : Type} [OpField K] [OpField F] [OpField F'] [OpField G] [Consts K F] [Consts K F'] {A : Set F} {Λ Λ' η t : ℝ}

variable (K) in
def HasMultiplicityAtLeast (Λ η : ℝ) (A : Set F) (e : F) : Prop := ∀ q : F, .ofReal (Λ * ‖q * e‖) ≤ Rk (span Kᵐᵒᵖ A ⊓ ideal K e) (lmul K q).ker + .ofReal η

theorem isRich_of_rk_le {e : F} {r} (p : 0 < Λ) (z : 0 ≤ r) (h : Rk (span Kᵐᵒᵖ A) (ideal K e) ≤ .ofReal (Λ * r)) (l : r + ‖e‖ ≤ excess K Λ A ∅ + η / Λ) :
    HasMultiplicityAtLeast K Λ η A e := fun q => by
  obtain top | fin := eq_or_ne (Rk (span Kᵐᵒᵖ A ⊓ ideal K e) (lmul K q).ker) ∞
  · simp [top]
  obtain ⟨w, reg⟩ := OpField.regular (q * e)
  have a := rank_frobenius q e (1 - w * (q * e))
  rw [mul_sub (q * e), ← mul_assoc _ w, reg, mul_one, sub_self, norm_zero] at a
  have b : excess K Λ A ∅ ≤ r + (Rk (span Kᵐᵒᵖ A ⊓ ideal K e) (lmul K q).ker).toReal / Λ + ‖e * (1 - w * (q * e))‖ := excess_le (by positivity) <| by
    grw [mul_add, mul_div_cancel₀ _ p.ne', ENNReal.ofReal_add (by positivity) (by simp), ENNReal.ofReal_toReal fin, ← h, ← Rk.inf_right]
    refine Rk.anti_right (le_sup_of_le_right ?_)
    rintro _ ⟨⟨x, rfl⟩, k : q * (e * x) = 0⟩; exact ⟨x, by simp [mul_assoc, sub_mul, k]⟩
  grw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_add_le]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' p).1 (by rw [add_div]; linarith))

theorem exists_hasMultiplicityAtLeast_one_sub_norm_le (f : A.Finite) (p : 0 < Λ) (i : t ∈ Ioo 0 1) (q : 0 < η) :
    ∃ e : F, 1 - ‖e‖ ≤ (1 - excess K Λ A ∅) / (1 - t) + η ∧ HasMultiplicityAtLeast K (t * Λ) η A e ∧ HasMultiplicityAtLeast K (t * Λ) η (od '' A) (od e) := by
  have z := mul_pos i.1 p
  have u := sub_pos.2 i.2
  obtain ⟨e, r, r0, h, l⟩ := exists_of_excess_lt (lt_add_of_pos_right (excess K (t * Λ) A ∅) (lt_min (div_pos q z) (mul_pos q u)))
  have a := excess_le (K := K) (Λ := Λ) (r := t * r) (mul_nonneg i.1.le r0) (h.trans_eq (by ring_nf))
  rw [Submodule.span_empty, bot_sup_eq] at h
  rw [add_min, lt_min_iff] at l
  refine ⟨e, sub_le_iff_le_add.1 ((le_div_iff₀ u).2 ?_), isRich_of_rk_le z r0 h l.1.le, isRich_of_rk_le z r0 (le_trans ?_ h) ?_⟩
  · nlinarith [excess_le_one (K := K) (Λ := t * Λ) (S := A) (T := ∅), i.1, mul_pos (mul_pos q u) u, l.2]
  · exact Rk_image_le (od (F := K)) (od (F := F)).toAddMonoidHom (by simp) A fun _ m => mem_ideal.2 (map_dvd od m)
  · rw [norm_hom, ← image_empty od, excess_image_oddEmbedding f finite_empty]; exact l.1.le

section
variable [Consts F G] [Consts K G] (tower : ∀ a, emb F G (emb K F a) = emb K G a)
include tower

theorem HasMultiplicityAtLeast.le_Rk {e : F} (h : HasMultiplicityAtLeast K Λ η A e) (V : Finset G) (y : G) :
    .ofReal Λ * Rk (span Fᵐᵒᵖ ((· * emb F G e) '' V)) (ideal F y) ≤ Rk (span Kᵐᵒᵖ ((V : Set G) * emb F G '' A)) (ideal K y) + V.card * .ofReal η := by
  classical
  let f (v : G) : F →ₗ[Kᵐᵒᵖ] G := ⟨⟨(v * emb F G ·), by simp [mul_add]⟩, by simp [tower, mul_assoc]⟩
  suffices ∀ (Y : Submodule Fᵐᵒᵖ G) (Z : Submodule Kᵐᵒᵖ G), (∀ x ∈ Z, x ∈ Y) → .ofReal Λ * Rk (span Fᵐᵒᵖ ((· * emb F G e) '' V)) Y ≤
      Rk (V.sup fun v => (span Kᵐᵒᵖ A ⊓ ideal K e).map (f v)) Z + V.card * .ofReal η from (this _ (ideal K y) fun _ => id).trans <| add_le_add
    (Rk.mono_left (Finset.sup_le fun v m => (Submodule.map_mono inf_le_left).trans ((Submodule.map_span_le ..).2 fun a i => subset_span ⟨v, m, _, ⟨a, i, rfl⟩, rfl⟩))) le_rfl
  induction V using Finset.induction with
  | empty => simp
  | insert v V n i =>
    intro Y Z l
    simp only [Finset.coe_insert, image_insert_eq, Submodule.span_insert, Finset.sup_insert, Rk.sup_left, Finset.card_insert_of_notMem n, Nat.cast_succ]
    rw [mul_add, add_comm _ (1 : ℝ≥0∞), one_add_mul, add_add_add_comm]
    refine add_le_add ?_ (i _ _ fun x m => ?_)
    · let g : F →ₗ[Fᵐᵒᵖ] G := ⟨(f v).toAddHom, by simp [f, mul_assoc]⟩
      obtain ⟨w, idem, k⟩ := saturated_iff_img.1 (Rk.closed_closure (Y.comap g))
      rw [show Fᵐᵒᵖ ∙ (v * emb F G e) = (img e).map g by rw [img, Submodule.map_span, image_singleton]; rfl, Rk.map_left,
        Bezout.Rk_img_of_le idem (k ▸ Rk.le_closure _) (k ▸ Rk.closure_self _), ← ENNReal.ofReal_mul' (by simp), Rk.map_left]
      refine (h _).trans (add_le_add (Rk.anti_right fun x m => ?_) le_rfl)
      simp [sub_mul, (mem_img_idem idem).1 (k.le (Rk.le_closure _ (l _ m)))]
    · obtain ⟨_, ⟨_, ⟨-, a, rfl⟩, rfl⟩, z, j, rfl⟩ := Submodule.mem_sup.1 m
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.2 ⟨op a, by simp [f, mul_assoc]⟩) (l z j)

theorem le_excess_tens {V : Set G} (v : V.Finite) (f : A.Finite) (p : 0 < Λ) (p' : 0 < Λ') (i : t ∈ Ioo 0 1) :
    excess F Λ V ∅ ≤ excess K (t * (Λ * Λ')) (tens V (emb F G '' A)) ∅ + (1 - excess K Λ' A ∅) / (1 - t) := by
  lift V to Finset G using v
  have t0 := i.1
  refine sub_le_iff_le_add.1 (le_excess fun y r z l => le_of_forall_pos_le_add fun ε q => ?_)
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt q (V.card / (t * (Λ * Λ')) + 1)
  obtain ⟨e, n, -, h⟩ := exists_hasMultiplicityAtLeast_one_sub_norm_le (K := K) f p' i q
  obtain ⟨w, reg⟩ := OpField.regular e
  have a : excess F Λ (ev '' (V : Set G)) ((· * emb F G (od e)) '' (ev '' V)) ≤ ‖od (emb F G (1 - e * w))‖ := excess_le_norm <| image_subset_iff.2 fun s m =>
    Submodule.mem_sup.2 ⟨_, Submodule.smul_mem _ (op (od w)) (subset_span ⟨_, ⟨s, m, rfl⟩, rfl⟩), _, ⟨_, (commute_evenEmbedding_oddEmbedding s _).eq⟩, by simp [mul_sub, mul_assoc]⟩
  rw [norm_hom, OpHom.rank_map, rank_one_sub (by rw [← mul_assoc, reg]), rank_mul_quasi reg] at a
  have b : excess F Λ ((· * emb F G (od e)) '' (ev '' V)) ∅ ≤ r + V.card / (t * (Λ * Λ')) * η + ‖y‖ := excess_le (by positivity) <| by
    classical
    rw [Submodule.span_empty, bot_sup_eq] at l ⊢
    refine (ENNReal.mul_le_mul_iff_right (a := .ofReal (t * Λ')) (by positivity) (by simp)).1 ?_
    have := h.le_Rk tower (V.image ev) y
    rw [Finset.coe_image, show emb F G '' (od '' A) = od '' (emb F G '' A) by simp [image_image], ← tens] at this
    grw [this, l, Finset.card_image_le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
  grw [← excess_ev V.finite_toSet finite_empty, image_empty, excess_triangle _ ((· * emb F G (od e)) '' (ev '' V)), a, b]; linarith

end

theorem Rep.eventually_dvd {U : Ultrafilter I} {ι : Type} [Fintype ι] {x : ι → I → F} {s : ι → Power F U} {y w} (h : ∀ a, Rep (x a) (s a)) (k : Rep y w)
    [GaussianFoundations.Unbounded (U : Filter I)] (d : ∀ a, w ∣ s a) (l : ‖w‖ < t) : ∀ᶠ ω in U, ∃ z : F, ‖z‖ < t ∧ ∀ a, z ∣ x a ω := by
  choose c e using d
  choose b r using fun a => exists_rep (c a)
  filter_upwards [(k.tendsto.add (tendsto_finsetSum .univ fun a _ => ((h a).sub (k.mul (r a))).tendsto)).eventually_lt_const (u := t) (by simpa [e])] with ω l
  obtain ⟨z, d, n⟩ := exists_dvd_all .univ fun a : Option ι => a.elim (y ω) fun a => x a ω - y ω * b a ω
  exact ⟨z, n.trans_lt (by simpa), fun a => by simpa using dvd_add (d a (by simp)) ((d none (by simp)).mul_right (b a ω))⟩

section
variable {κ M : Type} [Fintype κ] [AddCommGroup M] [Module Kᵐᵒᵖ M] {V : κ → M} {Y : Submodule Kᵐᵒᵖ M}

theorem Rk_top_matrix (c : Matrix κ κ K) : Rk ⊤ (Mx.img c) = .ofReal (Fintype.card κ - Mx.rk c) := by
  have := congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := Mx.img c)) bot_le)
  rw [Rk_top_pi, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast] at this
  exact (ENNReal.ofReal_toReal (by simp)).symm.trans (congrArg _ (eq_sub_of_add_eq this))

theorem exists_relations (h : Rk (span Kᵐᵒᵖ (range V)) Y < .ofReal t) : ∃ c : Matrix κ κ K, Fintype.card κ - t < Mx.rk c ∧ ∀ b, comb K V (c · b) ∈ Y := by
  rw [← range_comb, Rk.range_left] at h
  obtain ⟨_, l, g, e⟩ := Rk.exists_fg_near (X := Y.comap (comb K V)) (Y := ⊥) (by simp) (tsub_pos_of_lt h).ne'
  obtain ⟨c, rfl⟩ := Mx.exists_eq_img g
  have := (Rk.triangle ..).trans_lt (lt_tsub_iff_left.1 e)
  rw [sup_bot_eq, Rk_top_matrix] at this
  exact ⟨c, sub_lt_comm.1 (ENNReal.ofReal_lt_ofReal_iff'.1 this).1, fun b => l (Mx.col_mem c b)⟩

theorem Rk_le_of_relations {c : Matrix κ κ K} (h : ∀ b, comb K V (c · b) ∈ Y) : Rk (span Kᵐᵒᵖ (range V)) Y ≤ .ofReal (Fintype.card κ - Mx.rk c) := by
  rw [← range_comb, Rk.range_left, ← Rk_top_matrix]; exact Rk.anti_right (Mx.img_le.2 h)

end

variable (K F F') in
theorem exists_product [HasPoints K F] [HasPoints K F'] : ∃ (G : Type) (_ : OpField G) (_ : Consts K G) (_ : Consts F' G) (i : F →ₒ G), HasPoints K G ∧
    (∀ a, i (emb K F a) = emb K G a) ∧ (∀ a, emb F' G (emb K F' a) = emb K G a) ∧ ∀ V : Set F, V.Finite → ∀ Λ > 0, excess K Λ V ∅ ≤ excess F' Λ (i '' V) ∅ := by
  obtain ⟨I, U, p, _, h⟩ := HasPoints.exists_unbounded K F'
  obtain ⟨G, _, _, i, _, pts, -, lift⟩ := exists_serves ((Power.diag U).comp (emb K F))
  obtain ⟨φ, rep, c⟩ := h.exists_hom (emb K F)
  obtain ⟨φ', rep', -⟩ := h.exists_hom (.id K)
  obtain ⟨f, hf, cf⟩ := lift F (Power.diag U) fun _ => rfl
  obtain ⟨g, hg, cg⟩ := lift F' φ c
  let _ : Consts F' G := ⟨g⟩
  refine ⟨G, _, _, ⟨g⟩, f, .of_power i pts, cf, cg, fun V fin Λ q => le_excess fun y r z l => le_of_forall_pos_le_add fun ε e => ?_⟩
  obtain ⟨n, V, -, rfl⟩ := fin.fin_param
  rw [Submodule.span_empty, bot_sup_eq, ← range_comp] at l
  obtain ⟨c, big, d⟩ := exists_relations (t := Λ * (r + ε / 2)) (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by gcongr; simpa)))
  obtain ⟨w, k⟩ := exists_rep (i y)
  obtain ⟨ω, big, x, small, d⟩ := (((Rep.tendsto_rk fun a b => rep' (c a b)).eventually_const_lt (big.trans_eq (Mx.rk_map φ'.rank_map c).symm)).and
    (Rep.eventually_dvd (t := ‖y‖ + ε / 2) (fun b => .sum fun a => (Rep.const (V a)).mul (rep (c a b))) k
      (fun b => by simpa [hf, ← hg] using! map_dvd i (d b)) (by simpa))).exists
  have : excess K Λ (range V) ∅ ≤ r + ε / 2 + ‖x‖ := excess_le (by positivity) <|
    (Rk_le_of_relations fun b => Submodule.mem_sup_right (mem_ideal.2 (d b))).trans (ENNReal.ofReal_le_ofReal (sub_le_comm.1 big.le))
  linarith

variable (E : Type) [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E]

theorem exists_character : ∃ χ : ℕ → E → ℚ, (∀ φ ψ, ∀ᶠ i in hyperfilter ℕ, χ i (φ + ψ) = χ i φ * χ i ψ) ∧ (∀ i, χ i 0 = 1) ∧
    ∀ (S : Finset E) (c : S → ℚ), (∀ᶠ i in hyperfilter ℕ, ∑ k, χ i k.1 * c k = 0) → c = 0 := by
  classical
  let b := Module.finBasis ℚ E
  let P : E →ₗ[ℚ] Polynomial ℚ := (Polynomial.degreeLT ℚ _).subtype ∘ₗ (b.equivFun.trans (Polynomial.degreeLTEquiv ℚ _).symm).toLinearMap
  have inj : Injective P := Subtype.val_injective.comp (LinearEquiv.injective _)
  let n (i : ℕ) φ := ⌊i.factorial * (P φ).eval (i : ℚ)⌋
  have int φ : ∀ᶠ i : ℕ in hyperfilter ℕ, n i φ = i.factorial * (P φ).eval (i : ℚ) := by
    suffices ∀ᶠ i : ℕ in atTop, ∃ m : ℤ, i.factorial * (P φ).eval (i : ℚ) = m from Nat.hyperfilter_le_atTop (this.mono fun i ⟨m, e⟩ => by simp [n, e])
    induction P φ using Polynomial.induction_on' with
    | add _ _ h k => exact (h.and k).mono fun i ⟨⟨a, h⟩, b, k⟩ => ⟨a + b, by simp [mul_add, h, k]⟩
    | monomial k q => exact (eventually_ge_atTop q.den).mono fun i l => let ⟨c, e⟩ := Nat.dvd_factorial q.pos l; ⟨q.num * c * i ^ k, by
        push_cast [e, ← Rat.mul_den_eq_num, Polynomial.eval_monomial]; ring⟩
  have pos : ∀ᶠ i : ℕ in hyperfilter ℕ, (i : ℚ) ≠ 0 := Nat.hyperfilter_le_atTop ((eventually_ne_atTop 0).mono (by simp))
  refine ⟨fun i φ => (i : ℚ) ^ n i φ, fun φ ψ => ?_, by simp [n], fun S c h => by_contra fun z => ?_⟩
  · filter_upwards [int φ, int ψ, int (φ + ψ), pos] with i a b c p
    rw [← zpow_add₀ p]; congr 1; qify; simp [a, b, c, mul_add]
  obtain ⟨k, max⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ)).1 <| .of_forall fun i =>
    exists_max_image {k | c k ≠ 0} (n i ·) (toFinite _) (ne_iff.1 z)
  have t (l : S) : Tendsto (fun i : ℕ => (i : ℚ) ^ (n i l - n i k) * c l) (hyperfilter ℕ) (𝓝 (if l = k then c l else 0)) := by
    obtain rfl | ne := eq_or_ne l k
    · simp
    by_cases e : c l = 0
    · simp [e]
    have u := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℚ)).mono_left Nat.hyperfilter_le_atTop
    suffices ∀ᶠ i : ℕ in hyperfilter ℕ, (i : ℚ) ^ (n i l - n i k) ≤ (i : ℚ)⁻¹ by
      simpa [ne] using (tendsto_const_nhds.squeeze' u (.of_forall fun _ => by positivity) this).mul_const (c l)
    filter_upwards [max, int l, int k, pos, ((Polynomial.finite_setOfPred_isRoot (sub_ne_zero.2 (inj.ne (Subtype.val_injective.ne ne)))).preimage
      Nat.cast_injective.injOn).compl_mem_hyperfilter] with i m a b p r
    have : n i l ≠ n i k := by qify; simpa [a, b, i.factorial_ne_zero, sub_eq_zero] using r
    exact (zpow_le_zpow_right₀ (by simpa [Nat.one_le_iff_ne_zero] using p) (by have := m.2 l e; omega)).trans_eq (zpow_neg_one _)
  refine max.exists.choose_spec.1 ?_
  simpa using tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum .univ fun l _ => t l) (tendsto_const_nhds (x := 0)) <|
    (h.and pos).mono fun i ⟨e, p⟩ => by simp only [zpow_sub₀ p, div_mul_eq_mul_div, ← Finset.sum_div, e, zero_div]

variable (K F) in
theorem exists_variables [HasPoints K F] [Algebra ℚ F] : ∃ (G : Type) (_ : OpField G) (_ : Consts K G) (_ : Consts F G) (x : AddChar E G), HasPoints K G ∧
    (∀ a, emb F G (emb K F a) = emb K G a) ∧ (∀ (g : 𝔖) φ, g • x φ = x φ) ∧ ∀ (S : Finset E) (a : E → F) (y : G),
      .ofReal (∑ k ∈ S, ‖a k‖) ≤ Rk (span Fᵐᵒᵖ ((fun k => x k * emb F G (a k)) '' S)) (ideal F y) + S.card * .ofReal ‖y‖ := by
  classical
  obtain ⟨χ, add, zero, ind⟩ := exists_character E
  obtain ⟨G, _, _, i, _, pts, scalar, lift⟩ := exists_serves ((Power.diag (hyperfilter ℕ)).comp (emb K F))
  obtain ⟨f, hf, cf⟩ := lift F (Power.diag _) fun _ => rfl
  let _ : Consts F G := ⟨f⟩
  have this φ : ∃ x : G, (∀ g : 𝔖, g • x = x) ∧ Rep (fun ω => algebraMap ℚ F (χ ω φ)) (i x) := by
    have e (g : 𝔖) q : g • algebraMap ℚ F q = algebraMap ℚ F q := (MulSemiringAction.toRingHom 𝔖 F g).map_rat_algebraMap q
    obtain ⟨s, r⟩ : ∃ s : Power F (hyperfilter ℕ), Rep (fun ω => algebraMap ℚ F (χ ω φ)) s := ⟨_, .of_fixed fun g => funext fun _ => e g _, rfl⟩
    have fix (g : 𝔖) := ((r.smul g).eq_iff r).2 (by simp [e])
    obtain ⟨x, rfl⟩ := scalar s fix
    exact ⟨x, fun g => i.injective (by simp [fix]), r⟩
  choose x fix rep using this
  refine ⟨G, _, _, ⟨f⟩, ⟨x, i.injective ((((rep 0).eq_iff .one).2 (by simp [zero])).trans (map_one i).symm), fun φ ψ => i.injective <|
    (((rep _).eq_iff ((rep φ).mul (rep ψ))).2 (tendsto_nhds_of_eventually_eq ((add φ ψ).mono fun _ e => by simp [e]))).trans (map_mul ..).symm⟩,
    .of_power i pts, cf, fun g φ => fix φ g, fun S a y => ?_⟩
  let L := comb F fun k : S => x k
  refine le_trans (by simp [Mx.Rk_pi_bot, ENNReal.ofReal_sum_of_nonneg, S.sum_attach fun k => ‖a k‖ₑ]) <|
    (Rk.triangle (.pi univ fun k : S => img (a k)) ((ideal F y).comap L) ⊥).trans (add_le_add ?_ (Rk.le_of_fg fun Z l g => ?_))
  · rw [← Rk.map_left, ← Submodule.iSup_map_single]
    exact Rk.mono_left (Submodule.map_le_iff_le_comap.2 (iSup_le fun k => Submodule.map_le_iff_le_comap.2
      (img_le.2 (Submodule.mem_comap.2 (Submodule.mem_comap.2 (subset_span ⟨k, k.2, by simp [L, Pi.single_apply, apply_ite]⟩))))))
  obtain ⟨m, c, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
  refine ge_of_tendsto (x := 𝓝[>] ‖y‖) (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal nhdsWithin_le_nhds) (by simp)) (eventually_mem_nhdsWithin.mono fun t lt => ?_)
  obtain ⟨T, large, h⟩ := (Rep.eventually_dvd (t := t) (fun b => .sum fun k : S => (rep k).mul (.const (c b k))) (exists_rep (i y)).choose_spec
    (fun b => by simpa [L, ← hf] using! map_dvd i (l (subset_span ⟨b, rfl⟩))) (by simpa)).exists_mem
  choose z small d using fun ω : T => h ω ω.2
  obtain ⟨β, ω, -, sp, li⟩ := exists_linearIndependent' ℚ fun (ω : T) (k : S) => χ ω k
  have := li.finite
  have := Fintype.ofFinite β
  have top : span ℚ (range fun (ω : T) (k : S) => χ ω k) = ⊤ := by_contra fun n => by
    obtain ⟨u, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have := ind S (fun k => u fun l => if k = l then 1 else 0) (mem_of_superset large fun ω m => (u.pi_apply_eq_sum_univ _).symm.trans (k (subset_span ⟨⟨ω, m⟩, rfl⟩)))
    exact n (LinearMap.ext fun v => by simp [u.pi_apply_eq_sum_univ v, congrFun this])
  let M : (S → F) →ₗ[Fᵐᵒᵖ] β → F := .pi fun b => comb F fun k => algebraMap ℚ F (χ (ω b) k)
  have inj : M.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v e => funext fun k => by
    simpa using (span_le (p := (Fintype.linearCombination ℚ v).ker)).2 (range_subset_iff.2 fun b => by
      simpa [M, Fintype.linearCombination_apply, Algebra.smul_def] using congrFun e b) ((sp.trans top).ge (x := Pi.single k 1) trivial)
  rw [← inj, ← Rk.map_bot]
  refine (Rk.mono_left (X' := .pi univ fun b => img (z (ω b))) ((Submodule.map_span_le ..).2 (forall_mem_range.2 fun j b _ => mem_img.2 (d _ j)))).trans ?_
  grw [Mx.Rk_pi_bot, Finset.sum_le_card_nsmul _ _ (.ofReal t) fun b _ => (Rk_img _).trans_le (ENNReal.ofReal_le_ofReal (small _).le), nsmul_eq_mul]
  exact mul_le_mul' (by simpa using li.fintype_card_le_finrank) le_rfl

end Grand.Variety
