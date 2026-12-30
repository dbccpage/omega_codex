import Gln.GaussianModel.AllRanks.ShtukaField.Cone.DiagonalsFiltrations

noncomputable section
namespace Grand.Tangent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Line 𝔸 Finset MeasureTheory
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)
open scoped Matrix

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n]

def IsLeg (s : FarPoint n → ℝ) : Prop := ∀ c > 0, ∀ (Λ : Type) [Finite Λ] (a : Λ → Fld n) (m v : Λ → ℝ), (∀ l, a l ≠ 0) → (∀ l, 0 ≤ m l) → (∀ l, v l ∈ Set.Icc 0 1) →
  NearlyOver W fun x l => spot ((levels W).frame (s x * c)).ordinary (embeddingInAlgebraicClosure₂ n (a l)) (m l) (v l)

variable {W} in
theorem IsLeg.model {s : FarPoint n → ℝ} (h : IsLeg W s) {c} (p : 0 < c) {Λ α : Type} [Fintype Λ] (v : Λ → ℝ) (S : Λ → Finset α) (z : α → Fld n) (ψ : Λ → α → ℝ) :
    NearlyOver W fun x l => ((levels W).frame (s x * c)).model (v l) (S l) (embeddingInAlgebraicClosure₂ n <| z ·) (ψ l) := fun ε e => by
  classical
  obtain ⟨J, ne, into⟩ : ∃ J : Finset (Fld n), Nonempty J ∧ ∀ l, ∀ t ∈ S l, z t ∈ J := ⟨insert 0 ((univ.biUnion S).image z), ⟨0, by simp⟩, by grind⟩
  obtain ⟨b, off⟩ := J.exists_notMem
  refine (h c p (Λ × J) (·.2 - b) (fun l => ∑ t ∈ S l.1 with z t = l.2, max (ψ l.1 t) 0) (fun l => max (min (v l.1) 1) 0) (by grind) (fun _ => by positivity) (by simp)
    (ε / Fintype.card J) (div_pos e (mod_cast Fintype.card_pos))).elim fun K k => ⟨fun l => .inter fun a => K (l, a), fun x => ?_⟩
  have := Akin.mk ((k x).le.inter Prod.mk) ((k x).ge.inter Prod.mk)
  rw [div_mul_cancel₀ _ (mod_cast Fintype.card_ne_zero)] at this
  simp only [← Hom.map_inter, GenericPoint.lim, ← ultralimit_inter] at this
  refine this.trans_alike (Alike.ulim (.of_forall fun i => ?_))
  dsimp only
  generalize (levels W).frame (s (x.pt i) * c) = F
  have := (Alike.image (F.bijective_affine (c := -embeddingInAlgebraicClosure₂ n b) one_ne_zero (by simp) (by simp) (by simp)) fun l => F.model (v l) (S l) (fun t => 1 * embeddingInAlgebraicClosure₂ n (z t) + -embeddingInAlgebraicClosure₂ n b) (ψ l)).symm
  simp only [F.image_affine_model (s := (embeddingInAlgebraicClosure₂ n <| z ·)) (c := -embeddingInAlgebraicClosure₂ n b) (fun _ _ => by simp) one_ne_zero (by simp) (by simp) (by simp)] at this
  refine cast (congrArg (Alike · _) (funext fun l => Eq.symm ?_)) this
  have clamp : F.polys Unit (max (min (v l) 1) 0) = F.polys Unit (v l) := by rw [← F.polys_min_one (v l)]; simp only [Acts.polys, Acts.cut_eq, Width.len_max]
  rw [← F.model_max (S := S l), ← F.model_merge (s := fun a => 1 * embeddingInAlgebraicClosure₂ n a + -embeddingInAlgebraicClosure₂ n b) (by simp) (into l) fun _ _ => le_sup_right]
  ext y
  rw [F.mem_model_iff (by simp) fun _ _ _ _ => by simp [(embeddingInAlgebraicClosure₂ n).injective.eq_iff]]
  have (a m v : _) : y ∈ spot F.ordinary a m v ↔ _ := F.mem_model_iff (by simp) (by simp)
  simp only [Lin.Sub.mem_inter, this, forall_and, clamp, forall_const]
  simp [sub_eq_add_neg]

variable [NeZero n] [HasCopies L] [Motives.HasReadings L]

theorem exists_thickness {ε : ℝ} (p : 0 < ε) : ∃ η > 0, 8 * η ≤ (1 : ℝ) ∧ 16 * η ≤ ε := ⟨min (1 / 8) (ε / 16), by positivity, by grind⟩

theorem isLeg_density : IsLeg W fun x : FarPoint n => density x.g := fun c pos Λ _ a m v ha hm hv => nearlyOver_of fun ε p => by
  obtain ⟨η, z, thin, small⟩ := exists_thickness p
  obtain ⟨χ, one, r⟩ := exists_cutoff (isCompact_singleton (x := (0 : Fin n → 𝔸)))
  have i : 0 < ∫ u, χ u := χ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (f := χ) χ.hasCompactSupport (r · |>.1) (x := 0) (by simp [one])
  have (l : Λ) : ∃ ψ : ContinuousProfile n, (∀ u, 0 ≤ ψ u) ∧ ∫ u, ψ u = c * m l :=
    ⟨(c * m l / ∫ u, χ u) • χ, fun u => mul_nonneg (by have := hm l; positivity) (r u).1, by simp [integral_const_mul, i.ne']⟩
  choose ψ nonneg mass using this
  obtain ⟨w, wide, room⟩ := ((eventually_ge_atTop c).and (eventually_all.2 fun l => eventually_gt_atTop (c + c * m l))).exists
  have w0 := pos.trans_le wide
  have c0 := div_pos pos w0; have c1 := (div_le_one w0).2 wide
  have lim (l) : Tendsto (fun x => degree x.g (ψ l) * density x.g / ((levels W).width (w * density x.g)).scale) (generic W n) (𝓝 (c / w * m l)) := by
    simpa [scale_first W ⟨w, w0⟩, mul_div_mul_right, (density_pos _).ne', nonneg, mass, mul_div_right_comm c] using
      ((tendsto_degree (ψ l)).comp (tendsto_lattice W)).div_const w
  refine ⟨⟨w, w0⟩, _, _, _, rational_triangle (t := c / w - c / w * η) (by nlinarith) (by nlinarith), rational_triangle c0 c1,
    fun l => (rational_diagonal (nonneg l) (ha l)).inf (rational_polys (c / w * v l)), c / w * (c / w * η) / 2, by positivity, ?_⟩
  filter_upwards [eventually_all.2 fun l => Metric.tendsto_nhds.1 (lim l) _ (mul_pos c0 z),
    eventually_all.2 fun l => ((lim l).const_sub 1).eventually_const_lt (u := c / w) (by field_simp; linarith [room l])] with x near room
  have s := scale_pos W ⟨w, w0⟩ x
  have P := both W ⟨w, w0⟩ x
  have o : c / w * η ≤ c / w := by nlinarith
  have top := sandwich_top P (a := 0) (m := 0) s (mul_pos c0 z) o c1 le_rfl (H := fun _ => 1) (by simpa using IsMonic.X_pow (R := Adm) (Width.ratio_const _ 0))
    (μ := 0) (by simpa using mul_pos c0 z) (isDiag_top P c1)
  rw [top_inf_eq, mul_one, inf_of_le_right ((stands_triangle P _).le (stands_left P (Width.ratio_len _ c0.le))
    (.of_forall fun _ _ _ h u v x => le_self_add.trans_lt (degree_iff.1 h u v x)))] at top
  obtain ⟨e, l⟩ := hasNearCounts_of_sandwich P ((levels W).frame (density x.g * c)).ordinary s
    (by rw [scale_first, Levels.scale_width _ (mul_pos (density_pos _) pos)]; field_simp) (mul_pos c0 z) (by nlinarith) c1 (hv · |>.2) top
    (fun l => sandwich_top P s (mul_pos c0 z) o c1 (hv l).2 (monic_N s (monic_equation x (nonneg l))) (near l)
      (isDiag_diag P (a := embeddingInAlgebraicClosure₂ n (a l)) s (monic_equation x (nonneg l)) c0.le (room l)))
    (E' := triangle P (c / w - c / w * η)) (by simpa using triangle_eq P (sub_le_self _ (mul_pos c0 z).le) c1)
  exact ⟨e.mono (mul_le_mul_of_nonneg_right (by rwa [mul_div_cancel_left₀ _ c0.ne']) (exc_nonneg ..)), by simpa using l⟩

omit [NeZero n] in
theorem exists_cofactor (τ : Scale) {x : FarPoint n} {ψ : ContinuousProfile n} {t} (h : ∀ s ∈ vectors x.g ψ, x.site t = x.site s → s = t) (i) :
    ∃ U : Polynomial Qbar, U.eval (x.site t) ≠ 0 ∧ equation τ x ψ i = (Width.N τ).root (x.site t) (ψ (address x.g t)) i * U := by
  refine ⟨∏ s ∈ (vectors x.g ψ).erase t, (Width.N τ).root (x.site s) (ψ (address x.g s)) i, ?_, ?_⟩
  · rw [Polynomial.eval_prod, prod_ne_zero_iff]; intro s m; simp [Width.root, sub_eq_zero]; grind
  by_cases m : t ∈ vectors x.g ψ
  · exact (mul_prod_erase _ (fun s => (Width.N τ).root (x.site s) (ψ (address x.g s)) i) m).symm
  · rw [erase_eq_of_notMem m, not_not.1 (mem_vectors.not.1 m), Width.root, Width.len_zero, pow_zero, one_mul]; rfl

theorem isLeg_one : IsLeg W fun _ : FarPoint n => 1 := fun c pos Λ _ a m v ha hm hv => nearlyOver_of fun ε p => by
  obtain ⟨η, z, thin, small⟩ := exists_thickness p
  obtain ⟨B, h, b, b0, many⟩ := exists_jordan n
  obtain ⟨C, _, few⟩ := exists_card_le h.compact
  choose χ one r using fun l => exists_cutoff ((h.compact.prod h.compact).image (f := fun q => q.1 - multIn n 𝔸 (a l) *ᵥ q.2) (by fun_prop))
  have nonneg (l u) : 0 ≤ ((c * m l) • χ l) u := mul_nonneg (mul_nonneg pos.le (hm l)) (r l u).1
  obtain ⟨w, w0, wide, room⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop (4 * C * c)).and
    (eventually_all.2 fun l => (tendsto_id.const_div_atTop (∫ u, max (((c * m l) • χ l) u) 0)).eventually_lt_const one_half_pos))).exists
  refine ⟨⟨w, w0⟩, _, _, _, h.rational_order pos, h.rational_order (t := c - c * η) (by nlinarith),
    fun l => (rational_diagonal (nonneg l) (ha l)).inf (h.rational_box c (c - c * v l)), (b * c / w) ^ 2 * η / 2, by positivity, ?_⟩
  filter_upwards [(tendsto_lattice W).eventually (many.and (few.and (((tendsto_density.const_mul_atTop w0).const_div_atTop c).eventually_le_const one_pos))),
    eventually_isLinear W, h.eventually_injOn W, eventually_all.2 fun l => eventually_injOn W (χ l).hasCompactSupport,
    eventually_all.2 fun l => (((tendsto_degree _).comp (tendsto_lattice W)).div_const w).eventually_lt_const (room l)] with x ⟨many, few, c1⟩ lin inj apart room
  have s := scale_pos W ⟨w, w0⟩ x
  have P := both W ⟨w, w0⟩ x
  have d := density_pos x.g
  have c0 : 0 < c / (w * density x.g) := by positivity
  have o := mul_le_of_le_one_right c0.le (show η ≤ 1 by linarith)
  have inj' : Function.Injective fun u : h.inside x.g => x.site u := fun u v e => Subtype.ext (inj (mem_coe.2 u.2) (mem_coe.2 v.2) e)
  have fit : Fintype.card (h.inside x.g) * (c / (w * density x.g) + c / (w * density x.g)) < 1 / 2 := by
    grw [Fintype.card_coe, few 0 _ (by simp)]; field_simp; linarith
  have top := sandwich_bottom P (a := 0) (m := 0) s (mul_pos c0 z) o c1 (v := 1) (by simp) (s := fun u : h.inside x.g => x.site u) inj' (n := fun _ => 0) (by simp [Width.Ratio])
    (fun _ _ => ⟨1, by simp⟩) (isDiag_top P (by norm_num)) fit
  rw [top_inf_eq, mul_one, sub_self, top_unique ((Stands.top P).le (stands_boxes P (t := 0) s _ ⟨c0.le, c1⟩ (by simp)) (by simp)), top_inf_eq] at top
  have each (l : Λ) := sandwich_bottom P (m := m l) s (mul_pos c0 z) o c1 (hv l) (s := fun u : h.inside x.g => x.site u) inj' (n := (Width.N τ).len (c * m l)) ?_ (fun i u => ?_)
    (isDiag_diag P (a := embeddingInAlgebraicClosure₂ n (a l)) s (monic_equation x (nonneg l)) one_half_pos.le ?_) fit
  · obtain ⟨e, l⟩ := hasNearCounts_of_sandwich P ((levels W).frame (1 * c)).ordinary s (by rw [scale_first, Levels.scale_width _ (by positivity)]; field_simp)
      (mul_pos c0 z) (by nlinarith) c1 (hv · |>.2) top each (order_eq P _ (sub_le_self _ (mul_pos c0 z).le) c1)
    simp only [sub_div, mul_div_right_comm c]
    refine ⟨e.mono (mul_le_mul_of_nonneg_right (by rwa [mul_div_cancel_left₀ _ c0.ne']) (exc_nonneg ..)), le_trans ?_ l⟩
    rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]; grw [← mul_self_le_mul_self (by positivity) many]; apply le_of_eq; field_simp
  · simpa only [scale_first W ⟨w, w0⟩, mul_div_right_comm c] using Line.ratio_N s ((Width.N τ).ratio_len (mul_nonneg pos.le (hm l)))
  · have e : χ l (address x.g (u.1 - multAt x.g (a l) *ᵥ u.2)) = 1 := one l _ ⟨(_, _), ⟨h.mem_inside.1 u.1.2, h.mem_inside.1 u.2.2⟩, by simp [lin.stable.address_multAt]⟩
    have := exists_cofactor τ (x := x) (ψ := (c * m l) • χ l) (t := u.1 - multAt x.g (a l) *ᵥ u.2)
      (fun s k y => apart l (subset_tsupport (χ l) (right_ne_zero_of_mul (mem_vectors.1 k))) (subset_tsupport (χ l) (e.trans_ne one_ne_zero)) y.symm) i
    rwa [CompactlySupportedContinuousMap.smul_apply, e, smul_eq_mul, mul_one, x.site_sub, site_mult lin] at this
  · rw [scale_first, mul_div_mul_right _ _ d.ne']; linarith [show degree x.g _ / w < _ from room l]

end Grand.Tangent
