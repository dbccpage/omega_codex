import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.CauchyConvergence.FixedWeights
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.CauchyConvergence.FixedRatios
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.LeafForms

noncomputable section
namespace FormsAsCovers.Summit.Exact.EventuallyAnglesNear
open Finset Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm.Setup FormsAsCovers.Near.Arch
open FormsAsCovers.Infinity.Norm (Setup Same Size Jet jet poly poly_mem)
open FormsAsCovers.Infinity.True hiding Fit Pulls HasNormsOnClassAndDivisor
open FormsAsCovers.Infinity.True.Single
open Polar (move)
open Grand.Limit (Divisors)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (X)
variable {P : Type} {m q N l : ℕ} {τ V W D E E' u v : P → ℝ} {π : Patches P} {K ε η γ γ' : ℝ} {φ φ' : ℕ → ℝ} {U : Ultrafilter P}

theorem abs_le_of_ratio (lim : Tendsto (u / v) U (𝓝 γ)) (pv : 0 ≤ v) (pε : 0 ≤ ε) (le : ∀ᶠ p in U, |u p| ≤ ε * v p) : |γ| ≤ ε :=
  le_of_tendsto lim.abs (le.mono fun p h => by rw [Pi.div_apply, abs_div, abs_of_nonneg (a := v p) (pv p)]; exact div_le_of_le_mul₀ (pv p) pε h)

structure Ratios (π : Patches P) (E v : P → ℝ) (U : Ultrafilter P) (γ : ℝ) (φ : ℕ → ℝ) : Prop where
  all : Tendsto (E / v) U (𝓝 γ)
  part (i : ℕ) : Tendsto (π.w i * (E ⊓ π.e i) / v) U (𝓝 (φ i))

theorem Ratios.congr (h : Ratios π E v U γ φ) (e : E =ᶠ[U] E') : Ratios π E' v U γ φ :=
  ⟨h.1.congr' (e.div .rfl), fun i => (h.2 i).congr' ((EventuallyEq.rfl.mul (e.inf .rfl)).div .rfl)⟩

theorem Ratios.unique (h : Ratios π E v U γ φ) (k : Ratios π E v U γ' φ') : γ = γ' ∧ φ = φ' :=
  ⟨tendsto_nhds_unique h.1 k.1, funext fun i => tendsto_nhds_unique (h.2 i) (k.2 i)⟩

theorem Ratios.zero (h : Ratios π E v U γ φ) (pos : ∀ i, 0 ≤ π.e i) (e : E =ᶠ[U] 0) : γ = 0 ∧ φ = 0 :=
  (h.congr e).unique ⟨tendsto_const_nhds.congr (by simp), fun i => tendsto_const_nhds.congr (by simp [pos i])⟩

variable [Divisors P] {F : Setup (whole P)} {Z : (whole P).Convex} {r : P → P} {Det : P → ℂ → ℝ → Prop} {full : Prop} (sound : Sound q F Z τ V W D π K)
include sound

theorem abs_first (pos : 0 ≤ E) (le : E ≤ v) (i p) : |(π.w i * (E ⊓ π.e i)) p| ≤ 1 * v p :=
  norm_mul_le_of_le (α := ℝ) (sound.weight i p) ((abs_of_nonneg (le_inf pos (sound.tube i) p)).trans_le (min_le_of_left_le (le p)))

theorem exists_frozenValuePairs (g : F.coords) (G : List (Norm.Term F (m + 1))) (I) (pos : 0 ≤ F.z * g.1) (le : F.z * g.1 ≤ v) (zero : ∀ p, v p < F.z p → F.z p * g.1 p = 0)
    (div : ∀ i, π.w i * (F.z * g.1 ⊓ π.e i) ∈ (whole P).Div) : ∃ x ∈ frozenValuePairs F v, x.1 = poly g G - π.upto (F.z * g.1) I ∧ ∀ U : Ultrafilter P, (∀ᶠ p in U, 0 < F.z p) →
      ∃ γ φ, Ratios π (F.z * g.1) v U γ φ ∧ x.2 U = γ • frozen U G - ∑ i ∈ range I, (π.c i * φ i) • π.Θ i := by
  have pv := pos.trans le
  have top p : |(F.z * g.1) p| ≤ 1 * v p := (abs_of_nonneg (pos p)).trans_le ((le p).trans (one_mul _).ge)
  obtain ⟨x, mem, e₁, e₂⟩ : ∃ x ∈ frozenValuePairs F v, x.1 = poly g G ∧ ∀ U : Ultrafilter P, (∀ᶠ p in U, 0 < F.z p) → x.2 U = limUnder U.1 (F.z * g.1 / v) • frozen U G := by
    induction G with
    | nil => exact ⟨0, zero_mem _, rfl, by simp [frozen]⟩
    | cons a G ih =>
      obtain ⟨⟨x, mem, e₁, e₂⟩, B, -, bdd⟩ := And.intro ih a.f.2.bdd
      have e : F.z * (g * a.f).1 = a.f.1 * (F.z * g.1) := by push_cast; ring
      refine ⟨_, add_mem (Submodule.subset_span ⟨_, tame_div (g * a.f).2.one, ∏ i, X (a.u i).1, prod_mem fun i _ => X_mem (a.u i).2,
        ⟨⟨B, fun p => ?_⟩, fun p lt => by rw [e]; simp [zero p lt]⟩, rfl⟩) mem, congrArg (_ + ·) e₁, fun U on => ?_⟩
      · rw [e]; exact norm_mul_le_of_le (α := ℝ) (bdd p) ((top p).trans_eq (one_mul _))
      have : limUnder U.1 (F.z * (g * a.f).1 / v) = value U a.f * limUnder U.1 (F.z * g.1 / v) := by
        rw [e, mul_div_assoc]; exact (((tendsto_value U a.f).mono_left (le_near on)).mul (tendsto_ratio pv top U)).limUnder_eq
      simp only [Prod.snd_add, Pi.add_apply, this, e₂ U on, frozen, List.map_cons, List.sum_cons]; module
  refine ⟨_, sub_mem mem (sum_mem (t := range I) fun i _ => Submodule.smul_mem _ (π.c i) (Submodule.subset_span ⟨_, div i, _, (sound.bounded i).mem,
    ⟨⟨1, abs_first sound pos le i⟩, fun p lt => by simp [zero p lt, show 0 ≤ π.e i p from sound.tube i p]⟩, rfl⟩)), ?_,
    fun U on => ⟨_, _, ⟨tendsto_ratio pv top U, fun i => tendsto_ratio pv (abs_first sound pos le i) U⟩, ?_⟩⟩
  · rw [Prod.fst_sub, Prod.fst_sum, e₁]; rfl
  simp only [Prod.snd_sub, Prod.snd_sum, Pi.sub_apply, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_smul, e₂ U on]

variable (leaf : Leaf F Z τ V W π N m r Det full)

theorem eventually_weights (pη : 0 < η) : ∀ᶠ k : ℕ in atTop, ∀ {U ε} {G : List (Norm.Term F (m + 1))}, 0 ≤ ε → Level F W k U → (∀ᶠ p in U, F.z p ≤ 2 * V p) → Freezes leaf.A leaf.ω U ε G →
    ∃ s : ℕ → ℝ, (∀ i, |s i| ≤ 1) ∧ (∀ i < k, Still F W U π i (s i) η) ∧ ‖F.cls (F.near F.z U) (frozen U G - ∑ i ∈ range k, (π.c i * s i) • π.Θ i)‖ ≤ ε * rate F ^ (m + 1) + η := by
  let := leaf.finite; have := rate_pos (F := F)
  obtain ⟨C, covers⟩ := leaf.tubed.covers
  filter_upwards [eventually_inv pη, eventually_all.2 fun c => eventually_still (leaf.charted.slender c) (leaf.charted.fit c) leaf.charted.one (leaf.shape c).choose_spec sound.div.2 sound.tube
    (fun _ => True.Tubes.hasForm_imaginary (A := leaf.A c)) sound.summable (covers c) 1] with k small still U ε G pε level on ice
  rw [one_div] at small
  by_cases! e : ∃ c, ∃ x ∈ (leaf.A c).Ω, (leaf.A c).Converges U x
  · obtain ⟨c, x, mem, conv⟩ := e
    exact (still c conv mem level on).imp fun s => .imp_right (.imp (fun h i lt => (h i lt).imp_left (.imp_right (·.trans small))) fun h => (h (ice.2.2 c)).trans (by grw [small]))
  exact ⟨0, by simp, fun i _ => still_off (leaf.tubed.escape i U ⟨level.pos, k + 2, level.mono fun p h => by push_cast; linarith⟩ on
    fun j => ⟨(on.and level.pos).mono fun _ h => by linarith, e j⟩) pη.le, by simp [ice.2.1 (⟨level.pos, e ·⟩)]; positivity⟩

theorem eventually_cancels (pη : 0 < η) : ∃ δ > 0, ∀ᶠ I : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ {U ε E v γ φ} {G : List (Norm.Term F (m + 1))}, ε ∈ Set.Icc 0 δ → Level F W k U →
    (∀ᶠ p in U, F.z p ≤ 2 * V p) → Freezes leaf.A leaf.ω U ε G → Ratios π E v U γ φ → 0 ≤ E → E ≤ v → v ≤ W ⊔ 0 →
      ‖F.cls (F.near F.z U) (γ • frozen U G - ∑ i ∈ range I, (π.c i * φ i) • π.Θ i)‖ ≤ η := by
  obtain ⟨S, pS, total⟩ := sound.exists_sum 0
  simp only [pow_zero, mul_one] at total
  have := rate_pos (F := F)
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pη (rate F ^ (m + 1) + 2 + S)
  obtain ⟨J, tail⟩ := (sound.summable q).vanishing (Iic_mem_nhds pδ)
  refine ⟨δ, pδ, (tendsto_finset_range.eventually_ge_atTop J).mono fun I big => ?_⟩
  filter_upwards [eventually_weights sound leaf pδ, eventually_ge_atTop I] with k weights late U ε E v γ φ G mem level on ice lim pos le top
  obtain ⟨s, one, still, near⟩ := weights mem.1 level on ice
  have pv := pos.trans le
  have first i (m : i ∈ range I) : ‖F.cls (F.near F.z U) ((π.c i * (s i * γ - φ i)) • π.Θ i)‖ ≤ |π.c i| * δ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    obtain ⟨z, edge⟩ | core := still i ((mem_range.1 m).trans_le late)
    · grw [z, zero_mul, zero_sub, abs_neg, abs_le_of_ratio (lim.2 i) pv zero_le_one (.of_forall (abs_first sound pos le i)), edge, one_mul]
    have : |φ i - s i * γ| ≤ 0 := le_of_forall_gt_imp_ge_of_dense fun a pa => abs_le_of_ratio (u := π.w i * (E ⊓ π.e i) - s i • E)
      (((lim.2 i).sub (lim.1.const_mul (s i))).congr fun _ => by dsimp; ring) pv pa.le <| by
        filter_upwards [le_near level.pos (core a pa), level] with p core level
        exact (core (E p) ⟨pos p, (le p).trans ((top p).trans (max_le le_rfl ((mul_nonneg k.cast_nonneg (F.nonneg p)).trans level.1.le)))⟩).trans (mul_le_mul_of_nonneg_left (le p) pa.le)
    grw [abs_sub_comm, this, zero_mul]; exact pδ.le
  have rest i (_ : i ∈ range k \ range I) : ‖F.cls (F.near F.z U) ((π.c i * s i) • π.Θ i)‖ ≤ |π.c i| * (i + 2) ^ q := by
    grw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, one, (sound.bounded i).cls, mul_one]
  rw [show γ • frozen U G - _ = γ • (frozen U G - ∑ i ∈ range k, (π.c i * s i) • π.Θ i + ∑ i ∈ range k \ range I, (π.c i * s i) • π.Θ i) + ∑ i ∈ range I, (π.c i * (s i * γ - φ i)) • π.Θ i by
    simp only [sum_sdiff_eq_sub (range_mono late), sub_add_sub_cancel, smul_sub, smul_sum, smul_smul, mul_sub, sub_smul, sum_sub_distrib, mul_comm γ, mul_assoc]]
  grw [map_add, norm_add_le, map_smul, norm_smul, map_add, norm_add_le, near, map_sum, map_sum, norm_sum_le_of_le _ rest, norm_sum_le_of_le _ first, ← sum_mul, total,
    Set.mem_Iic.1 (tail _ (sdiff_disjoint.mono_right big)), mem.2, Real.norm_eq_abs,
    abs_le_of_ratio lim.1 pv zero_le_one (.of_forall fun p => (abs_of_nonneg (pos p)).trans_le ((le p).trans (one_mul _).ge))]
  linarith

theorem exists_side (pη : 0 < η) : ∃ I k : ℕ, ∀ᶠ l : ℕ in atTop, ∀ {ζ v}, IsFrozen l V W D π (Freezes (m := m) leaf.A leaf.ω) ζ → trim F.z W D l ≤ v → v ≤ W ⊔ 0 →
    (∀ p, v p < F.z p → W p < F.z p) → ∃ x ∈ frozenValuePairs F v, Sloped F K (W ⊔ 0) (ζ - π.upto D I - x.1) (η + η) ∧ ∀ U : Ultrafilter P, (∀ᶠ p in U, 0 < F.z p) →
      ((∀ᶠ p in U, k * F.z p < W p) → ‖F.cls (F.near F.z U) (x.2 U)‖ ≤ η) ∧ ((∀ᶠ p in U, ¬k * F.z p < W p) → ∃ (γ : _) (φ : _) (G : List (Norm.Term F (m + 1))), Ratios π D v U γ φ ∧ |γ| ≤ 1 ∧
        x.2 U = γ • frozen U G - ∑ i ∈ range I, (π.c i * φ i) • π.Θ i ∧ (γ ≠ 0 → Freezes leaf.A leaf.ω U (1 / (l + 2)) G)) := by
  obtain ⟨⟨δ, pδ, cancels⟩, J, small⟩ := And.intro (eventually_cancels sound leaf pη) ((sound.summable q).vanishing (Iic_mem_nhds pη))
  obtain ⟨I, big, cancels⟩ := ((tendsto_finset_range.eventually_ge_atTop J).and cancels).exists
  obtain ⟨k, cancels⟩ := eventually_atTop.1 cancels
  refine ⟨I, k, ?_⟩
  filter_upwards [eventually_ge_atTop I, eventually_ge_atTop k, eventually_inv pδ] with l lI lk fine ζ v ⟨g, G, eq, formula, ice⟩ le top low
  have pos := sound.tidy.trim_nonneg l
  have inV {p} (q : 0 < trim F.z W D l p) : F.z p < V p ∧ W p < (2 * l + 4) * F.z p := (lt_min_iff.1 q).imp
    (fun q => by simpa using q.trans_le (sound.le p)) fun q => by simpa using q
  have div i : π.w i * (trim F.z W D l ⊓ π.e i) ∈ (whole P).Div := let ⟨_, e, _, k⟩ := sound.cutoff l; e ▸ tame_div (MvPolynomial.X_mem_supported.1 (k i).mem)
  have tail {E} (pos : 0 ≤ E) (le : E ≤ W ⊔ 0) (div : ∀ i, π.w i * (E ⊓ π.e i) ∈ (whole P).Div) : Sloped F K (W ⊔ 0) (π.upto E (2 * l + 5) - π.upto E I) η := by
    rw [Patches.upto, Patches.upto, ← sum_sdiff_eq_sub (range_mono (by omega))]
    exact (Sloped.sum (fun i => ((sound.bounded i).sloped le_sup_right (div i) one_pos (abs_first sound pos le i)).smul (π.c i)) _).mono
      (by simpa using small _ (sdiff_disjoint.mono_right big))
  obtain ⟨x, mem, e₁, e₂⟩ := exists_frozenValuePairs sound (v := v) g G I (eq ▸ pos) (eq ▸ le)
    (fun p lt => (congrFun eq p).trans ((pos p).eq_of_not_lt' fun q => (low p lt).not_gt ((inV q).1.trans_le (sound.depth.1 p)))) (eq ▸ div)
  rw [eq] at e₁ e₂ formula
  refine ⟨x, mem, ?_, fun U on => ?_⟩
  · convert (tail sound.nonneg sound.tidy.le fun i => tame_div (sound.tidy.tame_patch i)).add ((tail pos (le.trans top) div).smul (-1)) using 1
    exacts [by rw [e₁, formula]; module, by simp]
  obtain ⟨γ, φ, lim, e⟩ := e₂ U on
  have alive {k : ℕ} (deep : ∀ᶠ p in U, 0 < trim F.z W D l p → k * F.z p < W p) :
      (γ = 0 ∧ φ = 0) ∨ ∃ j ≥ k, Level F W j U ∧ (∀ᶠ p in U, F.z p ≤ 2 * V p) ∧ Freezes leaf.A leaf.ω U (1 / (l + 2)) G := by
    refine (U.em fun p => 0 < trim F.z W D l p).symm.imp (fun z => lim.zero sound.tube (z.mono fun p => (pos p).eq_of_not_lt')) fun q => ?_
    obtain ⟨j, a, b, level⟩ := exists_level (F := F) (W := W) (l := k) (L := 2 * l + 4) ((q.and deep).mono fun p h => ⟨h.2 h.1, mod_cast (inV h.1).2.le⟩)
    have inside := (q.and on).mono (q := fun p => F.z p ≤ 2 * V p) fun p h => by linarith [(inV h.1).1]
    exact ⟨j, a, level, inside, ice j (by omega) U level inside⟩
  refine ⟨fun deep => ?_, fun shallow => ⟨γ, φ, G, lim.congr (le_near on (sound.tidy.trim_eq (shallow.mono fun p h =>
      (not_lt.1 h).trans (mul_le_mul_of_nonneg_right (mod_cast lk.trans l.le_succ) (F.nonneg p))))),
    abs_le_of_ratio lim.1 (pos.trans le) zero_le_one (.of_forall fun p => (abs_of_nonneg (pos p)).trans_le ((le p).trans (one_mul _).ge)), e, fun ne => ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ | ⟨j, late, level, inside, ice⟩ := alive (deep.mono fun _ h _ => h)
    exacts [by simp [e, pη.le], e ▸ cancels j late ⟨by positivity, by simpa using fine⟩ level inside ice lim pos le top]
  exact ((alive (k := 0) (.of_forall fun p q => by simpa using (F.nonneg p).trans_lt ((inV q).1.trans_le (sound.depth.1 p)))).resolve_left (ne ·.1)).choose_spec.2.2.2

theorem exists_slants {κ} {ζ : ℕ → _} (ice : ∀ j, ∃ l ≥ j, IsFrozen l V W D π (Freezes (m := m) leaf.A leaf.ω) (ζ j)) (pε : 0 < ε) :
    ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∀ᶠ T in F.theories, Exact.Fit κ T → Near.Rules T F.C K → T.Dom 1 (W ⊔ 0) → Slope.IsBoundedBySlope T (W ⊔ 0) (ζ j - ζ i) ε := by
  have := rate_pos (F := F); have dW := sound.band.dW; have dz := F.dom.div
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε (10 + 6 * rate F ^ (m + 1))
  obtain ⟨I, k, side⟩ := exists_side sound leaf pη
  refine (eventually_atTop.1 (side.and (eventually_inv pη))).imp fun J side i li j lj => ?_
  obtain ⟨⟨a, la, fa⟩, b, lb, fb⟩ := And.intro (ice i) (ice j)
  let v := W ⊓ (2 * (a + b) + 4 : ℝ) • F.z ⊔ 0
  have top : v ≤ W ⊔ 0 := sup_le_sup_right inf_le_left _
  have low p : v p ≤ (2 * (a + b) + 4) * F.z p := max_le (min_le_right ..) (mul_nonneg (by positivity) (F.nonneg p))
  have one {l : ℕ} {ζ} (late : J ≤ l) (le : l ≤ a + b) (f) := (side l late).1 (ζ := ζ) (v := v) f (fun p => by
      have := mul_le_mul_of_nonneg_right (show (2 * l + 4 : ℝ) ≤ 2 * (a + b) + 4 by grw [le, Nat.cast_add]) (F.nonneg p)
      have := And.intro this (sound.tidy.le p)
      dsimp [v, trim] at this ⊢; generalize (2 * l + 4 : ℝ) * F.z p = x, (2 * (a + b) + 4 : ℝ) * F.z p = y at this; clear * - this; grind only [= min_def, = max_def]) top
    fun p lt => (min_lt_iff.1 (max_lt_iff.1 lt).1).resolve_right (le_mul_of_one_le_left (F.nonneg p) (show (1 : ℝ) ≤ 2 * (a + b) + 4 by norm_cast; omega)).not_gt
  obtain ⟨⟨x, mx, sx, hx⟩, y, my, sy, hy⟩ := And.intro (one (li.trans la) (by omega) fa) (one (lj.trans lb) (by omega) fb)
  have main := slants_of_frozenValuePairs (κ := κ) (Z := W ⊔ 0) (a := (η + η) + (η + η) * rate F ^ (m + 1)) (sub_mem my mx) (by unfold v; divisor) (by divisor) le_sup_right top (by positivity) low
    (by positivity) fun U on => by
    replace on := on.mono fun p q => pos_of_mul_pos_right (q.trans_le (low p)) (by positivity)
    rw [Prod.snd_sub, Pi.sub_apply]
    obtain deep | shallow := U.em fun p => k * F.z p < W p
    · rw [map_sub]; exact le_add_of_le_of_nonneg (norm_sub_le_of_le ((hy U on).1 deep) ((hx U on).1 deep)) (by positivity)
    obtain ⟨⟨γ, φ, G, lim, le, e, f⟩, γ', φ', G', lim', -, e', f'⟩ := And.intro ((hx U on).2 shallow) ((hy U on).2 shallow)
    obtain ⟨rfl, rfl⟩ := lim.unique lim'
    rw [e, e', sub_sub_sub_cancel_right, ← smul_sub, map_smul, norm_smul]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    obtain rfl | ne := eq_or_ne γ 0
    · rw [norm_zero, zero_mul]; positivity
    refine (mul_le_of_le_one_left (norm_nonneg _) le).trans ?_
    by_cases! e : ∃ c, ∃ x ∈ (leaf.A c).Ω, (leaf.A c).Converges U x
    swap
    · rw [(f ne).2.1 (⟨on, e ·⟩), (f' ne).2.1 (⟨on, e ·⟩), sub_self, map_zero, norm_zero]; positivity
    obtain ⟨c, x, mem, conv⟩ := e
    obtain ⟨⟨w, form, size⟩, w', form', size'⟩ := And.intro ((f ne).2.2 c x mem conv) ((f' ne).2.2 c x mem conv)
    exact (hasForm_sub form' form).norm_le conv mem on (sub_sub_sub_cancel_left w w' _ ▸ (size.sub size').of_le
      (by simpa using add_le_add (side a (li.trans la)).2 (side b (lj.trans lb)).2))
  filter_upwards [main, sx, sy, price_eventually_theory_constants_eq F] with T main sx sy price fit rules dom
  have same : slopeBoundConstant₂ F = Slope.slopeBoundConstant T := by rw [Slope.slopeBoundConstant, price.1, price.2]; rfl
  rw [same] at sx sy
  convert ((main fit).add (Slope.IsBoundedBySlope.sub (sy rules dom) (sx rules dom))).mono (b := ε) (by linarith) using 1
  rw [Prod.fst_sub]; ring

end FormsAsCovers.Summit.Exact.EventuallyAnglesNear
