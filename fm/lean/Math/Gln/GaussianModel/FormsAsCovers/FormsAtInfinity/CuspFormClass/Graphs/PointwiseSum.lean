import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.GreenSeries
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.ClosedFormCombination
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.BaseCoordinates

namespace FormsAsCovers.Infinity.True.Single

open Tests Filter Topology Finset FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)

variable {P ι : Type} {Y : Space P} {m : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V V₀ W D u v : P → ℝ} {y₀ η R : ℝ} {g : F.coords} {ζ : ℕ → Tests.Poly P}

theorem isFactor_of_onBase (h : OnBase Z g R) : IsFactor Y F.z Z g :=
  (isFactor_iff (F := { F.toFibre with H := Z, dom := h.fibre })).2 ⟨⟨R, h.pos.le, h.le⟩, ⟨R, h.pos.le, h.first⟩, _, sq_nonneg R, h.second⟩

theorem IsFactor.mul (h : IsFactor Y F.z Z u) (k : IsFactor Y F.z Z v) (dom : Y.Dominates Z F.z) : IsFactor Y F.z Z (u * v) :=
  have e {g} := isFactor_iff (F := { F.toFibre with H := Z, dom }) (g := g); e.2 (mul_mem (e.1 h) (e.1 k))

theorem IsFactor.onBase (h : IsFactor Y F.z Z u) (dom : Y.Dominates Z F.z) (above : F.H - Z ∈ Y.Convex) : ∃ (g : F.coords) (R : _), OnBase Z g R ∧ g.1 = u := by
  obtain ⟨R, one, le, a, b⟩ := h
  have p := one_pos.trans_le one
  have up {c : ℝ} {u} (d : Y.Dominates (c • Z.1) u) (p : 0 ≤ c) : F.Dom c u := d.mono (smul_sub c F.H _ ▸ Y.Convex.smul_mem p above)
  replace b := b.mono (H' := R ^ 2 • Z.1) (sub_smul (R ^ 2) R Z.1 ▸ Y.Convex.smul_mem (by nlinarith) Z.2)
  exact ⟨⟨u, ⟨R, p.le, le⟩, ⟨R, p.le, up a p.le⟩, _, sq_nonneg R, up b (sq_nonneg R)⟩, R, ⟨⟨p, le, up a p.le, up b (sq_nonneg R)⟩, dom, a, b⟩, rfl⟩

variable (m F Z) in
theorem exists_slight : ∃ C, ∀ {A : Norm.Atlas (m + 2) F.toFibre} {U : Ultrafilter P} {x t g R}, A.Converges U x → Beside A t x → (∀ᶠ p in U, 0 < F.z p) → OnBase Z g R →
    IsNarrow A Z → ∀ Λ : Jet _ →ₗ[ℝ] F.Local (F.near F.z U), (∀ {Θ w} {f : F.coords} {h : Fn _}, HasForm A x (m + 1) Θ w → (Around A x fun p y => f.1 p = h.1 y) →
      Λ (times x h w) = F.co (F.near F.z U) (g * f) * F.cls (F.near F.z U) Θ) → ∀ {θ c}, IsSlight (A.short x) x θ c →
        ∃ Q ∈ F.polys, F.cls (F.near F.z U) Q = Λ θ ∧ HasScaleNormBound F Z U Q (C * R * c) 0 := by
  refine ⟨673 * largeScaleNormConstant F Z * rate F ^ (m + 1), ?_⟩
  rintro A U x t g R conv beside on h narrow Λ prod θ c ⟨value, a, factor, size⟩
  have mem := beside.mem; have ne := (A.ne mem).2.2; have := h.pos; have := large_scale_norm_const_pos (F := F) (Z := Z)
  have := beside.pos
  obtain ⟨up, low⟩ := beside.det_le
  have part {β} (m : β ∈ ({reDet, imDet} : Set (Fn _))) (flat : hessianLinearMap x β = 0) (N) := h.exists_part (N := N) conv mem on (pow_pos beside.pos 7)
    (pow_le_one₀ beside.pos.le beside.one) flat (by simpa only [← pow_mul] using narrow x mem beside.det t beside.pos beside.eq β m)
  choose b₀ e₀ l₀ s₀ using part (.inl rfl) (linear_det ne 2⁻¹ 2⁻¹ (funext fun y => by simp [cx, reDet, Complex.re_eq_add_conj]; ring)).2.2
  choose b₁ e₁ l₁ s₁ using part (.inr rfl)
    (linear_det ne (2 * Complex.I)⁻¹ (-(2 * Complex.I)⁻¹) (funext fun y => by simp only [cx, imDet, Complex.im_eq_sub_conj]; ring)).2.2
  obtain ⟨v, sv, sum⟩ := exists_base ne low size
  choose Q form using fun k => exists_form (m := m + 1) mem (sv k)
  obtain ⟨Θ, first⟩ := exists_form (m := m + 1) mem value
  have flat {Θ v} (h : HasForm A x (m + 1) Θ v) := prod (f := 1) (h := 1) h (.of_forall fun _ _ _ => rfl)
  simp only [one_times, mul_one] at flat
  let f N : Fin 3 → F.coords := ![b₀ N, b₁ N, (2 * reDet.1 x) • b₀ N + (2 * imDet.1 x) • b₁ N + b₀ N * b₀ N + b₁ N * b₁ N]
  have term N k : Λ (0, (times x (baseFn k) (v k)).2) = F.co (F.near F.z U) (g * f N k) * F.cls (F.near F.z U) (Q k) := by
    have := prod (f := f N k + (baseFn k).1 x • 1) (h := baseFn k) (form k) ((Eventually.and (e₀ N) (e₁ N)).mono fun y e p a => by
      fin_cases k <;> simp [f, baseFn, e.1 p a, e.2 p a]; ring)
    rw [mul_add, map_add, add_mul, mul_smul_comm, mul_one, map_smul, smul_mul_assoc, ← flat (form k), ← Λ.map_smul, ← sub_eq_iff_eq_add, ← Λ.map_sub] at this
    exact (congrArg Λ (Prod.ext (sub_self _).symm (by simp))).trans this
  have poly N : X (F.z * g.1) * Θ + ∑ k, X (F.z * (g * f N k).1) * Q k ∈ F.polys :=
    add_mem (mul_mem (X_mem g.2.one) first.mem) (sum_mem fun k _ => mul_mem (X_mem (g * f N k).2.one) (form k).mem)
  have eq N : F.cls (F.near F.z U) (X (F.z * g.1) * Θ + ∑ k, X (F.z * (g * f N k).1) * Q k) = Λ θ := by
    simp only [map_add (F.cls _), map_sum, map_mul (F.cls _), co_apply, ← term, ← flat first]
    rw [← map_sum, ← Λ.map_add]
    exact congrArg Λ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum, sum, factor]))
  refine ⟨_, poly 0, eq 0, fun N => ?_⟩
  have small k : ‖coLong N F Z (F.near F.z U) (g * f N k)‖ ≤ ![1, 1, 14] k * (2 * R * t ^ 7 * largeScaleNormConstant F Z / (N + 1)) := by
    fin_cases k
    · simpa [f] using l₀ N
    · simpa [f] using l₁ N
    change ‖coLong N F Z _ (g * (_ + _ + _ + _))‖ ≤ 14 * _
    simp only [mul_add, mul_smul_comm, map_add, map_smul]
    grw [norm_add_le, norm_add_le, norm_add_le, norm_smul, norm_smul, l₀, l₁, s₀, s₁, norm_mul, norm_mul,
      show ‖reDet.1 x‖ ≤ 3 from (Complex.abs_re_le_norm _).trans up, show ‖imDet.1 x‖ ≤ 3 from (Complex.abs_im_le_norm _).trans up]
    simp only [Real.norm_ofNat]; linarith
  have main := norm_sum_le_of_le Finset.univ fun k _ => norm_mul_le_of_le (small k) ((norm_long (form k).mem).trans ((form k).norm_le conv mem on (sv k)))
  simp only [← coLong_apply, ← map_mul, ← map_sum] at main
  have := value.nonneg; have := rate_pos (F := F)
  grw [cls_long (poly 0) (poly N) ((eq 0).trans (eq N).symm), map_add, norm_add_le, main, hasScaleNormBound_mul g.2.one h.pos h.first first.mem (first.norm_le conv mem on value) N]
  simp only [Fin.sum_univ_three, Matrix.cons_val]
  grw [pow_le_one₀ (n := 7) beside.pos.le beside.one]; apply le_of_eq; ring

theorem root_near {d w : ℂ} (big : 3 / 5 ≤ ‖d‖) (near : ‖w - d ^ 4‖ ≤ 1 / 500) : letI c := d * ((w / d ^ 4).log / 4).exp; c ^ 4 = w ∧ 2⁻¹ < ‖c‖ ∧ ‖d - c‖ ≤ ‖c‖ / 16 := by
  have ne := pow_ne_zero 4 (norm_pos_iff.1 (show 0 < ‖d‖ by linarith))
  have small : ‖w / d ^ 4 - 1‖ ≤ 1 / 64 := by grw [div_sub_one ne, norm_div, near, norm_pow, ← big]; norm_num
  have log := (norm_log_le (small.trans (by norm_num))).trans small
  rw [add_sub_cancel] at log
  have close : ‖d - d * ((w / d ^ 4).log / 4).exp‖ ≤ ‖d‖ * (2 * (1 / 64)) := by grw [← mul_one_sub, norm_mul, norm_sub_rev, Complex.norm_exp_sub_one_le (by linarith), log]
  have := norm_sub_norm_le d (d * ((w / d ^ 4).log / 4).exp)
  refine ⟨?_, by linarith, by linarith⟩
  rw [mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0), Complex.exp_log fun z => by norm_num [z] at small, mul_div_cancel₀ _ ne]

variable (Z V W) (A : ι → Norm.Atlas m F.toFibre) in
structure IsDet (Det : P → ℂ → ℝ → Prop) : Prop where
  label {k p x} : (A k).At p x → x ∈ (A k).Ω → Det p (detAt x) ‖yAt x‖
  range (L : ℝ) : ∃ r > 0, ∀ {p d y}, Det p d y → 0 < V p → ‖d‖ ∈ Set.Icc (3 / 5) 2 ∧ (W p ≤ L * F.z p → r ≤ y)
  lifts : ∀ r > 0, ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → ∃ f, IsFactor Y F.z Z f ∧ ∀ {p d y}, Det p d y → ‖d‖ ∈ Set.Icc 2⁻¹ 3 → r ≤ y → f p = ψ (d ^ 4)

set_option maxHeartbeats 1000000 in
theorem Charted.exists_sum [Fintype ι] {A : ι → Norm.Atlas (m + 2) F.toFibre} {q π K Det ω} {Δ : ι → _} {G : ℂ → _} (h : Charted Z τ V W y₀ η A) (s : Sound q F Z τ V W D π K)
    (above : F.H - Z ∈ Y.Convex) (below : V₀ + F.z ≤ V) (computes : Computes m A τ V W D ω ζ) (mem : ∀ i, ζ i ∈ F.polys)
    (det : IsDet Z V W A Det) (expands : ∀ k, Expands (A k) (ω k) (Δ k))
    (series : ∀ b, 2⁻¹ < ‖b‖ → IsSeries Z τ V₀ W b A ω Δ (G b)) (L) {a} (pa : 0 < a) : ∃ (J : Type) (_ : Fintype J) (b : J → ℂ) (g : J → F.coords),
      (∀ j, 2⁻¹ < ‖b j‖ ∧ IsFactor Y F.z Z (g j) ∧ ∀ p d y, Det p d y → (F.z * (g j).1) p ≠ 0 → ∃ c, c ^ 4 = b j ^ 4 ∧ ‖d - c‖ ≤ ‖b j‖ / 16) ∧
      Tends F Z τ W V₀ L (fun i => ζ i - ∑ j, poly (g j) (G (b j) i)) a := by
  obtain ⟨g, eg, base, -⟩ := s.cutoff L
  generalize (L + 2 : ℝ) ^ q = R at base
  obtain ⟨C, taylor⟩ := (eventually_all.2 expands).exists
  obtain ⟨⟨B, -, grid⟩, C', slight⟩ := And.intro exists_stencil (exists_slight m F Z)
  obtain ⟨δ, pδ, fine, small⟩ := (((Continuous.tendsto' (f := fun δ : ℝ => C' * R * (10 ^ 6 * (B ^ 2 * (1 + 20 * C * 64 ^ 3) * δ))) (by fun_prop) 0 0 (by simp)).eventually_le_const
    pa).and (eventually_le_nhds (show (0 : ℝ) < 1 / 2000 by simp))).exists_gt
  obtain ⟨J, _, node, κ, grid⟩ := grid δ pδ
  obtain ⟨r, pr, range⟩ := det.range (2 * L + 4)
  replace range {p d y} has on deep := (@range p d y has on).imp_right (· deep)
  have lift j : ∃ f : F.coords, IsFactor Y F.z Z f ∧ ∀ {p d y}, Det p d y → ‖d‖ ∈ Set.Icc 2⁻¹ 3 → r / 2 ≤ y → f.1 p = gridWeight κ 0 0 j (d ^ 4) := by
    obtain ⟨_, k⟩ := det.lifts _ (half_pos pr) (gridWeight κ 0 0 j) (((grid.smooth _).comp Complex.reCLM.contDiff).mul ((grid.smooth _).comp Complex.imCLM.contDiff))
    obtain ⟨f, -, -, rfl⟩ := k.1.onBase base.fibre above
    exact ⟨f, k⟩
  choose f factor value using lift
  have root j : ∃ b : ℂ, 2⁻¹ < ‖b‖ ∧ ∀ {c}, c ^ 4 = corner node j → 2⁻¹ < ‖c‖ → c ^ 4 = b ^ 4 ∧ ‖c‖ = ‖b‖ := by
    by_cases! k : ∃ c : ℂ, c ^ 4 = corner node j ∧ 2⁻¹ < ‖c‖
    · exact k.imp fun b k => ⟨k.2, fun e _ => ⟨e.trans k.1.symm, by simpa using congrArg norm (e.trans k.1.symm)⟩⟩
    exact ⟨1, by norm_num, fun e lt => (lt.not_ge (k _ e)).elim⟩
  choose b big root using root
  replace factor j := (isFactor_of_onBase base).mul (factor j) base.fibre
  have lives j p d y (has : Det p d y) (ne : (F.z * (g * f j).1) p ≠ 0) : ∃ c, c ^ 4 = b j ^ 4 ∧ ‖d - c‖ ≤ ‖b j‖ / 16 := by
    rw [Subalgebra.coe_mul, ← mul_assoc, eg, Pi.mul_apply, mul_ne_zero_iff] at ne
    have on : 0 < V p ∧ W p ≤ (2 * L + 4) * F.z p := by
      have a := ne.1; have b := s.nonneg p; have c := s.le p; have d := F.nonneg p
      dsimp [trim] at a b c d; clear * - a b c d; grind
    obtain ⟨⟨low, up⟩, deep⟩ := range has on.1 on.2
    obtain ⟨e, lt, near⟩ := root_near low ((grid.close (value j has ⟨by linarith, by linarith⟩ (by linarith) ▸ ne.2)).trans (by linarith))
    exact ⟨_, (root j e lt).1, (root j e lt).2 ▸ near⟩
  have sizes j : ∃ R, Sized (g * f j) R := let ⟨u, R, on, e⟩ := (factor j).onBase base.fibre above; ⟨R, (Subtype.ext e : u = g * f j) ▸ on.toSized⟩
  choose R' sizes using sizes
  refine ⟨J × J, inferInstance, b, (g * f ·), fun j => ⟨big j, factor j, lives j⟩, ?_⟩
  have polys i := sub_mem (mem i) (sum_mem (t := univ) fun j _ => poly_mem (g * f j) (G (b j) i))
  refine .of_mul polys (R * linearApproxConst m F + ∑ j, R' j * linearApproxConst m F) fun ε pε => ?_
  have pK := linearApproxConst_pos (F := F) (m := m)
  filter_upwards [computes L ε pε, eventually_all.2 fun j => (series _ (big j)).frozen L _ (lt_min pε (pow_pos pδ 3))] with i computes frozen U spot
  replace frozen j := frozen j U spot
  obtain ⟨fin, ⟨l, lt, level⟩, on⟩ := spot
  have inside : ∀ᶠ p in U, F.z p ≤ V p ∧ W p ≤ L * F.z p := (on.mono fun p on => (le_add_of_nonneg_left on.le).trans (below p)).and
    (level.mono fun p h => h.2.trans (mul_le_mul_of_nonneg_right (mod_cast lt) (F.nonneg p)))
  replace computes := computes U fin inside
  by_cases! conv : ∃ k, ∃ x ∈ (A k).Ω, (A k).Converges U x
  swap
  · refine (slim_of_norm_cls_le (b := 0) (polys i) ?_).mono pa.le (mul_nonneg pε.le (add_nonneg (mul_pos base.pos pK).le (sum_nonneg fun j _ => (mul_pos (sizes j).pos pK).le)))
    simp only [map_sub, map_sum, computes.1 (⟨fin.1, conv ·⟩), (frozen _).1 (⟨fin.1, conv ·⟩), sum_const_zero, sub_zero, norm_zero, le_rfl]
  obtain ⟨k, x, m₀, conv⟩ := conv
  obtain ⟨t, beside, -⟩ := ((h.slender k).exists_low (h.fit k) h.one).exists.choose_spec conv m₀ level ((fin.1.and inside).mono fun _ h => h.1.trans_le h.2.1)
  obtain ⟨x, same, taylor⟩ := taylor k beside
  replace beside := beside.same (h.fit k) same; replace conv := converges_same conv same
  have bounds : ∀ᶠ p in U, ∀ y ∈ (A k).Ω, (A k).At p y → ‖detAt y‖ ∈ Set.Icc (3 / 5) 2 ∧ r ≤ ‖yAt y‖ :=
    (fin.1.and inside).mono fun p ⟨z, a, b⟩ y m has => range (det.label has m) (z.trans_le a) (by nlinarith [L.cast_nonneg (α := ℝ)])
  have cont := (Polar.continuous_det.norm.continuousAt (x := x))
  obtain ⟨low, up⟩ := mem_of_converges conv beside.mem cont isClosed_Icc (bounds.mono fun _ h y m a => (h y m a).1)
  have deep := mem_of_converges conv beside.mem (continuousAt_y beside.mem) (isClosed_Ici (a := r)) (bounds.mono fun _ h y m a => (h y m a).2)
  have around j : Around (A k) x fun p y => (f j).1 p = (grid.bump j).1 y := by
    filter_upwards [(A k).isOpen.mem_nhds beside.mem, cont (Icc_mem_nhds (a := 2⁻¹) (b := 3) (by linarith) (by linarith)),
      (continuousAt_y beside.mem).eventually_const_le ((half_lt_self pr).trans_le deep)] with y m a b p has using value j (det.label has m) a b
  choose Θ v form size near using fun j => (frozen j).2 k x beside.mem conv
  obtain ⟨Λ, norm, prod, eq⟩ := base.toSized.exists_linear conv beside.mem fin.1 m
  obtain ⟨Q, mQ, eQ, slim⟩ := slight conv beside fin.1 base (h.narrow k) Λ prod (grid.isSlight (v := v) pδ (by linarith) taylor ⟨by linarith, by linarith⟩ fun j close => by
    obtain ⟨e, lt, near⟩ := root_near low (close.trans (by linarith))
    exact (size j _ (root j e lt).1 (by linarith [(root j e lt).2])).of_le (min_le_right ..))
  obtain ⟨_, w, present, close, e⟩ := computes.2 k x beside.mem conv
  replace e := (e g (eg ▸ s.tidy.trim_eq (inside.mono fun p h => h.2.trans (mul_le_mul_of_nonneg_right (by simp) (F.nonneg p))))).trans (eq present)
  have error := norm_add_le_of_le (norm _ _ close) (norm_sum_le_of_le univ fun j _ => (near j (sizes j) (.inl fun k p x m has => lives j p _ _ (det.label has m))).trans
    (mul_le_mul_of_nonneg_right (min_le_left ..) (mul_pos (sizes j).pos pK).le))
  simp only [← prod (form _) (around _), sum_sub_distrib, ← mul_sum] at error
  rw [← mul_add, ← linearApproxConst, ← norm_neg] at error
  simpa only [add_neg_cancel_right, zero_add, _root_.add_zero] using (slim_of_norm_cls_le (U := U) (add_mem (polys i) mQ) (le_of_eq_of_le (congrArg _ (by
    simp only [map_add, map_sub, map_sum, eQ, e]; ring)) error)).add (show HasScaleNormBound F Z U (-Q) a 0 from fun N => by rw [map_neg, norm_neg]; exact slim.mono fine le_rfl N)

end FormsAsCovers.Infinity.True.Single
