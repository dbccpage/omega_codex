import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.DiagonalConvergence
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.CuspFormDecay

namespace FormsAsCovers.Infinity.True.ResonantSeries

open Newton Thom Filter Topology
open FormsAsCovers.Infinity.Norm (Size by₁ Atlas Fibre Jet jet)
open Capelli (extend Mat Weights toForm)
open Polar (convex_divisor_aux_of_bounded)
open scoped MatrixGroups

noncomputable section

variable {P : Type} {Y : Tests.Space P} {F : Fibre Y} {n m k N : ℕ} {y₀ θ u c t L : ℝ}

section

variable {A : Atlas n F} {x : Point n} {v w : Jet n}

theorem jet_ext (h : ∀ p, part p v = part p w) : v = w := Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

theorem jet_sub (hx : x ∈ dom n) (U V : Forms n) : jet ⇑(U - V) x = jet U x - jet V x := jet_ext fun p => by
  simp only [part_sub, part_jet hx (EventuallyEq.refl _ _), map_sub, Forms.sub_apply]

theorem eventually_limit (h : A.WeakAtlasBound y₀) (m) : ∀ᶠ a in atTop, ∀ {ht : Mat n → ℝ} {f Z w}, (∀ g, 0 ≤ ht g) → Reduces A.Γ ht a → Inside A y₀ Z → (∀ γ ∈ A.Γ, Fixes γ f) →
    Regular f (2 * m) w → (FaintJet ht a (2 * m) 1 fun _ : Unit => jet w) → A.Limit Z m (jet w) :=
  (limit_of_regular_of_faintJet h m).mono fun _ k _ _ _ w p red inside fix reg faint =>
    k (w := fun _ => w) p red inside fix (fun _ => reg) (fun p M => (faint p M).imp fun _ l _ => l ()) fun p _ => ⟨0, by simp [-sub_self, part_sub]; simp [Size.zero]⟩

theorem limit_of_short (fit : Fit A y₀) (hθ : θ ∈ Set.Ioo 0 1) {Z} {η : Point n → Jet n} {V : ℕ → Forms n} {U : Forms n} (leaf : ∀ j, V j ∈ Capelli.leafForms n (2 * m))
    (fixed : ∀ j, ∀ γ ∈ A.Γ, right γ (V j) = V j) (each : ∀ j, A.Limit Z m (jet ⇑(V j - U))) (two : 2 ≤ L)
    (inside : ∀ x ∈ A.points Z, (∃ t, Beside A t x) ∧ Real.exp (-L) ≤ Thom.rho x)
    (short : ∀ p, Short A θ (2 * m + partDeg p) 0 fun j x => part p (η x) - partOp p (V j) x) : A.Limit Z m (η - jet U) := by
  obtain ⟨b, le⟩ := (eventually_all.2 fun p => (short p).le).exists
  refine Polar.limit_of_steps (C := L ^ b * (1 + θ)) hθ each fun x i => ?_
  obtain ⟨⟨t, h⟩, low⟩ := inside x i
  simp only [jet_sub h.inDom, sub_sub_sub_cancel_right]
  refine ⟨Tendsto.sub_const ?_ _, fun j => ?_⟩
  · have this (p) : Tendsto (fun j => part p (jet (V j) x)) atTop (𝓝 (part p (η x))) := by
      simpa [part_jet h.inDom (EventuallyEq.refl _ _)] using ((short p).null x).const_sub (part p (η x))
    exact (this 0).prodMk_nhds ((this 1).prodMk_nhds ((this 2).prodMk_nhds (this 3)))
  obtain ⟨y, same, -, unit⟩ := exists_unit h.inDom (one_mem A.Γ)
  have s : Spot A y t L := .of (h.same fit same) unit two (rho_same same ▸ low)
  have all (p) : Size (A.short y) (2 * m + partDeg p) (part p (jet ⇑(V (j + 1) - V j) y)) (L ^ b * (1 + θ) * θ ^ j) := by
    convert (le p s j).sub (le p s (j + 1)) using 1
    exacts [by rw [part_jet s.inDom .rfl]; simp, by ring]
  rw [← jet_sub h.inDom]
  exact (Atlas.Small.same ⟨all 0, all 1, all 2, all 3⟩ same (sub_mem (leaf _) (leaf _)).1
    (fun γ m => fixedBy_of fun x => by rw [← right_apply, map_sub, fixed _ γ m, fixed _ γ m]) (Norm.exists_global (isOpen_dom.mem_nhds s.inDom) (Forms.smooth _))).jetLE

def model (x : Point n) (v : ExteriorFockSpace (Idx n)) (a : Fin 3 → ExteriorFockSpace (Idx n)) : Jet n :=
  (v, by₁ (Thom.dyCovector true x) (a 0), by₁ (Thom.dyCovector false x) (a 1), by₁ (Thom.dyCovector true x) (by₁ (Thom.dyCovector false x) (a 2)))

def inputs (f : Weights n) : Fin 3 → Forms n := ![vary true (W f), -vary false (W f), vary true (-vary false (W f))]

theorem derived_inputs (f : Weights n) (i) : Derived f (inputs f i) := by
  fin_cases i; exacts [.vary _ .self, .neg (.vary _ .self), .vary _ (.neg (.vary _ .self))]

theorem excess_closed {T} (T0 : 0 ≤ T) (U) (f : Weights n) (hx : x ∈ dom n) (z : 0 < Thom.rho x) :
    (jet (stable (T + 1) (excess T U (toForm f))) x + tubeJet (2 * T + 5) f x - jet U x).2 = 0 := by
  obtain ⟨M, l⟩ := exists_scale (T + 1) z
  have this (p) (ne : p ≠ 0) : part p (jet (stable (T + 1) (excess T U (toForm f))) x) + part p (tubeJet (2 * T + 5) f x) - part p (jet U x) = 0 := by
    rw [part_jet hx ((excess_stable T0 U f).near hx l), part_jet hx (U := U) .rfl, tubeJet,
      part_jet (U := mul (cut (2 * T + 5)) (thomAt M (toForm f))) hx (eventually_of_mem ((isOpen_far (scale M)).mem_nhds
        ⟨hx, show scale M < Thom.rho x by nlinarith [scale_pos M]⟩) fun y m => by simp [Theta_eq m.1 m.2, thomAt_toForm, mul_smul])]
    fin_cases p <;> [simp at ne; skip; skip; skip] <;> simp [partOp, excess, normal, d₂_d₁_apply]
  exact Prod.ext (this 1 (by simp)) (Prod.ext (this 2 (by simp)) (this 3 (by simp)))

end

variable {A : Atlas (k + 2) F} {ht : Mat (k + 2) → ℝ} {f : Weights (k + 2)} {π : Scheme (k + 2)}

theorem good_add {f ω ω' X x v a} (h : Good A f ω X t x) (b : Beside A t x) (p : Size (A.short x) (2 * (k + 1)) v (c * t)) (q : ∀ i, Size (A.short x) (2 * (k + 1)) (a i) c)
    (e : ω' x = ω x + model x v a) : Good A f ω' (X + c) t x := by
  obtain ⟨a', eq, size⟩ := h.factor
  have := (q 0).nonneg
  constructor <;> rw [e]
  · exact ⟨a' + a, by simp [eq, model], fun i => (size i).plus (q i)⟩
  · exact h.value.add p (by grw [b.one, mul_one])
  · exact fun l => add_mul X c t ▸ (h.edge l).plus p
  exact fun l => (h.core l).imp (fun h => by rw [Prod.fst_add, add_sub_right_comm, add_mul]; exact h.plus p) (.imp fun _ => .imp_right (le_add_of_le_of_nonneg · this))

structure Tamed (ht : Mat (k + 2) → ℝ) (f : Weights (k + 2)) (V : Forms (k + 2)) : Prop where
  leaf : V ∈ Capelli.leafForms _ (2 * (k + 1))
  fixed {γ} : Fixes γ f → right γ V = V
  tame : (fun _ : Unit => V) ∈ tame (fun x : Point _ => ht x.1) Unit

theorem Tamed.sub {U V} (u : Tamed ht f U) (v : Tamed ht f V) : Tamed ht f (U - V) := ⟨sub_mem u.1 v.1, fun z => by rw [map_sub, u.2 z, v.2 z], Submodule.sub_mem _ u.3 v.3⟩

theorem diag_graph (π : Scheme (k + 2)) (j) (f : Weights (k + 2)) {b} (z : b ≠ 0) : diag (π.op j) (W f) - W f ∈ ideal _ b 0 := mem_ideal z <| by
  rintro x - rfl y
  rw [← value_of_mem (total_graph π j f z) y, value_eq, value_eq, Forms.sub_apply, diag_apply (total_fam π j)]; rfl

theorem Tamed.faint {V} (v : Tamed ht f V) (mod : IsModerate N ht) (zero : ∀ {b}, b ≠ 0 → V ∈ ideal _ b 0) (κ) : FaintJet ht κ (2 * (k + 1)) 1 fun _ : Unit => jet V := fun p M => by
  have D := isDifferentialOfDegree_partOp (n := k + 2) p
  refine ((enough_faint (d := 2 * (k + 1) + partDeg p) (k + 2) κ (by omega)).filter_mono (show pure (ops (k + 2) : Set (FormOperator _)) ≤ _ by simp [enough]) (ht := ht) (c := 1)
    (U := fun _ : Unit => partOp p V) (by simpa using mod.nonneg) (fun B b M => by simpa using v.tame _ (mul_mem b D.mem) M) (fun _ => D.hor v.leaf) M).imp fun C h i S x Q δ s l => ?_
  dsimp only; rw [part_jet s.mem .rfl]
  exact h.2 i S x Q δ s l (.inl (value_of_mem (D.keeps (P := fun U => U () ∈ ideal _ (detAt x) 0) (U := fun _ => _) (fun _ h => ⟨d₁_ideal h, d₂_ideal h⟩) (zero s.mem.2))
    (yAt_drop s.mem)))

theorem short_jet (fit : Fit A y₀) {O : ℕ → FormOperator _} (fam : ∀ j, O j ∈ fam _) {w : Point _ → _} {a : Fin 3 → Point _ → _} {C : ℕ → Forms _}
    (null : ∀ {U e D}, Derived f U → IsDifferentialOfDegree (e + 1) D → Short A (ratio u) (2 * (k + 1) + (e + 1)) 0 fun j => diag (D * O j) U)
    (value : Short A (ratio u) (2 * (k + 1)) 1 fun j x => w x - (diag (O j) (W f) - d₁ (d₂ (C j))) x)
    (factor : ∀ i, Short A (ratio u) (2 * (k + 1)) 0 fun j x => a i x - diag (O j) (inputs f i) x) (p) :
    Short A (ratio u) (2 * (k + 1) + partDeg p) 0 fun j x => part p (model x (w x) (a · x)) - partOp p (diag (O j) (W f) - d₁ (d₂ (C j))) x := by
  have dy {d X} (h : Short A (ratio u) d 0 X) (o) := (h.dy ratio_pos fit o).weaken ratio_pos (Nat.zero_le _)
  fin_cases p
  · exact value.weaken ratio_pos zero_le_one
  · refine ((dy (factor 0) true).add ratio_pos (null .self .one).neg).congr fun j x => ?_
    simp [part, partOp, model, d₁_diag (fam j), dY_eq_dyCovector, inputs]; abel
  · refine ((dy (factor 1) false).add ratio_pos (null .self .two).neg).congr fun j x => ?_
    simp [part, partOp, model, d₂_diag (fam j), dY_eq_dyCovector, inputs, d₂_d₁_apply]; abel
  refine ((((dy (dy (factor 2) false) true).add ratio_pos (null .self .both).neg).add ratio_pos (dy (null (derived_inputs f 0) .two) true).neg).add ratio_pos
    (dy (null (derived_inputs f 1) .one) false)).congr fun j x => ?_
  have swap (U : Forms (k + 2)) : wedgeDy false (wedgeDy true U) = 0 - wedgeDy true (wedgeDy false U) := ac_apply (ac_wedgeOp ..) U
  change by₁ _ (by₁ _ (a 2 x)) - d₁ (d₂ (diag (O j) (W f) - _)) x = _
  rw [d₂.map_sub, show d₂ (d₁ (d₂ (C j))) = 0 by simp [d₂_d₁_apply], sub_zero]
  simp only [d₂_diag (fam j), map_add, d₁_diag (ops_fam d₂_mem (fam j)), first_differential_wedgeDy, d₁_diag (fam j), swap]
  simp [dY_eq_dyCovector, inputs, mul_assoc]; abel

structure Tends (A : Atlas (k + 2) F) (θ : ℝ) (ht : Mat (k + 2) → ℝ) (f : Weights (k + 2)) (V : ℕ → Forms (k + 2)) (B : Fin 3 → ℕ → Forms (k + 2))
    (w : Point (k + 2) → ExteriorFockSpace (Idx (k + 2))) (a : Fin 3 → Point (k + 2) → ExteriorFockSpace (Idx (k + 2))) : Prop where
  tamed (j) : Tamed ht f (V j)
  start (i) : Tamed ht f (B i 0)
  graph (j) {b} : b ≠ 0 → V j - W f ∈ ideal _ b 0
  value : Short A θ (2 * (k + 1)) 1 fun j x => w x - V j x
  factor (i) : Short A θ (2 * (k + 1)) 0 fun j x => a i x - B i j x
  jets (p) : Short A θ (2 * (k + 1) + partDeg p) 0 fun j x => part p (model x (w x) (a · x)) - partOp p (V j) x

set_option maxHeartbeats 400000 in
theorem eventually_shape (fit : Fit A y₀) (py : 0 < y₀) : ∀ᶠ κ in atTop, ∀ {ht N f θ V B w a}, IsModerate N ht → (∀ g, 0 < ht g) → BoundedBy ht f → Reduces A.Γ ht κ →
    (∀ γ ∈ A.Γ, Fixes γ f) → θ ∈ Set.Ioo 0 1 → Tends A θ ht f V B w a → ∃ (ω : Point _ → Jet _) (b : _),
      (∀ x ∈ A.Ω, (ω x).2 = (model x (w x) (a · x)).2) ∧ IsShape y₀ A f ((2⁻¹ : ℂ) ^ (k + 1) • ω) b := by
  filter_upwards [fit.eventually_good, eventually_limit fit.crude (k + 1), fit.limit_tube py]
    with κ good limit tube ht N f θ V B w a mod pos bdd red fix hθ ⟨tamed, start, graph, value, factor, jets⟩
  have rest (j) := (tamed j).sub ⟨W_nice.leaf f, (·.right W_nice), W_nice.tame mod bdd⟩
  obtain ⟨T, T0, excess⟩ := excess_faint (κ := κ) (by omega) mod bdd
  obtain ⟨E, eE⟩ : ∃ E, E = jet (stable (T + 1) (Thom.excess T (W f) (toForm f))) + tubeJet (2 * T + 5) f - jet (W f) := ⟨_, rfl⟩
  have core : IsCore ht κ f (2 * T + 5) fun x => model x (V 0 x) (fun i => B i 0 x) + E x := by
    refine ⟨fun M => ?_, ?_⟩
    · refine (eventually_all.2 fun i => (enough_coeffs (one_mem _) κ).filter_mono (show pure (ops (k + 2) : Set (FormOperator _)) ≤ _ by simp [enough]) (wt := fun _ : Unit => ht)
        (fun _ => mod.nonneg) (start i).tame M).exists.imp fun C le S x Q δ s g => ?_
      refine ⟨fun i => B i 0 x, add_eq_left.2 (eE ▸ excess_closed T0 _ f s.mem s.pos), fun i => ?_⟩
      exact ((IsDifferentialOfDegree.id.hor (start i).leaf).size s.mem s.toFits (c := C * ht x.1 / bulk x ^ κ) zero_le_one
        (s.α.trans (by gcongr; exacts [zero_le_one.trans s.one, min_le_left ..])) (by convert (le i () x s.mem g).1 using 1; ext; simp [stretch_apply]) le_rfl).of_le
        (by simp only [add_zero, Nat.add_one_sub_one]; apply le_of_eq; ring)
    convert ((rest 0).faint mod (graph 0) κ 0).add (excess 0) using 3
    exacts [rfl, by simp [eE, part, model, jet, tubeJet]; abel]
  obtain ⟨b, good⟩ := good mod pos bdd red (by linarith) core
  obtain ⟨c, l₀, l₁⟩ := (value.le.and (eventually_all.2 fun i => (factor i).le)).exists
  obtain ⟨e, l₂, l₃⟩ := ((convex_divisor_aux_of_bounded fun L => L ^ b + L ^ c).and (convex_divisor_aux_of_bounded (· ^ b))).exists
  refine ⟨(fun x => model x (w x) (a · x)) + E, e, fun x mem => ?_, fun {Z L} l inside => ?_, fun {x t L} h l low => ?_⟩
  · have hx : x ∈ dom _ := ⟨(A.ne mem).1, (A.ne mem).2.2⟩
    exact add_eq_left.2 (eE ▸ excess_closed T0 _ f hx (mul_pos (Newton.len_pos fun z => (A.ne mem).2.1 (funext fun k => by simp [← sum_βC_mul hx, congrFun z])) (Newton.len_pos hx.1)))
  · have base : Inside A y₀ Z := ⟨9, _, (half_pos py).le, half_lt_self py, fun x i => let ⟨_, h⟩ := (inside x i).1
      ⟨(inside x i).2.1, by linarith [h.det_le.1, h.det_le.2, h.y_le]⟩⟩
    have := (limit_of_short (L := L + 1) fit hθ (tamed · |>.leaf) (fun j γ m => (tamed j).fixed (fix γ m)) (fun j => limit mod.nonneg red base fix
      ⟨fun x hx _ => Forms.smooth _ x hx, (rest j).leaf.1, (rest j).leaf.2, fun γ z x => by rw [← right_apply, (rest j).fixed z]⟩ ((rest j).faint mod (graph j) κ)) (by linarith)
      (fun x i => (inside x i).imp_right (·.2.trans' (by simp))) jets).linear
      ((limit mod.nonneg red base fix (excess_regular T0 (W_nice.leaf f) fun _ z => z.right W_nice) excess).linear
        (tube (T := 2 * T + 5) mod bdd red fix (by linarith) l inside) 1) 1
    convert this.linear this (2⁻¹ ^ (k + 1) - 1) using 1
    rw [eE]; module
  obtain ⟨y, same, unit, good, bounds⟩ := good h l low
  have s : Spot A y t L := .of (h.same fit same) unit l (rho_same same ▸ low)
  refine ⟨y, same, unit, (good_add (c := L ^ c) good (h.same fit same) (size_half (m := k + 1) ((l₀ s 0).of_le (by simp))) (fun i => size_half (m := k + 1) ((l₁ i s 0).of_le (by simp)))
    ?_).mono s.pos.le (l₂ L l), fun p q => (bounds p q).mono (l₃ L l)⟩
  simp only [Pi.smul_apply, Pi.add_apply, smul_add, add_right_comm _ (_ • E y)]
  simp [model, smul_sub]

def Mild (Γ : Subgroup SL(n, ℂ)) (f : Weights n) : Prop := ∃ u < (2⁻¹ : ℝ), ∀ a r, ∃ d π ht,
  IsModerate d ht ∧ (∀ g, 0 < ht g) ∧ BoundedBy ht f ∧ Reduces Γ ht a ∧ Serves π u ht f r

theorem eventually_affords [Grand.Limit.Divisors P] {L : Polar.Labels (k + 2) P} {κ} (atlas : L.IsAtlas A N κ y₀) (fit : Fit A y₀) (half : u < 2⁻¹) :
    ∀ᶠ a in atTop, ∀ {ht}, (∀ g, 0 < ht g) → Reduces A.Γ ht a → Affords y₀ u A fun γ => ht (γ · ·) :=
  ((Set.finite_le_nat (2 * (k + 1) + 2)).eventually_all.2 fun d _ => eventually_isSharpPolarisation atlas (lt_add_of_pos_right (d : ℝ) (sub_pos.2 half))).mono
    fun _ sharp _ pos red => ⟨fit, half, fun _ => pos _, fun d l => sharp d l (fun _ => pos _) red.polar⟩

theorem exists_shape [Grand.Limit.Divisors P] {L : Polar.Labels (k + 2) P} {κ} (atlas : L.IsAtlas A N κ y₀) (fit : Fit A y₀) (py : 0 < y₀) (fix : ∀ γ ∈ A.Γ, Fixes γ f)
    (mild : Mild A.Γ f) : ∃ ω b, IsShape y₀ A f ω b := by
  obtain ⟨u, half, mild⟩ := mild
  obtain ⟨κ, r, shape⟩ := ((eventually_affords atlas fit half).and (eventually_shape fit py)).exists
  obtain ⟨d, π, ht, mod, pos, bdd, red, serves⟩ := mild κ 1
  replace r := r pos red
  obtain ⟨w, value⟩ := exists_value serves fix r
  choose a factor using fun i => (derived_inputs f i).exists_limit serves fix r
  have tamed {U} (v : Derived f U) (j) : Tamed ht f (diag (π.op j) U) := ⟨v.total_leaf π j, v.total_fixed π j, v.tame (firm_partial_sum_op π j) mod bdd⟩
  obtain ⟨ω, b, -, shape⟩ := shape (B := fun i j => diag (π.op j) (inputs f i)) mod pos bdd red fix r.ratio ⟨tamed .self, fun i => tamed (derived_inputs f i) 0, (diag_graph π · f), value, factor,
    by simpa using short_jet (w := w) (C := 0) fit (total_fam π) (·.null serves fix r) (by simpa) factor⟩
  exact ⟨_, b, shape⟩

end

end FormsAsCovers.Infinity.True.ResonantSeries
