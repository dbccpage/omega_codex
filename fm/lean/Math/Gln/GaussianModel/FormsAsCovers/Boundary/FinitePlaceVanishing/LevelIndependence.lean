import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.Restriction

noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests Support Half Finset Filter
open FormsAsCovers.Tests.Sheaves (thick_liesOn thick_top)
variable {n k : ℕ} {P Λ : Type} {S : Support P n} {u v e g g' B Z ψ H : P → ℝ} {O : Set P}

variable (S) in
def deep (e : P → ℝ) : Filter P where
  sets := {U | ∃ Z, Small S.chain Z ∧ ∀ p, |Z p| < e p → p ∈ U}
  univ_sets := ⟨0, .zero, by simp⟩
  sets_of_superset := fun ⟨Z, s, h⟩ l => ⟨Z, s, fun p q => l (h p q)⟩
  inter_sets := fun ⟨Z, s, h⟩ ⟨W, t, k⟩ => ⟨_, s.abs.add t.abs, fun p (q : |(|Z p| + |W p|)| < _) => ⟨h p (by grind), k p (by grind)⟩⟩

theorem deep_gt (s : Small S.chain Z) : ∀ᶠ p in deep S e, Z p < e p := ⟨Z, s, fun _ => (le_abs_self _).trans_lt⟩

theorem small_of_deep {C} (b : ∀ p, |u p| ≤ C * e p) (o : 0 ≤ e) : (∀ᶠ p in deep S e, u p = 0) → Small S.chain u := fun ⟨Z, s, h⟩ =>
  (s.smul C).of_le fun p => (lt_or_ge |Z p| (e p)).elim (fun l => by rw [show u p = 0 from h p l, abs_zero]; exact abs_nonneg _) fun l =>
    (b p).trans (by simpa using mul_le_mul (le_abs_self C) l (o p) (abs_nonneg C))

variable [Divisors P] [PseudoMetricSpace Λ] {π : Patch (allPlaces P) k Λ}

variable (S π) in
def Splits {κ : Type} (ρ : P → κ) : Prop := ∀ y, S.IsDiv ({p | ρ p = y}.indicator 1 * π.e)

theorem Splits.prod {κ κ' : Type} {ρ : P → κ} {ρ' : P → κ'} (a : Splits S π ρ) (b : Splits S π ρ') : Splits S π fun p => (ρ p, ρ' p) := fun ⟨x, y⟩ => by
  convert (a x).inf (b y) using 1
  ext p; by_cases h : ρ p = x <;> by_cases k : ρ' p = y <;> simp [h, k, show 0 ≤ π.e p from π.isLabel.nonneg p]

theorem splits_unit : Splits S π fun _ => () := fun _ => by simpa using (on_e (π := π)).1

variable (S π) in
def addressed : Subalgebra ℝ (P → ℝ) where
  carrier := {g | (∃ C, ∀ p, |g p| ≤ C) ∧ ∃ (κ : Type) (_ : Fintype κ) (ρ : P → κ) (w : κ → Weight Λ), Splits S π ρ ∧ ∀ᶠ p in deep S π.e, g p = w (ρ p) (π.label p)}
  add_mem' := fun ⟨⟨_, a⟩, _, _, _, w, s, x⟩ ⟨⟨_, b⟩, _, _, _, v, t, y⟩ => ⟨⟨_, fun p => (abs_add_le ..).trans (add_le_add (a p) (b p))⟩,
    _, inferInstance, _, fun z => w z.1 + v z.2, s.prod t, (x.and y).mono fun _ h => by simp [h]⟩
  mul_mem' := fun ⟨⟨_, a⟩, _, _, _, w, s, x⟩ ⟨⟨_, b⟩, _, _, _, v, t, y⟩ => ⟨⟨_, fun p => norm_mul_le_of_le (α := ℝ) (a p) (b p)⟩,
    _, inferInstance, _, fun z => w z.1 * v z.2, s.prod t, (x.and y).mono fun _ h => by simp [h]⟩
  algebraMap_mem' r := ⟨⟨|r|, fun _ => le_rfl⟩, _, inferInstance, _, fun _ => .const r, splits_unit, by simp⟩

theorem addressed_of_labelled : g ∈ labelled π → g ∈ addressed S π
  | ⟨b, w, e⟩ => ⟨b, _, inferInstance, _, fun _ => w, splits_unit, (deep_gt .zero).mono e⟩

theorem small_of_eq (a : ∃ C, ∀ p, |g p| ≤ C) (t : g' ∈ tame S π) (h : g =ᶠ[deep S π.e] g') : Small S.chain ((g - g') * π.e) := by
  obtain ⟨C, a⟩ := a
  obtain ⟨D, -, b⟩ := (sum_induction (s := univ) _ (IsBoundedDivisor S π) (fun _ _ => .add) (.of_le (zero_mem _) le_rfl π.isLabel.nonneg) fun x _ => t x).2
  rw [← mul_sum, sum_part] at b
  refine small_of_deep (C := C + D) (fun p => ?_) π.isLabel.nonneg (h.mono fun _ h => by simp [h])
  have : 0 ≤ π.e p := π.isLabel.nonneg p
  grw [sub_mul, Pi.sub_apply, abs_sub, b, Pi.mul_apply, abs_mul, a, abs_of_nonneg this, add_mul]

theorem sum_colours {κ : Type} [Fintype κ] {ρ : P → κ} (w : κ → Weight Λ) {p} (q : 0 < π.e p) :
    (∑ y, ofWeight π (w y) * (ψ * {p | ρ p = y}.indicator 1) : P → ℝ) p = ψ p * w (ρ p) (π.label p) := by
  classical simp [ofWeight, q, Set.indicator_apply, mul_comm]

theorem tame_of_addressed : g ∈ addressed S π → g ∈ tame S π := by
  intro ⟨⟨C, b⟩, κ, _, ρ, w, s, e⟩ x
  have t := (tame S π).sum_mem (t := univ) fun y _ => tame_mul (ofWeight_mem π (w y)) (tame_mul ((isWeights π).const 1) (tame_indicator (s y)))
  have z := small_of_eq ⟨C, b⟩ t ((e.and (deep_gt .zero)).mono fun p h => by rw [sum_colours w h.2, one_mul, h.1])
  have le (p) : |part π x p| ≤ π.e p := (abs_of_nonneg (part_nonneg x p)).trans_le ((part_le x p).trans inf_le_left)
  refine ⟨?_, |C|, abs_nonneg _, fun p => norm_mul_le_of_le (α := ℝ) ((b p).trans (le_abs_self C)) (le p)⟩
  refine add_sub_cancel _ (g * part π x) ▸ (t x).1.add (.of_small (z.of_le fun p => ?_))
  rw [← sub_mul]; simp only [Pi.mul_apply, abs_mul]; exact mul_le_mul_of_nonneg_left ((le p).trans (le_abs_self _)) (abs_nonneg _)

theorem cycle_sum {E κ : Type*} [Values E] (I : Degree S E) (V : S.Proper {π.e}) {G : κ → P → ℝ} (h : ∀ y, G y ∈ tame S π) (s : Finset κ) :
    cycle I π (∑ y ∈ s, G y) = ∑ y ∈ s, cycle I π (G y) :=
  (congrArg (cycle I π) (Submodule.coe_sum _ (fun y => ⟨_, h y⟩) s)).symm.trans (map_sum (cycleMap I V) _ s)

variable (S π) in
structure IsBand (B ψ Z : P → ℝ) (O : Set P) : Prop where
  div : IsDivisor B
  nonneg : 0 ≤ B
  vertical : S.Vertical {B}
  weight : ψ ∈ labelled π
  mem (p) : ψ p ∈ Set.Icc 0 1
  small : Small S.chain Z
  ge (p) : ψ p * π.e p ≤ B p + Z p
  le : ∀ p ∈ O, 0 < π.e p → B p ≤ ψ p * π.e p + π.main p + Z p

variable {ι : Type*} {F : Filter ι} [CountableInterFilter F] (A : Family S F) (h : IsBand S π B ψ Z O) (V : S.Proper {π.e})

include A h in
omit [CountableInterFilter F] in
theorem IsBand.exists_rest {C : Set P} (d : S.IsDiv (C.indicator 1 * π.e)) :
    ∃ R, IsDivisor R ∧ 0 ≤ R ∧ Small S.chain (ψ * C.indicator 1 * π.e + R - B) ∧ ∀ p ∈ O, p ∈ C → 0 < π.e p → 0 < R p → R p ≤ π.main p := by
  have on : IsBoundedDivisor S π (C.indicator 1 * π.e) := ⟨d, 1, zero_le_one, fun p => by
    by_cases m : p ∈ C <;> simp [m, abs_of_nonneg, show 0 ≤ π.e p from π.isLabel.nonneg p]⟩
  obtain ⟨R, a, b, s, le⟩ := exists_below A ((IsDiv.of_divisor h.div).sub (on.mul h.weight).1) h.small
  refine ⟨R, a, b, (s.abs.add h.small.abs).of_le fun p => ?_, fun p o m e q => ?_⟩
  · have := h.ge p
    have : 0 ≤ B p := h.nonneg p
    by_cases m : p ∈ C <;> simp [m, posPart] <;> grind
  have := le p q
  simp [m] at this; linarith [h.le p o e, le_abs_self (Z p)]

include h V

theorem IsBand.res_far {w} {t : ∀ i, (A.T i).Ob → ℝ} (s : ∀ p, 0 < π.e p → w (π.label p) ≠ 0 → p ∈ O) (far : ∀ᶠ i in F, π.IsFar (A.T i) w B (A.χ i) (t i)) :
    res A B t = (cycle A.degree π (ofWeight π w * ψ)).1 := by
  have d : S.IsDiv (Set.univ.indicator 1 * π.e) := by simpa using (on_e (π := π)).1
  obtain ⟨R, a, b, z, le⟩ := h.exists_rest A d
  simpa using res_eq_cycle (w := w) (t := t) A V h.div h.nonneg h.vertical (.of_small h.div h.nonneg (by simpa using .zero) le_rfl) h.weight h.mem (tame_indicator d)
    (by simp) (mem_div.1 π.isLabel.div) π.isLabel.nonneg (by simpa using .zero) a b z <| by
    filter_upwards [far, A.rich.eventually (π.vanishes (w := w) (mem_div.2 h.div) (mem_div.2 a) zero_le_one fun p r e ne => by
      simpa using le p (s p e ne) trivial e r)] with i far v
    exact ⟨far.additive, v _ _ _ ((A.test i).mono fun _ _ => trivial) far, fun _ _ _ x y => far.cycle x (y.mono fun _ _ => inf_le_right)⟩

theorem IsBand.exists_local {C : Set P} {w : Weight Λ} (d : S.IsDiv (C.indicator 1 * π.e)) (s : ∀ᶠ p in deep S π.e, p ∈ C → w (π.label p) ≠ 0 → p ∈ O) :
    ∃ e W, IsDivisor e ∧ 0 ≤ e ∧ (∀ p, 0 < e p → p ∈ C ∧ e p ≤ π.e p) ∧ Small S.chain W ∧ ∀ {B'}, IsDivisor B' → 0 ≤ B' → Fine S B' B →
    (∀ p, 0 < B' p → B' p ≤ B p - |W p|) → ∃ t, res A B t = (cycle A.degree π (ofWeight π w * (ψ * C.indicator 1))).1 ∧
    ∀ᶠ i in F, (A.T i).Additive ((A.T i).LiesOn B') (t i) ∧ (∀ M, (A.T i).LiesOn (B' - e) M → t i M = 0) ∧
      ∀ a b M, (A.T i).LiesOn (e ⊓ π.piece a b) M → t i M = (A.T i).op (π.form w a b) (A.χ i) M := by
  obtain ⟨R, dR, oR, sR, main⟩ := h.exists_rest A d
  obtain ⟨Y, sY, out⟩ := s
  obtain ⟨e, de, oe, se, le⟩ := exists_below A d sY
  have one (p) : (C.indicator 1 p : ℝ) ∈ Set.Icc 0 1 := by by_cases m : p ∈ C <;> simp [m]
  rw [posPart_eq_self.2 fun p => mul_nonneg (one p).1 (π.isLabel.nonneg p)] at se
  replace le (p) (q : 0 < e p) : p ∈ C ∧ e p ≤ π.e p ∧ |Y p| < π.e p := by have := le p q; by_cases m : p ∈ C <;> simp [m] at this ⊢ <;> grind
  refine ⟨e, _, de, oe, fun p q => ⟨(le p q).1, (le p q).2.1⟩, se.abs.add sR.abs, fun {B'} dB oB fine low => ?_⟩
  have cover (p) (q : 0 < B' p) : B' p ≤ e p + R p := by
    have := low p q
    have := mul_le_of_le_one_left (mul_nonneg (one p).1 (π.isLabel.nonneg p)) (h.mem p).2
    simp only [Pi.add_apply, Pi.abs_apply, Pi.sub_apply, Pi.mul_apply] at *
    linarith [le_abs_self (|e p - C.indicator 1 p * π.e p| + |ψ p * C.indicator 1 p * π.e p + R p - B p|), neg_abs_le (e p - C.indicator 1 p * π.e p),
      neg_abs_le (ψ p * C.indicator 1 p * π.e p + R p - B p)]
  let G (x : Option (Fin k × Fin k)) := x.elim R fun x => e ⊓ π.piece x.1 x.2
  have dG : ∀ x, IsDivisor (G x) := Option.forall.2 ⟨dR, fun _ => de.min (mem_div.1 (π.piece_div _ _))⟩
  have oG : ∀ x, 0 ≤ G x := Option.forall.2 ⟨oR, fun _ => le_inf oe (π.piece_nonneg _ _)⟩
  let ζ (x : Option (Fin k × Fin k)) := x.elim 0 fun x => π.form w x.1 x.2
  have edge (x : Fin k × Fin k) : ζ x ∈ (allPlaces P).null (G x ⊓ R) := by
    rw [show G x ⊓ R = π.piece x.1 x.2 ⊓ (e ⊓ R) by simp only [G, Option.elim]; ac_rfl]
    refine π.form_null zero_le_one fun p q z ne => ?_
    have ⟨a, b⟩ := lt_inf_iff.1 q
    exact inf_le_right.trans (by simpa using main p (out p (le p a).2.2 (le p a).1 ne) (le p a).1 z b)
  have agree : ∀ x y, ζ x - ζ y ∈ (allPlaces P).null (G x ⊓ G y)
    | none, none => by simp
    | some x, none => by simpa [ζ] using! edge x
    | none, some x => by rw [inf_comm]; simpa [ζ] using! edge x
    | some x, some y => Space.null_mono π.form_congr fun p _ => inf_le_inf inf_le_right inf_le_right
  have glue : ∀ᶠ i in F, ∃ t, (A.T i).Additive ((A.T i).LiesOn B') t ∧ ∀ x M, (A.T i).LiesOn (G x) M → t M = (A.T i).op (ζ x) (A.χ i) M := by
    filter_upwards [A.rich.eventually (Space.eventually_glue univ (fun x => mem_div.2 (dG x)) oG), A.rich.eventually
      (eventually_all.2 fun x => eventually_all.2 fun y => Space.eventually_null (agree x y) (mem_div.2 ((dG x).min (dG y))))] with i glue z
    obtain ⟨t, add, eq⟩ := glue (fun x => (A.T i).op (ζ x) (A.χ i)) (fun x => (thick_liesOn _).additive_act ((A.test i).mono fun _ _ => trivial).1 _)
      fun x y M m => by simpa [sub_eq_zero] using z x y ((A.test i).mono fun _ _ => trivial) m
    have up {M} (m : (A.T i).LiesOn B' M) : (A.T i).LiesOn (∑ x, G x) M := m.mono fun p q => (cover p q).trans <| by
      obtain ⟨a, b, eq⟩ := π.exists_piece p
      rw [Fintype.sum_option, Pi.add_apply, add_comm]
      refine add_le_add le_rfl (le_trans (le_inf le_rfl ?_) (single_le_sum (fun x _ => oG (some x)) (mem_univ (a, b)) p))
      exact eq ▸ (le_or_gt (e p) 0).elim (·.trans (π.isLabel.nonneg p)) (le p · |>.2.1)
    exact ⟨t, fun _ _ _ x a b c => add x (up a) (up b) (up c), fun x => eq x (mem_univ x)⟩
  obtain ⟨t, glue⟩ := skolem.1 glue
  have zero {i} (k : ∀ x M, (A.T i).LiesOn (G x) M → t i M = (A.T i).op (ζ x) (A.χ i) M) {M} (m : (A.T i).LiesOn R M) : t i M = 0 := by simpa [ζ] using k none M m
  refine ⟨t, res_eq_cycle A V dB oB (Fine.vertical ⟨dB, oB, 0, .zero, fun p => ?_⟩ h.vertical) fine h.weight h.mem (tame_indicator d) one de oe se dR oR sR
    (glue.mono fun i k => ⟨k.1, fun _ _ => zero k.2, fun a b M _ => k.2 (a, b) M⟩),
    glue.mono fun i k => ⟨k.1, fun M m => zero k.2 (m.mono fun p q => sub_le_iff_le_add'.2 (cover p ((oe p).trans_lt (sub_pos.1 q)))), fun a b => k.2 (a, b)⟩⟩
  have := low p
  have : 0 ≤ B p := h.nonneg p
  simp only [Pi.zero_apply]; grind

theorem IsBand.exists_test (legs : ∀ N ≠ 0, IsConvex fun p => legs (S.chain p) N) (cv : (allPlaces P).ConvexOn {p | 0 < B p} (-B)) (bd : π.Bounded H)
    (a : g ∈ addressed S π) (le : ∀ᶠ p in deep S π.e, |g p| ≤ 1 ∧ (g p ≠ 0 → p ∈ O)) : ∃ t B', res A B t = (cycle A.degree π (ψ * g)).1 ∧
    ∀ᶠ i in F, (A.T i).LiesOn B' ((A.sheaf i).obj {B}) ∧ ∀ ρ : ℝ, 1 ≤ ρ → ρ • (A.T i).H - H ∈ (A.T i).Nef →
      (A.T i).IsTest ((A.T i).LiesOn B') (k * (A.T i).price ρ ^ (k - 1) * (A.T i).cost 1 ^ 2) (t i) := by
  classical
  have ⟨_, κ, _, ρ, w, sp, eq⟩ := a
  replace eq : ∀ᶠ p in deep S π.e, g p = (w (ρ p)).clip (π.label p) := (eq.and le).mono fun p h => by simp [Weight.clip_apply, ← h.1, abs_le.1 h.2.1]
  choose e W de oe sub sW tests using fun y => h.exists_local (w := (w y).clip) A V (sp y) ((eq.and le).mono fun p h (m : ρ p = y) => m ▸ h.1 ▸ h.2.2)
  obtain ⟨N, z, C, q, big⟩ := sum_induction (s := univ) _ (Small S.chain) (fun _ _ => .add) .zero fun y _ => (sW y).abs
  have c := (legs N z).const_mul q
  have pos (p) := mul_nonneg q (legs_nonneg (S.chain p) N)
  let B' (p) := max (B p - C * Boundary.legs (S.chain p) N) 0
  have dB : IsDivisor B' := (h.div.sub c.isDivisor).max .zero
  have oB : 0 ≤ B' := fun _ => le_max_right ..
  have val {p} (q : 0 < B' p) : B' p = B p - C * Boundary.legs (S.chain p) N := by grind
  have fine : Fine S B' B := ⟨h.div, h.nonneg, _, ⟨N, z, C, q, fun p => (abs_of_nonneg (pos p)).le⟩, fun _ => sub_le_iff_le_add.1 (le_max_left ..)⟩
  choose t res_eq rule using fun y => tests y dB oB fine fun p q => (val q).trans_le <| sub_le_sub_left
    ((single_le_sum (fun y _ => abs_nonneg (W y)) (mem_univ y) p).trans (le_of_abs_le (big p))) _
  have tm (y) := tame_mul (ofWeight_mem π (w y).clip) (tame_mul h.weight (tame_indicator (sp y)))
  refine ⟨fun i => ∑ y, t y i, B', ?_, ?_⟩
  · rw [cycle_congr _ V (sum_mem fun y _ => tm y) (small_of_eq (mul_mem (addressed_of_labelled h.weight) a).1 (sum_mem (t := univ) fun y _ => tm y)
      ((eq.and (deep_gt .zero)).mono fun p k => by rw [sum_colours (fun y => (w y).clip) k.2, ← k.1]; rfl)), cycle_sum _ V tm]
    simp only [Submodule.coe_sum, ← res_eq]
    refine .trans ?_ (map_sum (Germ.coeAddHom (M := ℝ) F) _ univ)
    exact Germ.coe_eq.2 (.of_forall fun _ => by simp)
  let G (x : Option (κ × Fin k × Fin k)) := x.elim (B' - ∑ y, e y) fun x => e x.1 ⊓ π.piece x.2.1 x.2.2
  have apart {p x y} (a : 0 < e x p) (ne : y ≠ x) : e y p = 0 := (not_lt.1 fun b => ne ((sub y p b).1.symm.trans (sub x p a).1)).antisymm (oe y p)
  have main := Space.eventually_isTest (Y := allPlaces P) (Z := B') G (Option.forall.2 ⟨sub_mem (mem_div.2 dB) (sum_mem fun y _ => mem_div.2 (de y)),
    fun x => mem_div.2 ((de _).min (mem_div.1 (π.piece_div _ _)))⟩) (mem_div.2 dB) oB (by
      obtain ⟨v, m, e⟩ := cv
      refine ⟨_, IsConvex.add m c, fun p q => ?_⟩
      have := @e p (show 0 < B p by linarith [val q, pos p, show 0 < B' p from q])
      simp only [Pi.neg_apply] at this ⊢; linarith [val q]) 2 (fun p q => by
      by_cases! l : B' p ≤ 2 * G none p
      · exact ⟨_, l⟩
      simp only [G, Option.elim, Pi.sub_apply, Finset.sum_apply] at l
      obtain ⟨y, -, lt⟩ := exists_lt_of_sum_lt (s := univ) (f := 0) (g := (e · p)) (by simp; linarith)
      obtain ⟨a, b, eq⟩ := π.exists_piece p
      rw [Fintype.sum_eq_single y fun _ => apart lt] at l
      exact ⟨some (y, a, b), by simp [G, eq, (sub y p lt).2]; linarith⟩) one_le_two
  filter_upwards [liesOn A fine h.vertical dB oB, eventually_all.2 rule, A.rich.eventually main, A.rich.eventually
    (eventually_all.2 fun x : κ × _ × _ => π.normLE_form bd (w x.1).abs_clip_apply_le_one x.2.1 x.2.2)] with i on rule main norm
  refine ⟨on, fun r one nef => ?_⟩
  have := Sheaves.price_degreeNormBound_pos (T := A.T i) one
  refine main _ _ (by positivity) (fun _ _ _ x a b c => by simp [fun y => (rule y).1 x a b c, sum_add_distrib]) ?_
  rintro (_ | x) M m <;> rw [Finset.sum_apply]
  · rw [sum_eq_zero fun y _ => (rule y).2.1 M (m.mono fun p _ => inf_le_right.trans (sub_le_sub_left (single_le_sum (fun y _ => oe y) (mem_univ y) p) _)), abs_zero]
    exact mul_nonneg (by positivity) ((A.T i).mass_nonneg M)
  rw [Fintype.sum_eq_single x.1 fun y ne => (rule y).2.1 M (m.mono fun p q => by simp [apart (q.trans_le (inf_le_right.trans inf_le_left)) ne]),
    (rule x.1).2.2 _ _ M (m.mono fun _ _ => inf_le_right)]
  simpa using! (norm x r one nef thick_top (A.test i)).le (M := M) trivial

end FormsAsCovers.Boundary.FinitePlaceVanishing
