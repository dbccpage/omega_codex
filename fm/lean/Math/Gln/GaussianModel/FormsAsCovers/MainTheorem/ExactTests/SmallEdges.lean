import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.PatchWeights

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.True.Wall (Data Scale)
open FormsAsCovers.Infinity.Norm.Setup (tame_div)
open FormsAsCovers.Near.Copy (whole isWhole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X)
variable {P : Type} [Divisors P] {G D E u : P → ℝ} {Θ : Tests.Poly P} {m i : ℕ} {S : Data (whole P)} {π : Patches P}

variable (S) in
def bounded : Submodule ℝ (ℕ → Tests.Poly P) where
  carrier := {θ | ∃ b, ∀ᶠ x : Scale P in S.late, NormOn x.T (fun _ => True) (θ x.l) (b * x.s)}
  zero_mem' := ⟨0, .of_forall fun _ _ _ _ _ _ => by simp⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, (h.and k).mono fun _ h _ _ t _ m => by
    grw [Pi.add_apply, map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, h.1 t m, h.2 t m]; linarith⟩
  smul_mem' c θ := fun ⟨b, h⟩ => ⟨|c| * b, h.mono fun _ h _ _ t _ m => by grw [Pi.smul_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, h t m]; linarith⟩

theorem exists_dom (tame : u ∈ S.F.Tame) : ∃ A, ∀ᶠ x : Scale P in S.late, x.T.Dom A u :=
  let ⟨R, _, d⟩ := tame; ⟨_, S.theories (Near.Arch.eventually_dom (d.mono (lt_add_one R).le) (by positivity))⟩

theorem beyond_eq {l : ℕ} {p} (le : E p ≤ max (S.W p) 0) (deep : 0 < S.deep (l + 1) p) : beyond S E l p = E p := by
  have : 0 ≤ S.F.z p := S.F.nonneg p
  refine min_eq_left (le.trans (max_le ?_ ?_)) <;> dsimp at deep ⊢
  · grw [← le_max_left]; push_cast at deep; nlinarith [l.cast_nonneg (α := ℝ)]
  · positivity

theorem mem_bounded (h : S.IsEdge G Θ) (tame : E ∈ S.F.Tame) (p : 0 ≤ E) (le : E ≤ G) (low : E ≤ S.W ⊔ 0) : (fun l => X (beyond S E l) * Θ) ∈ bounded S := by
  obtain ⟨tiny, a, pa, slope⟩ := mem_mild h (tame_div tame) (sup_div S.band.dW (zero_mem _)) p le low
  obtain ⟨⟨b, pb, c, pc, -, firm⟩, A, dom⟩ := And.intro h.firm (exists_dom tame)
  obtain ⟨r, pr, edge⟩ := exists_onEdge h pc A
  refine ⟨S.K * ((2 ^ S.F.C) ^ 2 * (r * b) + a), ?_⟩
  filter_upwards [tiny _ (mul_pos pr pb), slope, firm, dom, edge, S.isLong, S.rich (S.band.abs_le (C := S.F.C) (K := S.K)), S.depth (.of_forall fun l => S.F.rich
    ((Times.of (Θ := Θ) (beyond_div (S := S) (tame_div tame) l)).op_eq (.of (tame_div tame)) (S.band.deep (l + 1 : ℕ)) fun q => beyond_eq (low q)))]
    with x tiny slope firm dom edge long all eq
  have := long.pos
  exact normOn_of_one fun χ t M _ => (all long.rules _ this long.band _ (r * b * x.s) a (x.l + 1) (by positivity) (by positivity) (thick_top.additive_op t.1 _)
    (slope.mono fun _ h M => (h χ t M).trans (by grw [mul_le_of_le_one_left slope_nonneg long.le_one])) (fun M on _ => (tiny χ t M on).trans_eq (by ring)) (fun M on => by
      grw [eq t on, edge _ (by positivity) firm dom (fun q => (abs_of_nonneg (p q)).trans_le ((le q).trans (le_mul_of_one_le_left (h.nonneg q) (by simp)))) t
        (on.mono fun q _ => sub_le_sub_left (mul_le_mul_of_nonneg_right (by simp) (S.F.nonneg q)) _)]; linarith) M).trans_eq (by ring)

variable (h : IsPatch S π m i)
include h

theorem IsPatch.abs_le {p} {a : ℝ} (x : |a| ≤ π.e i p) (y : a ≠ 0 → |a| ≤ S.W p - π.e i p) : |π.w i p * a| ≤ π.G i p := by
  by_cases z : π.w i p * a = 0
  · rw [z, abs_zero]; exact h.edge.nonneg p
  grw [abs_mul, h.weight, one_mul, ← h.cover p (left_ne_zero_of_mul z)]; exact le_min x (y (right_ne_zero_of_mul z))

theorem IsPatch.abs_first {p} {c : ℝ} (one : 1 ≤ c) (pos : 0 ≤ E p) (le : E p ≤ max (c * (S.W p - π.e i p)) 0) : |(patch π i).first E p| ≤ c * π.G i p := by
  have e : 0 ≤ π.e i p := h.valid.1 p
  have pc := one_pos.trans_le one
  have := h.abs_le (p := p) (a := min (E p) (π.e i p) / c) (by grw [abs_of_nonneg (by positivity), min_le_right, div_le_self e one]) fun z => by
    grw [abs_of_nonneg (by positivity), min_le_left, div_le_iff₀' pc]
    exact (le_max_iff.1 le).resolve_right fun l => z (by simp [l.antisymm pos, e])
  rwa [← mul_div_assoc, abs_div, abs_of_pos pc, div_le_iff₀' pc] at this

variable (fine : IsFine S π D i) (dD : D ∈ (whole P).Div) (pD : 0 ≤ D)
include fine dD pD

variable (half : ∀ p, 2 * D p ≤ max (S.W p) 0)
include half

theorem IsPatch.exists_outer : ∃ b > 0, ∀ s > 0, ∀ᶠ x : Scale P in S.late, x.T.Dom s S.F.z → ∀ {χ M}, x.T.IsTest (fun _ => True) 1 χ →
    x.T.LiesOn ((7 : ℝ) • S.W - (8 : ℝ) • π.e i) M → x.T.LiesOn (S.deep x.l) M → |x.T.op (π.cycle D i) χ M| ≤ b * s * x.T.mass M := by
  have tame := fine.tame (a := (patch π i).first (D ⊓ ((4 : ℝ) • (S.W - π.e i) ⊔ 0))) (by simp [Term.pieces])
  obtain ⟨⟨b, pb, c, pc, -, firm⟩, A, dom⟩ := And.intro (fine.sharp h.edge) (exists_dom tame)
  obtain ⟨r, pr, edge⟩ := exists_onEdge h.edge pc A
  have := S.band.dW; have : π.e i ∈ _ := h.valid.3.1
  refine ⟨r * b, by positivity, fun s ps => ?_⟩
  filter_upwards [firm _ ps, dom, edge, S.rich ((Times.of (Θ := π.Θ i) (h.valid.first dD pD)).op_eq (.of (tame_div tame)) (G := (7 : ℝ) • S.W - (8 : ℝ) • π.e i) (by divisor) fun p q =>
    congrArg (π.w i p * ·) (by have : 0 ≤ π.e i p ∧ _ := ⟨h.valid.1 p, half p⟩; dsimp at q ⊢; clear * - q this; grind only [= min_def, = max_def]))] with x firm dom edge eq z χ M t on deep
  refine (congrArg abs (eq t on)).trans_le ((edge _ (by positivity) (firm z) dom (fun p => h.abs_first (by simp) (le_inf pD le_sup_right p) (min_le_right ..)) t deep).trans_eq (by field_simp))

theorem IsPatch.exists_sharp {ε} (pε : 0 < ε) : ∃ s > 0, ∀ᶠ x : Scale P in S.late, x.T.Dom s S.F.z → ∀ {χ M}, x.T.IsTest (fun _ => True) 1 χ →
    x.T.LiesOn ((patch π i).part S.W 0 none) M → x.T.LiesOn (S.deep x.l) M → |x.T.op (π.cycle D i) χ M| ≤ ε * x.T.mass M :=
  let ⟨b, p, k⟩ := h.exists_outer fine dD pD half
  ⟨_, div_pos pε p, (k _ (div_pos pε p)).mono fun _ k z _ _ t on deep =>
    (k z t (on.mono fun p q => by have : 0 ≤ π.e i p := h.valid.1 p; dsimp [Term.part] at q ⊢; linarith) deep).trans_eq (by field_simp)⟩

theorem IsPatch.exists_firstSubRampRatio (du : u ∈ (whole P).Div) (low : D ≤ u) : ∃ μ ∈ mild u S ⊓ bounded S,
    (∀ l n c, ∀ᶠ T in (whole P).rich, ∀ {χ M}, T.IsTest (fun _ => True) 1 χ → T.LiesOn ((patch π i).part S.W n (some c)) M → T.op (μ l) χ M = 0) ∧
    ∃ b > 0, ∀ {E G Z : P → ℝ} {δ : ℝ}, 0 ≤ δ → G ∈ (whole P).Div → (whole P).Dominates Z E → (whole P).Dominates Z (E * (E / (S.W ⊔ 0))) → (∀ p, |E p| ≤ max (S.W p) 0) →
      (∀ p, 0 < G p → D p = δ * E p) → ∀ᶠ x : Scale P in S.late, x.T.H - Z ∈ x.T.Nef → ∀ {χ M}, x.T.IsTest (fun _ => True) 1 χ →
        x.T.LiesOn ((patch π i).part S.W 0 none) M → x.T.LiesOn (G ⊓ S.deep (x.l + 1)) M → |x.T.op (π.cycle D i - μ x.l) χ M| ≤ δ * b * x.s * x.T.mass M := by
  have tame := fine.tame
  simp only [Term.pieces, Set.insert_subset_iff, SetLike.mem_coe] at tame
  obtain ⟨t₁, t₂, t₃, t₄, t₅, -⟩ := tame
  have firstSubRampRatio p : |(patch π i).firstSubRampRatio S.W D p| ≤ π.G i p ∧ |(patch π i).firstSubRampRatio S.W D p| ≤ D p ∧ (S.W p ≤ 2 * π.e i p → (patch π i).firstSubRampRatio S.W D p = 0) := by
    obtain ⟨a, b, c⟩ : 0 ≤ D p ∧ 0 ≤ π.e i p ∧ 0 ≤ π.G i p := ⟨pD p, h.valid.1 p, h.edge.nonneg p⟩
    obtain z | a := a.eq_or_lt'
    · simp [Term.firstSubRampRatio, Term.first, z, b, c]
    have le := (le_max_iff.1 (half p)).resolve_right (by linarith)
    have pW : 0 < S.W p := by linarith
    obtain core | edge := le_or_gt (S.W p) (2 * π.e i p)
    · simp [Term.firstSubRampRatio, Term.rampWeight_eq_mul (t := patch π i) pW core, Term.first, pW.le, pW.ne', show D p ≤ π.e i p by linarith, mul_comm, c, a.le]
    rw [show (patch π i).firstSubRampRatio S.W D p = π.w i p * (min (D p) (π.e i p) - 2 * D p * π.e i p / S.W p) by
      dsimp [Term.firstSubRampRatio, Term.rampWeight, Term.first]; rw [max_eq_left pW.le, min_eq_right (a := _ * _) (by linarith)]; ring]
    obtain ⟨x, y⟩ := le_min_iff.1 <| (abs_of_nonneg (sub_nonneg.2 (show 2 * D p * π.e i p / S.W p ≤ min (D p) (π.e i p) by
      refine le_min ?_ ?_ <;> rw [div_le_iff₀ pW] <;> nlinarith))).trans_le (sub_le_self _ (by positivity))
    exact ⟨h.abs_le y fun _ => by linarith, by grw [abs_mul, h.weight, x, one_mul], (edge.not_ge · |>.elim)⟩
  have top p : D p ≤ max (S.W p) 0 := (le_mul_of_one_le_left (pD p) one_le_two).trans (half p)
  have part {w} (t : w ⊔ 0 ∈ S.F.Tame) (e : ∀ p, |w p| = |(patch π i).firstSubRampRatio S.W D p|) : (fun l => X (beyond S (w ⊔ 0) l) * π.Θ i) ∈ mild u S ⊓ bounded S ∧ w ⊔ 0 ≤ S.W ⊔ 0 :=
    have le p : max (w p) 0 ≤ _ := (max_le (le_abs_self _) (abs_nonneg _)).trans (e p).le
    have a p := (le p).trans (firstSubRampRatio p).1; have b p := (le p).trans (firstSubRampRatio p).2.1
    ⟨⟨mem_mild h.edge (tame_div t) du le_sup_right a (le_trans b low), mem_bounded h.edge t le_sup_right a (le_trans b top)⟩, le_trans b top⟩
  obtain ⟨⟨m₁, l₁⟩, m₂, l₂⟩ := And.intro (part t₁ fun _ => rfl) (part t₂ fun _ => abs_neg _)
  have times l := (Times.of (Θ := π.Θ i) (beyond_div (S := S) (tame_div t₁) l)).sub (.of (beyond_div (S := S) (tame_div t₂) l))
  refine ⟨_, sub_mem m₁ m₂, fun l n c => ((times l).op_eq ((Times.of dD).smul 0) (h.valid.part_div S.band.dW n (some c)) fun p q => ?_).mono
    fun T h _ _ t on => (h t on).trans (by simp), ?_⟩
  · simp [beyond, (firstSubRampRatio p).2.2 (Term.of_heart q).2.1.le]
  have big {u} (t : u ∈ S.F.Tame) : ∀ᶠ R in atTop, S.F.Dom R u := let ⟨R, _, d⟩ := t; (eventually_ge_atTop R).mono fun _ => d.mono
  obtain ⟨R, pR, d₃, d₄, d₅⟩ := ((eventually_gt_atTop 0).and ((big t₃).and ((big t₄).and (big t₅)))).exists
  obtain ⟨b, pb, c, pc, -, firm⟩ := h.edge.firm
  obtain ⟨r, pr, edge⟩ := exists_onEdge h.edge pc (9 * (R * S.F.R + 1))
  refine ⟨r * b, by positivity, fun {E G Z δ} pδ dG one two le eq => ?_⟩
  have left {u} (d : S.F.Dom R u) : (whole P).Dominates (R • S.F.H + Z) u := Dominates.mono d (by simpa using one.convex)
  have right {u} (d : (whole P).Dominates Z u) : (whole P).Dominates (R • S.F.H + Z) u := d.mono (by simpa using Dominates.convex d₃)
  have dom := dominates_product (H := R • S.F.H + Z) (u := (patch π i).edgePart S.W) (v := E) (W := S.W ⊔ 0)
    (by rintro _ (rfl | rfl | rfl | rfl | rfl); exacts [left d₃, right one, left d₄, left d₅, right two]) (fun p => (h.valid.abs_rim_le_max h.weight p).trans (max_le_max_right 0 (min_le_left ..))) le
  have dF := h.valid.part_div S.band.dW 0 none; have deep (l : ℕ) := inf_div dG (S.band.deep (l + 1 : ℕ))
  filter_upwards [firm, edge, S.isLong, S.theories S.F.fits, S.rich ((eventually_nef dom.1).and (eventually_nef dom.2)), S.depth (.of_forall fun l => S.F.rich ((Space.eventually_inf dF (deep l)).and
    (((Times.of (h.valid.first dD pD)).sub (times l)).op_eq ((Times.of dom.div).smul δ) (inf_div dF (deep l)) fun p q => by
      obtain ⟨a, b, c⟩ := (lt_min_iff.1 q).imp_right lt_min_iff.1
      have : (patch π i).edgePart S.W p = (patch π i).rampWeight S.W p := congrArg (2 * ·) <| congrArg (π.w i p * ·) (by
        have : 0 ≤ π.e i p := h.valid.1 p; dsimp [Term.part] at a ⊢; clear * - a this; grind only [= min_def, = max_def])
      rw [Pi.sub_apply, Pi.sub_apply, beyond_eq (l₁ p) c, beyond_eq (l₂ p) c]
      dsimp; rw [max_zero_sub_max_neg_zero_eq_self, this]; dsimp [Term.firstSubRampRatio]; rw [eq p b]; ring)))] with x firm edge long fits nef eq above χ M t on deep
  have more := x.T.Nef.smul_mem (r := 9) (by simp) (add_mem (x.T.Nef.smul_mem pR.le fits.nef) above)
  refine (congrArg abs (eq.2 t (eq.1 M on deep))).trans_le ?_
  grw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg pδ, edge _ (mul_pos pb long.pos) firm (v := (patch π i).edgePart S.W * (E / (S.W ⊔ 0)))
    ⟨by convert add_mem more nef.1 using 1; module, by convert add_mem more nef.2 using 1; module⟩ (fun p => by
      grw [Pi.mul_apply, Pi.div_apply, abs_mul, abs_div, div_le_one_of_le₀ (b := |(S.W ⊔ 0) p|) ((le p).trans (le_abs_self _)) (abs_nonneg _), Term.edgePart, Pi.smul_apply, smul_eq_mul, abs_mul,
        h.abs_first (E := _ ⊓ _ ⊔ 0) one_le_two (le_max_right ..) (max_le_max_right 0 (min_le_right ..)), abs_two]; linarith) t
    (deep.mono fun q _ => (min_le_right ..).trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (by simp) (S.F.nonneg q)) _))]
  linarith

end FormsAsCovers.Summit.Exact
