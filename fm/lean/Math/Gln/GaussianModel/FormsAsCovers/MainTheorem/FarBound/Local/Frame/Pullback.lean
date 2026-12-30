import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.ClearingPolynomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.SmallerBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ModelLabels

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span)
open scoped Pointwise

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] [Fintype ι] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {B : Fibration X} {B₀ : Fibration X₀} {ε δ : ℝ}

theorem under_map {K F K' F' : Type} [OpField K] [OpField F] [OpField K'] [OpField F'] [Consts K F] [Consts K' F'] {N M : Set F} (j : K →ₒ K') (φ : F →ₒ F')
    (e : ∀ a, φ (emb K F a) = emb K' F' (j a)) : Under K ε N M → Under K' ε (φ '' N) (φ '' M) := fun ⟨l, y, γ, small, h⟩ =>
  ⟨φ l, φ y, γ, by simpa, forall_mem_image.2 fun a m => let ⟨b, i, d⟩ := h a m
    ⟨φ b, map_mem_span j.toRingHom φ.toRingHom.toAddMonoidHom (by simp [e]) i, by simpa only [map_sub, map_mul, map_smul] using map_dvd φ d⟩⟩

variable (ι) in
structure Along (B₀ : Fibration X₀) (B : Fibration X) extends Lined ι X₀ X where
  low : B₀.Ω →ₒ B.Ω
  emb_low (a : B₀.Ω) : emb B.Ω X.F (low a) = hom.change.hom (emb B₀.Ω X₀.F a)
  exp : B₀.V →+ B.V
  maps : B₀.chart.Maps B.chart low exp
  unit : (ι → ℚ) → B.V
  emb_unit (w : ι → ℚ) : emb B.Ω X.F (B.chart.x (unit w)) = x w
  dim : NeZero B₀.e
  ample_le (G : Val B.V) : B₀.chart.H (G.comp exp) ≤ B.chart.H G
  cube_le (G : Val B.V) : B₀.cube (G.comp exp) ≤ B.cube G
  val_exp (p : P) (v : B₀.V) : X.val B.stage p (B.exp (exp v)) = X₀.val B₀.stage (fst p) (B₀.exp v)
  unit_le {b : ℝ} {w : ι → ℚ} (G : Val B.V) : 0 ≤ b → (∀ i, (w i : ℝ) ∈ Icc 0 b) → G (unit w) ≤ b * B.cube G
  le {N : Set X₀.F} {Λ : ℝ} : N.Finite → 0 < Λ → excess B₀.L Λ N ∅ ≤ excess B.L Λ (hom.change.hom '' N) ∅

namespace Along

variable (f : Along ι B₀ B)

abbrev baseLink : BaseLink B₀ B := ⟨f.link, f.low, f.emb_low⟩

theorem under {N M : Set X₀.F} (h : Under X₀.k ε N M) : Under X.k ε (f.link.old '' N) (f.link.old '' M) :=
  under_map f.link.j _ f.link.const h

theorem hasFewFunctions_pullback {t : Set X₀.F} {r} (h : HasFewFunctions X₀.k δ r t) : HasFewFunctions X.k δ r (f.link.old '' t) := h.map f.link.j.toRingHom f.link.old.toRingHom f.link.const

theorem exists_few_of_few_image (s : ℝ) (p : 0 < ε) (z : 0 < δ) : ∃ η > 0, ∀ ⦃N⦄ ⦃κ : ℝ⦄, N.Finite → 0 < κ → HasFewFunctions B.L η ((s - ε) * κ) (f.link.old '' N) → HasFewFunctions B₀.L δ ((s - ε / 2) * κ) N := by
  obtain ⟨C, C0, big⟩ := exists_pos_lt_mul (half_pos z) (s - ε)
  obtain ⟨η, η0, a, b⟩ : ∃ η > 0, η ≤ δ / 4 ∧ η ≤ ε / 4 / C := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  rw [le_div_iff₀ C0] at b
  refine ⟨η, η0, fun N κ fin pos h => (HasFewFunctions.of_excess (mul_pos C0 pos).le (((f.le fin (mul_pos C0 pos)).trans (h.excess_le (mul_pos C0 pos))).trans_lt
    (lt_add_of_pos_right _ η0))).weaken ?_ ?_⟩ <;> rw [mul_div_mul_right _ _ pos.ne']
  · linarith [(div_lt_iff₀' C0).2 big]
  · field_simp; linarith

theorem eventually_low {b : ℕ} {W} (m : W ∈ B.chart.variety.sections ((b : ℝ) • B.cube)) (p : 0 < ε) :
    ∀ᶠ N in B₀.chart.variety.sections ((b : ℝ) • B₀.cube), ∃ M, f.low '' M ∈ W ∧ Under X₀.k ε (emb B₀.Ω X₀.F '' N) (emb B₀.Ω X₀.F '' M) := by
  have := f.dim
  have near {Q} (q : IsPolytope Q) : B₀.chart.alone.Near (Q ·.1) fun _ => Q := ⟨Chart.isLimit q, fun _ => q, fun _ z => by simp [z.le]⟩
  have cube : IsPolytope ((b : ℝ) • B₀.cube) := by simpa using! (Lower.isPolytope_cube B₀.box).ratCast_smul b.cast_nonneg
  obtain ⟨r, m, z⟩ := ((B.chart.variety.eventually_mem_sections m).and eventually_mem_nhdsWithin).exists
  obtain ⟨t, z, l⟩ := exists_pos_rat_lt z.out
  have small := B₀.chart.polytope.ratCast_smul z.le
  obtain ⟨_, h⟩ := ((near cube).eventually_sections (Model.systems_frac (near cube) (near small) ((mul_pos (pow_pos (Rat.cast_pos.2 z) _) B₀.chart.variety.vol_pos).trans_eq
    ((B₀.chart.variety.vol_smul B₀.chart.polytope z.le).symm.trans (B₀.chart.alone.vol_eq (n := 0) small))) p)).exists
  filter_upwards [h, B₀.chart.variety.eventually_finite _] with N h fin
  obtain ⟨i, h, m⟩ := ((eventually_pair_iff_eventually_eventually.1 h).exists.choose_spec.and (Powers.tendsto_image_pad (X := B.chart.variety.toPads) (B := B₀.chart.variety.toPads) f.low f.maps.x f.maps.base
    ((b : ℝ) • B₀.cube + (t : ℝ) • B₀.chart.H) (B.chart.variety.sections_mono (fun G => add_le_add (mul_le_mul_of_nonneg_left (f.cube_le G) b.cast_nonneg)
      (mul_le_mul l.le (f.ample_le G) (B₀.chart.variety.H_nonneg _) (l.le.trans' (by positivity)))) m))).exists
  obtain ⟨_, -, sub, h, -⟩ := h.exists_part fin
  exact ⟨_, m, under_map (.id _) _ B₀.tower (h.right (.of_span sub))⟩

theorem exists_frac {D} (c : IsConvex D) : ∃ (A : _) (b : ℕ), IsConvex A ∧ ∀ ε > 0, ∀ U ∈ X₀.systems A, ∀ᶠ N in X.systems D, ∃ V ∈ U, ∃ M : Set B.Ω, M.Finite ∧
    (∃ u ∈ M, IsUnit u) ∧ (∀ W ∈ B.chart.variety.sections ((b : ℝ) • B.cube), M ∈ W) ∧ ∀ V' ⊇ V, Frac X.k ε N (tens (emb B.Ω X.F '' M) (f.link.old '' V')) := by
  obtain ⟨A, n, cA, le⟩ := f.exists_up c
  obtain ⟨⟨Q, q⟩, R, r⟩ := And.intro (X.exists_near (f.up_convex cA n.cast_nonneg)) (X.exists_near (X.isBig_first.smul one_pos).1)
  replace cA := Divisors.add_mem cA (X₀.isBig_first.smul one_pos).1
  obtain ⟨V, lim, pad⟩ := f.exists_pads (f.up_add ▸ f.up_first 1 ▸ q.add r) cA (lt_add_one _)
  refine ⟨_, 2 * (n + 2), cA, fun ε p U m => Model.systems_mono le ((Model.systems_frac q r (X.isBig_first.smul one_pos).3 p).mono fun N h => ?_)⟩
  obtain ⟨i, h, ⟨W, sub, fin, pad⟩, m, fV⟩ := (h.and (pad.and (lim (inter_mem m (Model.systems_finite _))))).exists
  let φ (w : ι → ℚ) := f.unit (Function.const ι (n + 2 : ℚ) + w)
  refine ⟨_, m, B.chart.x '' (φ '' insert 0 W), ((fin.insert 0).image _).image _, ⟨_, ⟨_, ⟨0, .inl rfl, rfl⟩, rfl⟩, AddChar.val_isUnit ..⟩, fun U m => ?_, fun V' le => ?_⟩
  · refine mem_of_eq_of_mem (mul_one _).symm (Filter.nonempty_of_mem (mem_map.1 (Powers.tendsto_monomials (X := B.chart.variety.toPads) (N := fun _ => 1)
      (fun _ h => mem_map.2 (univ_mem' fun _ => B.chart.variety.one_mem_sections h)) (fun _ => (fin.insert 0).image φ) (fun _ => ?_) m))).choose_spec
    refine forall_mem_image.2 fun w k G => f.unit_le G (Nat.cast_nonneg _) fun j => ?_
    have := abs_le.1 (insert_subset (fun _ => by simp; positivity) sub k j)
    constructor <;> push_cast [Pi.add_apply, Function.const] <;> linarith
  obtain ⟨γ, e⟩ := exists_move_on odd ((fV.image f.link.old).countable)
  refine add_zero ε ▸ h.trans ⟨f.x (Function.const ι (n + 2)), 0, γ, AddChar.val_isUnit .., by simp, fun a k => Submodule.mem_sup_left (subset_span ?_)⟩
  obtain ⟨_, ⟨w, mw, rfl⟩, _, ⟨v, mv, rfl⟩, rfl⟩ := pad k
  refine mem_of_eq_of_mem ?_ (mul_mem_tens (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem φ (.inr mw)))) (mem_image_of_mem _ (le mv)))
  rw [f.emb_unit, smul_mul', f.fixed, ← e _ ⟨v, mv, rfl⟩, ← mul_assoc, ← AddChar.map_add_eq_mul]
  exact congrArg (· * _) (f.fixed ..).symm

variable (Z : B₀.Seed)

@[simps] def seed : B.Seed where
  A m := f.link.old '' Z.A m
  κ := Z.κ
  finite m := (Z.finite m).image _
  pos := Z.pos
  sharp {D ε} c p := by
    obtain ⟨A, a, cA, frac⟩ := f.exists_frac c
    obtain ⟨b, s, δ, z, h⟩ := Z.sharp cA (half_pos p)
    obtain ⟨δ', z', few⟩ := f.exists_few_of_few_image s p z
    refine ⟨a + b, s, δ', z', fun η q => ?_⟩
    have third := div_pos q three_pos
    filter_upwards [frac _ third _ (h _ third), Model.systems_finite D] with V ⟨V₀, h, M, fM, ⟨u, mu, unit⟩, mono, frac⟩ fV W w
    rw [Nat.cast_add, add_smul] at w
    obtain ⟨W₁, w₁, W₂, w₂, prod⟩ := mem_prod_iff.1 (B.chart.variety.tendsto_tens w)
    refine (h _ (f.eventually_low w₂ third)).mono fun m ⟨N, sub, fN, ⟨L, ⟨L', mem, low⟩, t, ft, size, under⟩, no⟩ => ?_
    obtain ⟨C, fC, le, x, y⟩ := (frac N sub).exists_whole fV (finite_tens (fM.image _) (fN.image _))
    refine ⟨C, le, fC, ⟨_, prod (mk_mem_prod (mono _ w₁) mem), _, ft.image f.link.old, f.hasFewFunctions_pullback size, ?_⟩, fun k => no (few (finite_tens fN (Z.finite m)) (mod_cast Z.pos m) ?_)⟩
    · have all := f.under (under.trans (low.tens_right t))
      simp only [image_tens, image_image, f.emb_low] at all ⊢
      exact ((((x.tens_right _).right (.assoc' ..)).trans (all.tens_left _)).right (.assoc ..)).weaken (by linarith)
    obtain ⟨v, e⟩ := unit.exists_left_inv
    rw [image_tens]
    refine k.of (.up B.ground_le <| .tens_right (.left ((Under.under_move_image odd (fN.image _)).left (.of (ev (emb B.Ω X.F v)) 1 ?_)) y) _)
    refine forall_mem_image.2 fun a m => ⟨_, subset_span (mul_mem_tens ⟨u, mu, rfl⟩ m), ?_⟩
    simp only [one_smul, ← mul_assoc, ← map_mul, e, map_one, one_mul]; rfl

theorem carries : f.baseLink.Carries (f.seed Z) := fun D ε c p => by
  obtain ⟨b, s, δ, z, h⟩ := Z.sharp c (half_pos p)
  obtain ⟨δ', z', few⟩ := f.exists_few_of_few_image s p z
  refine ⟨b, s, δ', z', fun η q => (h η q).mono fun V h W w => (h W w).mono fun m ⟨N, sub, fN, ⟨L, mem, t, ft, size, under⟩, no⟩ =>
    ⟨_, image_mono sub, fN.image _, ⟨_, ⟨L, mem, rfl⟩, _, ft.image f.link.old, f.hasFewFunctions_pullback size, ?_⟩,
      fun k => no (few (finite_tens fN (Z.finite m)) (mod_cast Z.pos m) (by rwa [image_tens]))⟩⟩
  simpa only [image_tens, image_image, f.emb_low] using! f.under under

variable (B₀) in
def refl [NeZero B₀.e] : Along Empty B₀ B₀ where
  toProduct := .refl X₀
  systems _ := tendsto_id.congr fun N => (image_id N).symm
  nonempty := Divisors.nonempty P₀
  convex_ends := by simpa using! convex_zero (P := P₀)
  first _ := (add_zero _).symm
  major _ := (add_zero _).symm
  low := .id _
  emb_low _ := rfl
  exp := .id _
  maps := ⟨fun _ => rfl, B₀.chart.axioms.narrow.congr fun _ => (image_id _).symm⟩
  unit _ := 0
  emb_unit w := by simp [Subsingleton.elim w 0]
  dim := ‹_›
  ample_le _ := le_rfl
  cube_le _ := le_rfl
  val_exp _ _ := rfl
  unit_le G _ _ := by simp only [map_zero, Fibration.cube, Lower.cube, Finset.sum_apply, Toric.seg]; positivity
  le {N _} _ _ := (congrArg (excess _ _ · _) (image_id N)).ge

section

open Diagonal.True (Fibred)
open Summit.Line (rational)

variable {α : Type} [Fintype α] {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n}

def line {B : Fibred 𝓖 X α} (f : Along ι B₀ B.toFibration) : Along (Option ι) B₀ B.line.toFibration :=
  have cube (G : Val (B.V × ℚ)) : B.line.cube G = max (G (0, 1)) 0 + B.cube (G.comp (.inl ..)) := by
    show Lower.cube (Fin.cons (α := fun _ => B.V × ℚ) (0, 1) fun i => (B.box i, 0)) G = _
    simp [Fin.sum_univ_succ, Fibration.cube, Lower.cube, Toric.seg]
  have ends (p : P × ℝ) : ∑ i, |f.toProduct.line.υ i p| = ∑ i, |f.υ i p.1| + |p.2| := (Fintype.sum_option _).trans (add_comm ..)
  { toProduct := f.toProduct.line
    systems c := (((True.scales_line_inclusion X).systems (f.link.convex c) (Summit.Line.isConvex_fst (f.link.convex c)) fun _ => (one_mul _).le).comp (f.systems c)).congr
      fun _ => image_image (True.old X) f.link.old _
    nonempty := f.nonempty
    convex_ends := by
      classical
      convert Divisors.add_mem (Summit.Line.isConvex_fst f.convex_ends) (Divisors.sup_mem (f.toProduct.line.convex_unit 1 none) (f.toProduct.line.convex_unit (-1) none)) using 0
      exact iff_of_eq (congrArg IsConvex (funext fun p => by rw [ends, one_smul, neg_one_smul]; rfl))
    first p := by rw [ends, True.first_line, f.first, add_assoc]; rfl
    major p := by rw [ends, ← add_assoc]; exact congrArg (· + _) (f.major p.1)
    low := (emb B.Ω (rational X.k B.Ω ℚ).G).comp f.low
    emb_low a := (B.emb_lineBase_eq_line_inclusion _).trans (congrArg _ (f.emb_low a))
    exp := (AddMonoidHom.inl B.V ℚ).comp f.exp
    maps := ⟨fun φ => (congrArg _ (f.maps.x φ)).trans ((congrArg (· * _) (rational X.k B.Ω ℚ).x.map_zero_eq_one).trans (one_mul _)).symm,
      (B.slow.tendsto_emb_image_sections.comp f.maps.base).congr fun _ => image_image (emb B.Ω (rational X.k B.Ω ℚ).G) f.low _⟩
    unit w := (f.unit (w <| some ·), w none)
    emb_unit w := (map_mul ..).trans (congrArg₂ (· * ·) (B.line_new _) ((B.emb_lineBase_eq_line_inclusion _).trans (congrArg _ (f.emb_unit _))))
    dim := f.dim
    ample_le G := (f.ample_le (G.comp (.inl B.V ℚ))).trans (le_add_of_nonneg_right (by positivity))
    cube_le G := (f.cube_le (G.comp (.inl B.V ℚ))).trans ((le_add_of_nonneg_left (le_max_right ..)).trans (cube G).ge)
    val_exp p v := Eq.trans (b := X.val _ p.1 (B.exp (f.exp v)) + (0 : ℚ) * p.2) rfl (by simpa using! f.val_exp p.1 v)
    unit_le {b w} (G : Val (B.V × ℚ)) z h := by
      refine le_of_eq_of_le (b := w none * G (0, 1) + G (f.unit (w <| some ·), 0)) ?_ (le_of_le_of_eq (add_le_add ((mul_le_mul_of_nonneg_left (le_max_left _ 0) (h none).1).trans
        (mul_le_mul_of_nonneg_right (h none).2 (le_max_right ..))) (f.unit_le (G.comp (.inl B.V ℚ)) z (h <| some ·))) ((mul_add ..).symm.trans (congrArg _ (cube G).symm)))
      rw [← Rat.smul_def, ← map_rat_smul, ← map_add]; exact congrArg G (by simp)
    le fin p := (f.le fin p).trans ((B.toLine.excess _ (fin.image _) _ p).ge.trans_eq (by rw [image_image]; rfl)) }

end

end Along

end FormsAsCovers.Summit.Far
