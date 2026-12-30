import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Pullback
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Diagonal.Fibration Diagonal.Fibration.Seed
open GaussianFoundations.TestsBoundedBy (even odd)
open MulOpposite (op)
open Submodule (span subset_span)
open scoped Pointwise ENNReal

local notation "I" => ℕ × ℕ × ℕ

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] [Fintype ι] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {B : Fibration X} {B₀ : Fibration X₀} {ε δ s : ℝ}
  {D : P → ℝ} {A : P₀ → ℝ} {Q : Val B.V → ℝ} {θ : ℚ}

variable (ε D Q) in
def IsSharp (Z : B.Seed) : Prop := ∃ s : ℝ, ∃ δ > 0, ∀ η > 0, ∀ᶠ V in X.systems D, ∀ W ∈ B.chart.variety.sections Q, ∀ᶠ m in late,
  ∃ N ⊇ V, N.Finite ∧ B.Bounded W η (s * Z.κ m) (tens N (Z.A m)) ∧ ¬HasFewFunctions B.L δ ((s - ε) * Z.κ m) (tens N (Z.A m))

theorem IsSharp.exists_bases {Z : B.Seed} (h : IsSharp ε D Q Z) (S : B.Square) (c : IsConvex D) {t : Set (Z.AmbientModule₂ S)} (sub : t ⊆ (Z.pairing S).lat D) (fin : t.Finite) :
    ∃ (n : ℕ) (u : Fin n → Z.AmbientModule₂ S) (e : Fin n → UltraPower X.k tripleUltrafilter), .ofReal (∑ j, ‖e j‖) ≤ Rk (span (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ t) ⊥ + .ofReal ε ∧
      ∀ ξ ∈ t, ∃ x : Fin n → I → B.Ω, (∀ j, Tendsto (fun q => ({x j q} : Set B.Ω)) tripleUltrafilter (B.chart.variety.sections Q)) ∧
        ξ = ∑ j, op (emb _ (UltraPower X.F tripleUltrafilter) (e j) * .mk tripleUltrafilter (emb B.Ω X.F <| x j ·)) • u j := by
  let ℓ : BaseLink B B := ⟨.refl .., .id _, fun _ => rfl⟩
  have same : ∀ s, ℓ.toLink.fn s = s := mk₂_surjective.forall.2 (twice_mk _)
  replace sub : t ⊆ (ℓ.toLink.under (Z.pairing S)).lat D := sub.trans <| forall_mem_image2.2 fun s m u k => ⟨s, m, u, k, congrArg ((Z.pairing S).x · • u) (same s)⟩
  obtain ⟨⟨s, δ, δ0, h⟩, V, lim, sub⟩ := And.intro h (Z.exists_products S ℓ.toLink c (sub.trans AddSubgroup.subset_closure) fin.countable)
  have (C : Pads X.k B.V) (D) : (C.sections D).IsCountablyGenerated := inferInstance
  obtain ⟨W, basis⟩ := @exists_antitone_basis _ _ (this B.chart.variety.toPads Q)
  obtain ⟨N, k⟩ := exists_diagonal_choice_eventually (p := fun k q (N : Finset X.F) => V (outer q) ⊆ N ∧ B.Bounded (W k) (1 / (k + 1)) (s * Z.κ q.2.2) (tens N (Z.A q.2.2)) ∧
    ¬HasFewFunctions B.L δ ((s - ε) * Z.κ q.2.2) (tens N (Z.A q.2.2))) fun j =>
    eventually_outer.2 ((lim.eventually (h _ (Nat.one_div_pos_of_nat (n := j)))).mono fun i h => (h _ (basis.mem j)).mono fun m ⟨N, sub, f, b, no⟩ =>
      ⟨f.toFinset, fun k l => by rw [f.coe_toFinset]; exact ⟨sub, b.under (.of_subset le_rfl) ((zero_add _).trans_le (Nat.one_div_le_one_div l)) (basis.2 l), no⟩⟩)
  have bound (η : ℝ) (z : η > 0) (U) (m : U ∈ B.chart.variety.sections Q) : ∀ᶠ q in tripleUltrafilter, B.Bounded ((ℓ.base '' ·) '' U) η (s * Z.κ q.2.2) (tens (N q) (Z.A q.2.2)) :=
    let ⟨j, l, sub⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z).and (basis.eventually_subset m)).exists
    (k j).mono fun _ h => h.2.1.under (.of_subset le_rfl) ((zero_add _).trans_le l) fun M i => ⟨M, sub i, image_id M⟩
  obtain ⟨n, u, e, sum, le, coef⟩ := ℓ.exists_free S (Z.pos ·.2.2) bound
  have low := (S.le_Rk (Z.pos ·.2.2) (fun q => finite_tens (N q).finite_toSet (Z.finite _))
    (S.dimLe (Z.pos ·.2.2) fun η z => (bound η z _ univ_mem).mono fun _ => Fibration.Bounded.hasFewFunctions_of_bounded) δ0 ((k 0).mono fun _ h => h.2.2)).trans (Rk.mono_left le)
  obtain ⟨v, a, sum, same⟩ := exists_sharp (Φ := UltraPower X.F tripleUltrafilter) u e (δ := .ofReal ε) (by grw [sum, ← low, ← ENNReal.ofReal_add_le, sub_add_cancel]) (span _ t)
  refine ⟨n, v, a, sum, fun ξ i => ?_⟩
  obtain ⟨w, m, rfl⟩ := sub i
  exact (coef w ((k 0).mono fun q h => Submodule.span_mono (Set.image_mono (tens_mono ((image_id _).subset.trans h.1) le_rfl)) (m q))).imp fun x =>
    .imp_right fun eq => eq.trans (same _ (eq ▸ subset_span i))

variable (f : Along ι B₀ B)

theorem eventually_low {b : ℕ} {W} (m : W ∈ B.chart.variety.sections fun G => ((b : ℝ) • B₀.cube) (G.comp f.exp)) (p : 0 < ε) :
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
    ((b : ℝ) • B₀.cube + (t : ℝ) • B₀.chart.H) (B.chart.variety.sections_mono (fun G => add_le_add le_rfl
      (mul_le_mul l.le (f.ample_le G) (B₀.chart.variety.H_nonneg _) (l.le.trans' (by positivity)))) m))).exists
  obtain ⟨_, -, sub, h, -⟩ := h.exists_part fin
  exact ⟨_, m, under_map (.id _) _ B₀.tower (h.right (.of_span sub))⟩

theorem eventually_frac (c : IsConvex A) (small : θ ∈ Ioc 0 1) (p : 0 < ε) {U} (m : U ∈ X₀.systems (A + (1 : ℝ) • X₀.first)) : ∀ᶠ N in X.systems (f.up A θ), ∃ V ∈ U, ∃ M : Set B.Ω,
    M.Finite ∧ (∃ u ∈ M, IsUnit u) ∧ (∀ W ∈ B.chart.variety.sections (((6 * θ : ℚ) : ℝ) • B.cube), M ∈ W) ∧ ∀ V' ⊇ V, Frac X.k ε N (tens (emb B.Ω X.F '' M) (f.link.old '' V')) := by
  have θ0 : (0 : ℝ) < θ := mod_cast small.1
  obtain ⟨⟨Q, q⟩, R, r⟩ := And.intro (X.exists_near (f.up_convex c θ0.le)) (X.exists_near (X.isBig_first.smul θ0).1)
  obtain ⟨V, lim, pad⟩ := f.exists_pads (f.up_add ▸ f.up_first θ ▸ q.add r) (Divisors.add_mem c (X₀.isBig_first.smul θ0).1) (lt_add_of_pos_right _ θ0)
  replace m := Model.systems_mono (add_le_add_right (first_mono X₀ (show (θ : ℝ) ≤ 1 from mod_cast small.2)) A) m
  refine (Model.systems_frac q r (X.isBig_first.smul θ0).3 p).mono fun N h => ?_
  obtain ⟨i, h, ⟨W, sub, fin, pad⟩, m, fV⟩ := (h.and (pad.and (lim (inter_mem m (Model.systems_finite _))))).exists
  let φ (w : ι → ℚ) := f.unit (Function.const ι (3 * θ) + w)
  refine ⟨_, m, B.chart.x '' (φ '' insert 0 W), ((fin.insert 0).image _).image _, ⟨_, ⟨_, ⟨0, .inl rfl, rfl⟩, rfl⟩, AddChar.val_isUnit ..⟩, fun U m => ?_, fun V' le => ?_⟩
  · refine mem_of_eq_of_mem (mul_one _).symm (Filter.nonempty_of_mem (mem_map.1 (Powers.tendsto_monomials (X := B.chart.variety.toPads) (N := fun _ => 1)
      (fun _ h => mem_map.2 (univ_mem' fun _ => B.chart.variety.one_mem_sections h)) (fun _ => (fin.insert 0).image φ) (fun _ => ?_) m))).choose_spec
    refine forall_mem_image.2 fun w k G => f.unit_le G (by push_cast; positivity) fun j => ?_
    have := abs_le.1 (insert_subset (fun _ => by simp; positivity) sub k j)
    constructor <;> push_cast [Pi.add_apply, Function.const] <;> linarith
  obtain ⟨γ, e⟩ := exists_move_on odd ((fV.image f.link.old).countable)
  refine add_zero ε ▸ h.trans ⟨f.x (Function.const ι (3 * θ)), 0, γ, AddChar.val_isUnit .., by simp, fun a k => Submodule.mem_sup_left (subset_span ?_)⟩
  obtain ⟨_, ⟨w, mw, rfl⟩, _, ⟨v, mv, rfl⟩, rfl⟩ := pad k
  refine mem_of_eq_of_mem ?_ (mul_mem_tens (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem φ (.inr mw)))) (mem_image_of_mem _ (le mv)))
  rw [f.emb_unit, smul_mul', f.fixed, ← e _ ⟨v, mv, rfl⟩, ← mul_assoc, ← AddChar.map_add_eq_mul]
  exact congrArg (· * _) (f.fixed ..).symm

abbrev slopes (b : ℕ) (θ : ℚ) : Val B.V → ℝ := ((6 * θ : ℚ) : ℝ) • B.cube + fun G => ((b : ℝ) • B₀.cube) (G.comp f.exp)

theorem exists_isSharp (Z : B₀.Seed) (c : IsConvex A) (p : 0 < ε) : ∃ b, ∀ θ ∈ Ioc (0 : ℚ) 1, IsSharp ε (f.up A θ) (slopes f b θ) (f.seed Z) := by
  obtain ⟨b, s, δ, z, h⟩ := Z.sharp (Divisors.add_mem c (X₀.isBig_first.smul one_pos).1) (half_pos p)
  obtain ⟨δ', z', few⟩ := f.exists_few_of_few_image s p z
  refine ⟨b, fun θ small => ⟨s, δ', z', fun η q => ?_⟩⟩
  have third := div_pos q three_pos
  filter_upwards [eventually_frac f c small third (h _ third), Model.systems_finite _] with V ⟨V₀, h, M, fM, ⟨u, mu, unit⟩, mono, frac⟩ fV W w
  dsimp only [Along.seed]
  obtain ⟨W₁, w₁, W₂, w₂, prod⟩ := mem_prod_iff.1 (B.chart.variety.tendsto_tens w)
  refine (h _ (eventually_low f w₂ third)).mono fun m ⟨N, sub, fN, ⟨L, ⟨L', mem, low⟩, t, ft, size, under⟩, no⟩ => ?_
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

end FormsAsCovers.Summit.Far.Second
