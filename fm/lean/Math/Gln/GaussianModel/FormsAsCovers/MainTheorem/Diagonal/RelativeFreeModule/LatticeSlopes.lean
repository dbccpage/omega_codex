import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.UniversalSystems
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeBoxLength

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set MulOpposite Filter Topology Seeds Model
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (Close)
open Toric (seg lin)
open Submodule (span subset_span span_le mem_sup mem_sup_left mem_sup_right)
open scoped Pointwise ENNReal

namespace Seeds

variable {K Ω F E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {A B V : Set F} {ε δ r r' : ℝ} {Q : Val E → ℝ} {e : ℕ}

theorem Under.unit (f : A.Finite) {σ : F} (u : IsUnit σ) : Under K 0 A (tens A {σ}) := let ⟨τ, k⟩ := u.exists_left_inv
  (under_move_image even f).left (.of (od τ) 1 (forall_mem_image.2 fun a m => ⟨_, subset_span (mul_mem_tens m rfl), by
    rw [one_smul, (commute_evenEmbedding_oddEmbedding a σ).eq, ← mul_assoc, ← map_mul, k, map_one, one_mul]; rfl⟩))

theorem tens_share {y : F} (h : ∀ a ∈ A, a ∈ span Kᵐᵒᵖ B ⊔ ideal K y) (V : Set F) : tens A V ⊆ ↑(span Kᵐᵒᵖ (tens B V) ⊔ ideal K (ev y)) := tens_subset.2 fun a m v i =>
  let ⟨_, j, d⟩ := mem_share.1 (h a m)
  mem_share.2 ⟨_, tens_subset_span le_rfl subset_span (mul_mem_tens j i), by simpa only [map_sub, sub_mul] using (map_dvd ev d).mul_right (od v)⟩

theorem eventually_hasFewFunctions_of_isPolytope [HasPoints K F] (C : Chart K F E e) (q : IsPolytope Q) (p : 0 < ε) : ∀ᶠ i in late, HasFewFunctions K ε (C.κ i * (C.variety.vol Q + ε)) (C.variety.pad Q i) := by
  simpa [HasFewFunctions, Close] using Blur.True.stable_close (C.even _ q) ENNReal.toReal_nonneg p

theorem eventually_vol (X : Variety K E e) (q : IsPolytope Q) {D} (p : IsPolytope D) (z : 0 ≤ r) (lt : r * X.vol Q < r') :
    ∀ᶠ n : ℕ in atTop, r * X.vol (D + (n : ℝ) • Q) < n ^ e * r' := by
  obtain ⟨m, l⟩ := X.exists_le p
  filter_upwards [(((X.axioms.tendsto_vol Q).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat (m + 1 : ℝ),
    (eventually_gt_atTop 0).mono fun n _ => mem_Ioi.2 (by positivity)⟩)).const_mul r).eventually_lt_const lt, eventually_gt_atTop 0] with n h pos
  have := Variety.vol_smul X (q.add (X.polytope.ratCast_smul (q := (m + 1) / n) (by positivity))) n.cast_nonneg
  push_cast at this
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h (by positivity))
  rw [mul_left_comm, Function.comp, ← this, smul_add, smul_smul, mul_div_cancel₀ _ (by positivity), add_comm D]
  exact mul_le_mul_of_nonneg_left (vol_mono X (add_le_add le_rfl (l.trans (smul_le_smul_of_nonneg_right (by simp) X.H_nonneg)))) z

theorem Rk_eq_zero_of_le {Λ M : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] {G : Gauge Λ} {X Y Z : Submodule Λ M} (l : Y ≤ X) (fin : G X Z ≠ ∞) (h : G X Z ≤ G Y Z) :
    G X (Y ⊔ Z) = 0 := le_zero_iff.1 (ENNReal.le_of_add_le_add_left fin ((add_le_add h le_rfl).trans (by rw [← G.sup_left, sup_eq_right.2 l, add_zero])))

variable [OpField Ω] [Consts K Ω] [HasPoints K Ω] [Consts Ω F] (tower : ∀ a, emb Ω F (emb K Ω a) = emb K F a)
include tower

theorem exists_coefficients (S : Finset F) (z : 0 ≤ r) (h : Rk (span Ωᵐᵒᵖ (S : Set F)) ⊥ ≤ .ofReal r) (p : 0 < ε) :
    ∃ c : F → K, ∑ a ∈ S, ‖c a‖ ≤ r ∧ ∃ y : F, ‖y‖ < ε ∧ ∀ a : S, ∃ x : F → Ω, y ∣ a - ∑ b ∈ S, b * emb K F (c b) * emb Ω F (x b) := by
  obtain ⟨c, sum, le⟩ := exists_complement (K := K) (F := Ω) (id : F → F) S
  rw [image_id] at sum
  obtain ⟨y, n, sub⟩ := exists_absorb (ε := ε) S.finite_toSet ((Rk_eq_zero_of_le (span_le.2 (image_subset_iff.2 fun a m => Submodule.smul_mem _ _ (subset_span m)))
    (Rk_ne_top S.finite_toSet _) (sum.trans_le le)).trans_lt (by simpa))
  refine ⟨c, (ENNReal.ofReal_le_ofReal_iff z).1 (sum ▸ h), y, n, fun a => ?_⟩
  obtain ⟨_, m, d⟩ := mem_share.1 (sub (subset_span a.2))
  rw [sup_bot_eq] at m
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 m
  exact ⟨(x · |>.unop), by simpa [tower] using d⟩

omit [HasPoints K Ω] in
theorem few_tens_of_coefficients {S : Finset F} {c : F → K} {y : F} {x : S → F → Ω} {A G : Set Ω} {σ : Ω} (unit : IsUnit σ)
    (d : ∀ a : S, y ∣ a - ∑ b ∈ S, b * emb K F (c b) * emb Ω F (x a b)) (few : HasFewFunctions K δ r G)
    (close : Close K ε r' (tens (tens (range fun p : S × S => x p.1 p.2) {σ}) A) (od '' G)) :
    HasFewFunctions K (∑ _ ∈ S, (ε + (0 + δ)) + ‖ev y‖) (∑ b ∈ S, (r' + ‖c b‖ * r)) (tens (S : Set F) (emb Ω F '' A)) := by
  let T (b) := (ev (b * emb K F (c b)) * ·) '' tens (emb Ω F '' range fun p : S × S => x p.1 p.2) (emb Ω F '' {σ})
  have piece (b) : HasFewFunctions K (ε + (0 + δ)) (r' + ‖c b‖ * r) (tens (T b) (emb Ω F '' A)) := by
    refine (HasFewFunctions.tens (A := {ev (b * emb K F (c b))}) ⟨norm_nonneg _, 0, by simp, by simpa using Rk_smul_le (ev (c b)) (ev b) ⊥⟩
      (few.map (.id K) (emb Ω F).toRingHom tower)).close ?_
    have := close_lmul (ev (ev (b * emb K F (c b)))) (close_map (emb Ω F).toRingHom tower close)
    rw [single_tens, tens_lmul]
    simpa only [OpHom.coe_toRingHom, image_tens, image_image, map_oddEmbedding] using this
  have all : HasFewFunctions K _ _ (tens (⋃ b ∈ S, T b) (emb Ω F '' A)) := (HasFewFunctions.biUnion S fun b _ => piece b).of (.of_subset (by simp only [tens_eq, image2_iUnion_left]; rfl))
  refine all.under (((Under.unit S.finite_toSet (unit.map (emb Ω F))).left (.of_share (tens_subset.2 ?_))).tens_right _)
  rintro a m _ rfl
  refine mem_share.2 ⟨∑ b ∈ S, ev (b * emb K F (c b)) * (ev (emb Ω F (x ⟨a, m⟩ b)) * od (emb Ω F σ)), Submodule.sum_mem _ fun b i =>
    subset_span (mem_iUnion₂.2 ⟨b, i, _, mul_mem_tens (mem_image_of_mem _ ⟨(⟨a, m⟩, ⟨b, i⟩), rfl⟩) ⟨σ, rfl, rfl⟩, rfl⟩), ?_⟩
  simpa only [map_sub, sub_mul, map_sum, Finset.sum_mul, map_mul, mul_assoc] using (map_dvd ev (d ⟨a, m⟩)).mul_right (od (emb Ω F σ))

theorem HasFewFunctions.eventually_long (C : Chart K Ω E e) (ratio : ∀ {N : Set Ω}, N.Finite → Powers.IsRatio (C.pads K) N) (h : HasFewFunctions Ω δ r V) (f : V.Finite) (p : 0 < ε)
    (q : IsPolytope Q) (lt : r * C.variety.vol Q < r') :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ i in late, HasFewFunctions K (δ + ε) (n ^ e * (C.κ i * r')) (tens V (emb Ω F '' C.variety.pad ((n : ℝ) • Q) i)) := by
  obtain ⟨l, g, ann, small, rank⟩ := h.exists_exact
  obtain ⟨S, eS⟩ := (f.image (l * ·)).exists_finset_coe
  obtain ⟨θ, θ0, tiny⟩ := exists_pos_mul_lt p (3 * S.card + 1 : ℝ)
  obtain ⟨c, rank, y, ny, k⟩ := exists_coefficients tower S h.1 (eS ▸ rank) θ0
  choose x d using k
  obtain ⟨D, pD, frac⟩ := ratio (finite_range fun p : S × S => x p.1 p.2) θ θ0
  have pH := (pD.add pD).add C.polytope
  filter_upwards [eventually_vol C.variety q pH h.1 lt] with n lt
  have pos : 0 < S.card + r + 1 := by linarith [h.1, S.card.cast_nonneg (α := ℝ)]
  obtain ⟨η, η0, less⟩ := exists_between (lt_min θ0 (div_pos (sub_pos.2 lt) pos))
  rw [lt_min_iff, lt_div_iff₀ pos] at less
  obtain ⟨j, ⟨σ, -, unit, γ, w, nw, frac⟩, defect⟩ := (frac.and ((C.variety.tendsto_pad _).eventually
    (C.variety.eventually_excess (D + D) ((n : ℝ) • Q) one_pos (half_pos η0)))).exists
  rw [one_smul, add_right_comm] at defect
  filter_upwards [defect, eventually_hasFewFunctions_of_isPolytope C (pH.add (q.natCast_smul n)) η0] with i defect few
  have close : Close K (θ + η) (0 + C.κ i * η) _ _ := .trans ⟨le_rfl, ev w, by rwa [norm_hom], (Rk.eq_zero (span_le.2 (tens_share (A := tens _ {σ})
    (tens_subset.2 fun a m _ (k : _ = σ) => k ▸ frac a m) _))).trans_le bot_le⟩ (.of_excess (by positivity) ((excess_tens_copy ..).trans_lt (defect.trans_lt (half_lt_self η0))))
  refine ((few_tens_of_coefficients tower unit d few close).under ((eS ▸ ann.under V).tens_right _)).weaken ?_ ?_
  · grw [Finset.sum_const, nsmul_eq_mul, less.1, norm_hom]; linarith
  · have : 0 ≤ C.variety.vol (D + D + C.H + (n : ℝ) • Q) := ENNReal.toReal_nonneg
    grw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, rank]
    linarith [mul_le_mul_of_nonneg_left less.2.le (C.κ i).cast_nonneg, mul_nonneg (C.κ i).cast_nonneg η0.le]

end Seeds

namespace Fibration

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (B : Fibration X) {D H : P → ℝ} {Q : ∀ n, Val (X.E n) → ℝ} {ε θ : ℝ} {k b : ℕ}

def pad (b i : ℕ) : Set X.F := emb B.Ω X.F '' B.chart.variety.pad ((b : ℝ) • B.cube) i

def count (b i : ℕ) : ℝ := B.chart.κ i * (b ^ B.e * B.chart.variety.vol B.cube)

theorem finite_pad (b i) : (B.pad b i).Finite := (B.chart.variety.finite_pad _ i).image _

theorem count_pos (p : 0 < b) (i) : 0 < B.count b i := by have := B.vol_box; have := B.chart.κ_pos i; unfold count; positivity

theorem isPolytope_cube : IsPolytope B.cube := .sum fun _ _ => Toric.isPolytope_seg _

theorem vol_cube (b : ℕ) : B.chart.variety.vol ((b : ℝ) • B.cube) = b ^ B.e * B.chart.variety.vol B.cube := by
  simpa only [Rat.cast_natCast] using Variety.vol_smul B.chart.variety B.isPolytope_cube b.cast_nonneg

theorem tendsto_pad (b : ℕ) : Tendsto (B.pad b) late (X.systems ((b : ℝ) • B.Z)) := by
  have maps : (B.chart.map (.same _ B.tower)).Maps (X.chart B.stage) id B.exp := ⟨B.maps.x, by simpa using! B.maps.base⟩
  convert (maps.tendsto_pad ((b : ℝ) • B.cube)).mono_right (sections_le_systems ((B.isPolytope_cube.natCast_smul b).comp B.exp)) using 2 with i
  · exact funext fun i => (B.chart.pad_map (K := X.k) (K' := X.k) (emb B.Ω X.F) _ i).symm
  · ext p; simp [Z, seg]

def mono (b k : ℕ) (j : Fin B.e → Fin k) : X.F := emb B.Ω X.F (B.chart.x (∑ i, (j i).1 • b • B.box i))

theorem exists_tiles : ∃ Z, X.Near B.Z Z ∧ ∀ {D Q}, X.Near D Q → ∀ (b : ℕ) {k}, 0 < k →
    ∀ᶠ i in iteratedPairUltrafilter, X.tailChartSectionSet (Q + ((k * b : ℕ) : ℝ) • Z) i ⊆ range (B.mono b k) * X.tailChartSectionSet (Q + (b : ℝ) • Z) i := by
  have this (n) : ∃ f : X.E B.stage →+ X.E n, B.stage ≤ n → (X.chart B.stage).Maps (X.chart n) id f ∧ ∀ p, (X.val n p).comp f = X.val B.stage p :=
    (em (B.stage ≤ n)).elim (fun l => (X.mono l).imp fun _ h _ => h) fun l => ⟨0, (absurd · l)⟩
  choose f h using this
  have far : ∀ᶠ n in late, B.stage ≤ n := Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
  refine ⟨fun n => ∑ i, seg (f n (B.exp (B.box i))), .of_eq (by fun_prop) (far.mono fun n l => funext fun p => by simp [Z, seg, ← (h n l).2]), fun q b k z =>
    far.mono fun n l => (eventually_tiles (X.chart n).variety.toPads (q.2 n) (fun i => b • f n (B.exp (B.box i))) z).mono fun i sub => ?_⟩
  have : B.mono b k = fun j => (X.chart n).x (∑ i, (j i).1 • b • f n (B.exp (B.box i))) := funext fun j =>
    ((B.maps.x _).trans ((h n l).1.x _)).trans (by simp only [map_sum, map_nsmul])
  simp only [Toric.seg_nsmul, ← Finset.smul_sum, Nat.cast_smul_eq_nsmul] at sub
  simpa only [mem_ofPred, mem_preimage, tailChartSectionSet, this, Pi.add_apply, Pi.smul_apply, Nat.cast_smul_eq_nsmul, mul_smul] using sub

theorem _root_.FormsAsCovers.Summit.Model.Near.nat (q : X.Near D Q) (b : ℕ) : X.Near ((b : ℝ) • D) ((b : ℝ) • Q) := by
  simpa using! q.smul (t := fun _ => b) (fun _ => b.cast_nonneg) tendsto_const_nhds

theorem isConvex_Z (b : ℕ) : IsConvex ((b : ℝ) • B.Z) := let ⟨_, z, _⟩ := B.exists_tiles; (z.nat b).1

theorem Z_nonneg : 0 ≤ B.Z := fun _ => Finset.sum_nonneg fun _ _ => le_max_right ..

theorem vol_tiles (c : IsConvex D) (b : ℕ) (p : 0 < k) : X.vol (D + ((k * b : ℕ) : ℝ) • B.Z) ≤ k ^ B.e * X.vol (D + (b : ℝ) • B.Z) := by
  obtain ⟨⟨Z, z, tiles⟩, Q, q⟩ := And.intro B.exists_tiles (X.exists_near c)
  by_contra! no
  obtain ⟨v, l, u⟩ := exists_between no
  have pos : 0 < v := (mul_nonneg (by positivity) (Free.vol_nonneg X (q.add (z.nat b)).1)).trans_lt l
  obtain ⟨ε, lt, p' : 0 < ε⟩ := (((by fun_prop : Continuous fun ε : ℝ => k ^ B.e * (X.vol (D + (b : ℝ) • B.Z) + ε) / v + k ^ B.e * ε + ε).continuousWithinAt (s := Ioi 0)
    (x := 0)).eventually_lt_const (u := 1) (by simpa [div_lt_one pos]) |>.and eventually_mem_nhdsWithin).exists
  obtain ⟨i, sub, few, rich⟩ := ((tiles q b p).and (((q.add (z.nat b)).eventually_few_tailChartSectionSet p').and ((q.add (z.nat _)).eventually_le_excess_tailChartSectionSet pos u p'))).exists
  have := rich.trans (((HasFewFunctions.biUnion .univ fun j _ => few.of (.lmul (B.mono b k j) _)).of (.of_subset (sub.trans (mul_subset_iff.2
    (forall_mem_range.2 fun j a m => mem_iUnion₂.2 ⟨j, by simp, a, m, rfl⟩))))).excess_le (mul_pos (tailChartUnit_pos i) pos))
  simp [mul_left_comm _ (X.tailChartUnit i), mul_div_mul_left _ _ (tailChartUnit_pos (X := X) i).ne'] at this
  linarith

theorem exists_scale (h : IsConvex H) (le : X.first ≤ H) (p : 0 < θ) : ∃ E, IsConvex E ∧ ∃ c : ℕ, 0 < c ∧ ∃ w > (0 : ℝ), ∀ j : ℕ, 0 < j →
    w * j ^ B.e < X.vol (E + ((j * c : ℕ) : ℝ) • B.Z) ∧ X.vol (H + E + ((j * c : ℕ) : ℝ) • B.Z) < (1 + θ) * (w * j ^ B.e) := by
  let f (b : ℕ+) : ℝ := X.vol (H + (b : ℝ) • B.Z) / b ^ B.e
  obtain ⟨c, c0, big⟩ := B.big
  have low (b) : c ≤ f b := (le_div_iff₀ (by positivity)).2 ((big b).trans (Free.vol_mono X (Divisors.add_mem X.isConvex_first (B.isConvex_Z b))
    (Divisors.add_mem h (B.isConvex_Z b)) (add_le_add le le_rfl)))
  have pos : 0 < ⨅ b, f b := c0.trans_le (le_ciInf low)
  obtain ⟨w, a, l⟩ := exists_between (div_lt_self pos (lt_add_of_pos_right 1 p))
  have w0 : 0 < w := lt_trans (by positivity) a
  obtain ⟨b, u⟩ := exists_lt_of_ciInf_lt ((div_lt_iff₀' (by positivity)).1 a)
  obtain ⟨t, near, t0⟩ := (((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).pow d).mul_const (f b)).eventually_lt_const (by simpa using u) |>.and
    (eventually_gt_atTop 0)).exists
  have scale (t m : ℕ) : X.vol ((t : ℝ) • H + ((t * m : ℕ) : ℝ) • B.Z) = t ^ d * X.vol (H + (m : ℝ) • B.Z) := by
    rw [← X.vol_smul (Divisors.add_mem h (B.isConvex_Z m)) t.cast_nonneg, smul_add, smul_smul, Nat.cast_mul]
  refine ⟨(t : ℝ) • H, Divisors.smul_mem t.cast_nonneg h, t * (t + 1) * b, by positivity, t ^ d * w * ((t + 1) * b) ^ B.e, by positivity, fun j z => ⟨?_, ?_⟩⟩
  · have := l.trans_le (ciInf_le ⟨c, forall_mem_range.2 low⟩ ⟨j * ((t + 1) * b), by positivity⟩)
    rw [lt_div_iff₀ (pow_pos (Nat.cast_pos.2 (PNat.pos _)) _)] at this
    rw [show j * (t * (t + 1) * b) = t * (j * ((t + 1) * b)) by ring, scale]
    exact lt_of_eq_of_lt (by simp only [PNat.mk_coe]; push_cast; rw [mul_pow (j : ℝ)]; ring) (mul_lt_mul_of_pos_left this (by positivity : (0 : ℝ) < t ^ d))
  · have := c0.trans_le (low b)
    have := b.pos
    have := t0
    grw [show j * (t * (t + 1) * b) = (t + 1) * (j * t * b) by ring, show H + (t : ℝ) • H = ((t + 1 : ℕ) : ℝ) • H by push_cast; module, scale,
      B.vol_tiles h b (Nat.mul_pos z t0), show X.vol (H + ((b : ℕ) : ℝ) • B.Z) = f b * b ^ B.e by simp [f], show j * t ≤ j * (t + 1) by gcongr; omega,
      show ((t + 1 : ℕ) : ℝ) = t * (1 + (t : ℝ)⁻¹) by push_cast; field_simp]
    convert mul_lt_mul_of_pos_left near (by positivity : (0 : ℝ) < t ^ d * (j * (t + 1) * (b : ℕ)) ^ B.e) using 1 <;> push_cast <;> simp only [mul_pow] <;> ring

theorem eventually_mono_mul (c : ℕ) (l : b ≤ c) (k : ℕ) : ∀ᶠ i in late, ∀ j, ∀ a ∈ B.pad b i, B.mono c k j * a ∈ B.pad (k * c) i := by
  filter_upwards [eventually_all.2 fun j : Fin B.e → Fin k => B.chart.mem_grid (∑ i, (j i).1 • c • B.box i)]
  rintro i h j _ ⟨a, m, rfl⟩
  refine ⟨_, B.chart.variety.x_mul_mem (h j) m fun G => ?_, map_mul ..⟩
  simp only [map_sum, map_nsmul, nsmul_eq_mul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  gcongr with i
  have : 0 ≤ seg (B.box i) G := le_max_right ..
  grw [show G (B.box i) ≤ seg (B.box i) G from le_max_left .., l, show k * c ≥ ((j i).1 + 1) * c from Nat.mul_le_mul_right _ (j i).2]
  push_cast; linarith

theorem slopes (c : IsConvex D) (p : 0 < ε) : ∃ δ > 0, ∃ b > 0, ∀ᶠ V in X.systems D, ∀ g ∈ V, ∀ q, Ann q g → ∀ r > 0, HasFewFunctions B.Ω δ r ((q * ·) '' V) →
    ∀ᶠ i in late, HasFewFunctions X.k ε ((1 + ε) * r * B.count b i) (tens ((q * ·) '' V) (B.pad b i)) := by
  wlog le : X.first ≤ D generalizing D
  · obtain ⟨δ, a, b, z, h⟩ := this (Divisors.sup_mem c X.isConvex_first) le_sup_right
    exact ⟨δ, a, b, z, systems_mono le_sup_left h⟩
  have inv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨j, j0, half, loss⟩ := ((eventually_gt_atTop 0).and ((inv.eventually_lt_const (half_pos p)).and
    (((inv.const_add 1).pow (B.e + 2)).eventually_lt_const (u := 1 + ε) (by simpa)))).exists
  set η := (j : ℝ)⁻¹
  set J : ℝ := (j + 1 : ℕ) ^ B.e
  obtain ⟨η0, η1, J1⟩ : 0 < η ∧ η ≤ 1 ∧ 1 ≤ J := ⟨by positivity, j.cast_inv_le_one, one_le_pow₀ (by simp)⟩
  obtain ⟨θ, θ0, tiny⟩ := exists_pos_mul_lt (mul_pos η0 η0) (20 * J)
  obtain ⟨E, cE, a, a0, w, w0, vol⟩ := B.exists_scale c le θ0
  obtain ⟨⟨Z, z, tiles⟩, ⟨Q, q⟩, T, t⟩ := And.intro B.exists_tiles (And.intro (X.exists_near c) (X.exists_near cE))
  have big {m} (z : 0 < m) := lt_trans (by positivity : 0 < w * (m : ℕ) ^ B.e) (vol m z).1
  obtain ⟨ζ, ζ0, less⟩ := exists_between (lt_min θ0 (by positivity : 0 < θ * (w * J)))
  rw [lt_min_iff] at less
  refine ⟨θ, θ0, j * a, by positivity, ?_⟩
  filter_upwards [systems_finite D, systems_defect q (t.add (z.nat _)) (big j.succ_pos) ζ0, ((systems_tens tendsto_fst ((B.tendsto_pad (j * a)).comp tendsto_snd)).eventually
    (systems_defect (q.add (z.nat _)) (t.add (z.nat _)) (big one_pos) ζ0)).curry] with V f dg dA g m l ann r r0 few
  have v0 : 0 < B.chart.variety.vol B.cube := B.vol_box
  set ρ := (1 + η) * (r * ((((j + 1) * a : ℕ) : ℝ) ^ B.e * B.chart.variety.vol B.cube))
  obtain ⟨k, long, k0⟩ := ((few.eventually_long (r' := ρ) B.tower B.chart B.ratio (f.image _) θ0 (B.isPolytope_cube.natCast_smul ((j + 1) * a))
    (by rw [B.vol_cube]; exact lt_mul_left (by positivity) (by linarith))).and (eventually_gt_atTop 0)).exists
  filter_upwards [long, dA, B.eventually_mono_mul ((j + 1) * a) (Nat.mul_le_mul_right a j.le_succ) k] with i long dA sub
  have top := (vol _ (Nat.mul_pos k0 j.succ_pos)).1.trans_le (Free.vol_mono X (t.add (z.nat _)).1 ((q.add t).add (z.nat _)).1
    (add_le_add (le_add_of_nonneg_left (X.first_nonneg.trans le)) le_rfl))
  obtain ⟨n, dg, dA, tile, fewG, hexcessA, hexcessALambda, hexcessB⟩ := (dg.and <| dA.and <| (tiles (q.add t) ((j + 1) * a) k0).and <| (((q.add t).add (z.nat ((j + 1) * a))).eventually_few_tailChartSectionSet ζ0).and <|
    ((t.add (z.nat _)).eventually_le_excess_tailChartSectionSet (by positivity) (vol 1 one_pos).1 θ0).and <| ((t.add (z.nat _)).eventually_le_excess_tailChartSectionSet (by positivity) (vol _ j.succ_pos).1 θ0).and <|
    ((q.add t).add (z.nat _)).eventually_le_excess_tailChartSectionSet (by positivity) top θ0).exists
  have κ0 := tailChartUnit_pos (X := X) n
  have := B.chart.κ_pos i
  have : NeZero k := ⟨k0.ne'⟩
  set κ := X.tailChartUnit n
  rw [show Q + ((j * a : ℕ) : ℝ) • Z + (T + ((1 * a : ℕ) : ℝ) • Z) = Q + T + (((j + 1) * a : ℕ) : ℝ) • Z by push_cast; module] at dA
  rw [← add_assoc] at dg
  rw [← mul_assoc] at tile
  have fix (x) : Lies ∅ (B.mono ((j + 1) * a) k x) := (emb ..).lies_iff.2 (.of_fixed (B.chart.smul_x · _))
  refine tens_lmul l V _ ▸ (liouville_few_of_tiling (r := B.chart.κ i * ρ) (δ := θ + θ) (s := η * (κ * w) / (B.chart.κ i * ρ)) (x := κ * w * (η + 15 * J * θ))
    (finite_tens f (B.finite_pad ..)) (Pads.finite_pad ..) (Pads.finite_pad ..) (Pads.finite_pad ..) (Pads.finite_pad ..) (ann.map ev) fix (by positivity) (by positivity)
    (by positivity) hexcessA hexcessALambda (hexcessB.trans_eq (congrArg (excess _ · _ _) (by simp [mul_pow]; ring))) (fewG.weaken less.1.le le_rfl)
    ((Close.of_excess κ0.le dA).weaken less.1.le le_rfl) ((Close.of_excess κ0.le ?_).weaken less.1.le le_rfl) tile ?_ ?_).weaken ?_ ?_
  · rw [← image_singleton, excess_tens_ev (finite_singleton g)]; exact (excess_mono le_rfl (tens_mono (singleton_subset_iff.2 m) le_rfl) le_rfl).trans_lt dg
  · refine (long.of (.of_subset ?_)).weaken le_rfl (by simp)
    rw [← tens_lmul, smul_smul, ← Nat.cast_mul]
    rintro _ ⟨_, ⟨x, rfl⟩, _, mem, rfl⟩
    obtain ⟨u, a, v, b, rfl⟩ := mem_tens.1 mem
    refine mem_tens.2 ⟨u, a, _, sub x v b, ?_⟩
    rw [map_mul, (commute_evenEmbedding_oddEmbedding ..).left_comm]; exact congrArg (· * _) ((move_eq (g := 1) odd (fix x) (by simp)).trans (one_smul ..))
  · grw [div_mul_cancel₀ _ (by positivity), (vol _ j.succ_pos).2, less.2]
    linarith [show 0 < κ * (θ * (w * J)) by positivity]
  · rw [Nat.cast_one, one_pow, mul_one, mul_div_cancel_left₀ _ (by positivity)]; nlinarith
  · have := B.count_pos (Nat.mul_pos j0 a0) i
    grw [← loss, show 15 * J * θ ≤ η * η by nlinarith]
    simp only [ρ, count, show (((j + 1) * a : ℕ) : ℝ) = (1 + η) * (j * a : ℕ) by simp only [η]; push_cast; field_simp, mul_pow (1 + η)]
    apply le_of_eq; field_simp; ring

end Fibration

end FormsAsCovers.Summit.Diagonal
