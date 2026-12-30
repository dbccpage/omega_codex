import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.SharpZeroEstimate
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.AlmostInvariantSets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.PolynomialValues
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SquareProperties

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Filter Topology Powers FormsAsCovers.Blur.Thick FormsAsCovers.Blur.Thick.Ladder
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.True (ground Close)
open FormsAsCovers.Blur.Dense (SquareField Thin)
open scoped Pointwise Grand.Volume

section
variable {k F Q E : Type} [OpField k] [OpField F] [OpField Q] [Consts k F] [Consts F Q] [Serves k F] [AddCommGroup E] [Module ℚ E] {𝓒 : Volume.Counter k F late}
  {𝓜 : Volume.Monos E 𝓒} {P : Set E} {d : ℕ} {x : F →ₒ Q} {𝓩 : Set (Valued x)} {σ : F →ₒ F} {ε η : ℝ} {s t T : ℚ} {M : ℕ → Finset F}

theorem exists_reduces (R : Rungs 𝓜 P d) (same : ∀ a, x (σ (emb k F a)) = emb F Q (σ (emb k F a))) (below : 𝓜.Below M (T • P)) (T0 : 0 ≤ T) (s0 : 0 < s) (t0 : 0 < t)
    (h : ∀ N N', 𝓜.Below N ((T + s) • P) → 𝓜.Fills N' (t • P) → Sinks 𝓩 σ 𝓒 1 ε N N') (p : 0 < ε) (l : ε ≤ 1) (q : 0 < η) :
    ∃ A, 1 ≤ A ∧ 𝓜.Below A (s • P) ∧ ∀ᶠ i in late, ∃ μ > 0, 1 - η ≤ excess k μ (A i : Set F) ∅ ∧ Close k η (μ * (1 + η)) (A i : Set F) ∅ ∧
      Reduces 𝓩 σ 1 (3 * ε) (3 * (t / s : ℝ) ^ d * μ) (tens (M i) (A i)) := by
  obtain ⟨⟨W, o, f, -⟩, V, -, v, mult⟩ := And.intro (R.fills s0) (R.fills t0)
  obtain ⟨g, ap⟩ := Volume.exists_separatedFamilies_smul W M
  replace f := f.copy g; replace o := Volume.one_le_copy o g
  generalize g • W = W at *
  obtain ⟨list, sinks⟩ := h _ V (R.convex.add_smul T0 s0.le ▸ below.mul f.below ap.symm) v (min ε (t ^ d)) (by positivity)
  obtain ⟨B, κ, one, null, reads⟩ := 𝓒.bases (W :: V :: M :: list).finite_toSet.countable
  replace reads := List.forall_iff_forall_mem.2 fun N m => (reads N m).1
  simp only [List.forall_cons] at reads
  obtain ⟨w, v, m, reads⟩ := reads
  refine ⟨W * B, o.trans (Volume.le_mul_of_one one _), f.below.of_sub (.of_base one null w.apart), ?_⟩
  filter_upwards [sinks B κ reads, eventually_even (R.hasMult s0 f) w (by positivity) q, eventually_even mult v (by positivity) p] with i sinks even few
  have := w.pos i
  obtain ⟨g, a, b⟩ := exists_tens ((ap.mul m.apart.symm).symm.1 i)
  have none : Reduces 𝓩 σ 1 0 0 ∅ := ⟨le_rfl, ∅, fun _ _ => ⟨0, by simp⟩, by simp⟩
  refine ⟨_, by positivity, even.1, even.2, ((sinks (Finset.coe_mul (V i) _ ▸ none.close same few.2)).under same
    (under_copy (finite_tens (Set.toFinite _) (Set.toFinite _)).countable g⁻¹ fun _ m => ?_)).mono le_rfl (by linarith [min_le_left ε (t ^ d)]) ?_ le_rfl⟩
  · obtain ⟨u, j, v, n, rfl⟩ := mem_tens.1 m
    rw [← a u j, ← b v n, ← smul_mul', inv_smul_smul, ← Finset.coe_mul, Pi.mul_apply, mul_assoc]; exact Finset.mul_mem_mul j n
  grw [min_le_right, l, div_pow]; exact le_of_eq (by field_simp; ring)

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Grand.Setting L n)

local notation "𝔽" => Op (Sht (matrices L) n)
local notation "𝓚" => Blur.True.Ground.fibre (ground 𝓖) 𝓖

abbrev IsTiny (η : ℝ) (A : Set 𝔽) : Prop := (𝓚).smallness.TinySet η A

variable {𝓖} in
theorem IsTiny.move {η A} (h : IsTiny 𝓖 η A) (J) : IsTiny 𝓖 η (move J '' A) :=
  let ⟨g, e⟩ := exists_move_on J h.finite.countable; Set.image_congr e ▸ h.copy g

instance : Serves 𝔽 (Op (SquareField L n)) := ⟨fun g T z c f => by
  obtain ⟨𝓖⟩ : Nonempty (Grand.Setting L n) := inferInstance
  let _ : Consts (Legs 𝓖) (Op (SquareField L n)) := ⟨(OpHom.ofFEmb (SquareField.snd L n)).comp (emb _ 𝔽)⟩
  obtain ⟨θ, u, l, e⟩ := (Blur.True.serves_sq (𝓖 := 𝓖)).out g T z c f
  exact ⟨emb _ 𝔽 θ, u.map _, (OpHom.lies_iff _).2 l, e⟩⟩

structure ThickPoint (β : Set (Blur.Diagonal.Label n)) where
  J : Site ↪ Site
  φ : poly (sqX L n) →+* UltraPower 𝔽 iteratedPairUltrafilter
  y (t : 𝔽) : φ (py _ t) = .diag iteratedPairUltrafilter (move J t)
  slight : ∀ δ > 0, ∃ γ > 0, ∀ N : Set (poly (sqX L n)), N.Finite → (∀ t ∈ touches L β, Thin 1 γ (t.z '' N)) → ∃ w, ‖w‖ ≤ δ ∧ ∀ h ∈ N, w ∣ φ h
  sharp : ∀ δ > 0, ∃ η > 0, ∀ A, IsTiny 𝓖 η A → IsSharp (‖φ ·‖) η δ A

variable {𝓖} in
theorem exists_sharp_mean {μ : Law L n} (h : μ.IsSharp 𝓖) {θ δ : ℝ} (p : 0 < θ) (q : 0 < δ) :
    ∃ η > 0, ∀ A, IsTiny 𝓖 η A → IsSharp (x := sqX L n) (meanRank μ θ ·) η δ A := by
  obtain ⟨η, z, h⟩ := h δ q
  refine ⟨η / max θ⁻¹ 1, by positivity, fun A tiny g m big => ?_⟩
  obtain ⟨k, c, a, e⟩ := Submodule.mem_span_set'.1 m
  choose s i eq using fun i => (a i).2
  obtain rfl : ∑ i, px _ (s i) * py _ (c i).unop = g := Subtype.ext ((AddSubmonoidClass.coe_finsetSum ..).trans (.trans (by simp only [← eq]; rfl) e))
  rw [AddSubmonoidClass.coe_finsetSum] at big
  refine (h θ p _ s (c · |>.unop) ?_ (big.trans' (sub_le_sub_left (div_le_self z.le (le_max_right ..)) _))).trans_eq ?_
  · exact (Blur.True.tinySet_flow 𝓚 (inv_pos.2 p) (tiny.subset (Set.range_subset_iff.2 i))).mono (mul_div_cancel₀ _ (by positivity)).le
  beta_reduce
  rw [meanRank_eq]
  exact congrArg μ.mean (funext fun t => congrArg (rks θ) ((map_sum (touch t).z ..).trans (Finset.sum_congr rfl fun i _ => by rw [map_mul, touch_value_firstPoint, touch_value_secondPoint])).symm)

variable (two : 2 ≤ frank n)
include two

theorem exists_true_rungs : ∃ (R : _) (𝓢 : (𝓚).smallness.Stable late ((𝓚).ruler R)) (P d X : _), Rungs ((𝓚).monos 𝓢) P d ∧ (𝓚).smallness.Bounded late X ∧
    Vol.Fills ((𝓚).monos 𝓢) X P ∧ ∀ (S : Finset 𝔽) {ε : ℝ}, 0 < ε →
      ∃ T ≥ (0 : ℚ), ∃ M, ((𝓚).monos 𝓢).Below M (T • P) ∧ ∀ᶠ i in late, ∃ μ, IsWide (Legs 𝓖) ε μ (S : Set 𝔽) (M i) := by
  obtain ⟨R⟩ : Nonempty (Unit → 𝓖.factor.Ruler) := inferInstance
  obtain ⟨𝓢⟩ : Nonempty ((𝓚).smallness.Stable late ((𝓚).ruler R)) := inferInstance
  obtain ⟨d, dim⟩ := (𝓚).exists_nat 𝓢
  obtain ⟨P, X, rungs, bounded, fills⟩ := exists_rungs 𝓢 dim
  refine ⟨R, 𝓢, P, d, X, rungs, bounded, fills, fun S _ => exists_isWide rungs dim (by have := le_dim 𝓢 two dim; omega) fills (fun Y y => ?_) S⟩
  obtain ⟨T, count, gen⟩ := (ground 𝓖).exists_generates 𝓖
  exact Generates.bounded _ gen count (fun s _ => ⟨(), s, Op.graph_inj.1 (by simp [Blur.True.Ground.fibre])⟩) y

theorem true_wide (S : Finset 𝔽) (ε : ℝ) (p : 0 < ε) : ∃ μ A, IsWide (Legs 𝓖) ε μ (S : Set 𝔽) A := by
  obtain ⟨_, _, _, _, _, -, -, -, h⟩ := exists_true_rungs 𝓖 two
  obtain ⟨_, -, _, -, h⟩ := h S p
  obtain ⟨_, μ, h⟩ := h.exists
  exact ⟨μ, _, h⟩

theorem isAmenable : IsAmenable (Legs 𝓖) 𝔽 := isAmenable_of_wide (true_wide 𝓖 two)

set_option maxHeartbeats 800000 in
theorem eventually_reduces : ∀ᶠ β in (𝓝 1).smallSets, ∀ η ∈ Set.Ioc (0 : ℝ) 2⁻¹, ∃ C > 0, ∀ S : Finset 𝔽, ∀ ε > 0, ∃ A μ, IsTiny 𝓖 η A ∧ 1 ≤ C * μ ∧
    1 - η ≤ excess (Legs 𝓖) μ A ∅ ∧ Close (Legs 𝓖) η (C * μ) A ∅ ∧ Reduces (touches L β) (.id 𝔽) 1 ε (C * μ) (tens S A) := by
  obtain ⟨R, 𝓢, P, d, X, rungs, bounded, fills, wide⟩ := exists_true_rungs 𝓖 two
  obtain ⟨J, _, a, ladder⟩ := exists_sinks (θ := 1) (sqX L n) rungs
  obtain ⟨t, t0, cell⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j => eventually_congruent (a j) (ε := 2⁻¹ ^ 20) (by positivity))).exists
  refine (eventually_all.2 cell).mono fun β con η ⟨q, half⟩ => ?_
  obtain ⟨c, c0, sized⟩ := exists_sized rungs bounded fills q
  obtain ⟨s, s0, small⟩ := exists_pos_rat_lt (show 0 < c / (2 * t) by positivity)
  refine ⟨max 4 (3 * (8 / s) ^ d), by positivity, fun S ε e => ?_⟩
  obtain ⟨δ, p, l, one⟩ := ((eventually_lt_nhds (div_pos e four_pos)).and (eventually_le_nhds one_pos)).exists_gt
  obtain ⟨r, big, few⟩ := ((eventually_ge_atTop 4).and ((tendsto_const_div_atTop_nhds_zero_nat (2 * Fintype.card J : ℝ)).eventually_le_const p)).exists
  have r4 : (4 : ℝ) ≤ r := mod_cast big
  have u : 0 < 2 * t / r := by positivity
  obtain ⟨⟨ψ, const⟩, ψ', const'⟩ := And.intro (exists_flow_const 𝓖 u) (exists_flow_const 𝓖 (inv_pos.2 u))
  have same (a) : sqX L n (flow (2 * t / r) (emb (Legs 𝓖) 𝔽 a)) = emb 𝔽 _ (flow (2 * t / r) (emb (Legs 𝓖) 𝔽 a)) := by rw [const]; exact (isPair_sq 𝓖).const _
  obtain ⟨θ, z, under⟩ := exists_under (Legs 𝓖) 𝔽 p
  obtain ⟨T, T0, M, below, wide⟩ := wide (S.image (flow (2 * t / r)⁻¹)) z
  obtain ⟨A, o, below, h⟩ := exists_reduces (s := s * r) (t := 8 * r) rungs same below T0 (by positivity) (by positivity) (fun N N' a b =>
    (ladder _ _ same _ (div_pos u t0) (con · _ u) r (by omega) (by field_simp; linarith) _ (by positivity) N N' a b).trans (.of (δ := 0) (.of_forall fun _ _ _ h => by rwa [add_zero]))
      (by rwa [add_zero])) p one q
  obtain ⟨i, ⟨μ, μ0, many, few, red⟩, ⟨_, w⟩, tiny⟩ := (h.and (wide.and (sized _ (by positivity) A o below (2 * t / r)⁻¹ (by
    push_cast; grw [small]; exact le_of_eq (by field_simp))))).exists
  rw [Sized, inv_inv] at tiny
  refine ⟨_, μ, tiny, ?_, many.trans ?_, (close_map ψ (flow _).toRingHom const few).weaken le_rfl (by grw [← le_max_left]; nlinarith), ?_⟩
  · have := (excess_le_close few one_pos).trans' (Volume.tail_one (Finset.one_subset.1 (o i))).ge
    grw [← le_max_left]; nlinarith
  · simpa only [Set.image_image, OpHom.coe_toRingHom, flow_inv u, Set.image_id', Set.image_empty]
      using excess_image_le (Λ := μ) ψ' (flow _).toRingHom const' (flow (2 * t / r) '' (A i : Set 𝔽)) ∅
  replace red := (red.under same ((under (Set.toFinite _) w.finite w.finite w.pos w.many w.keeps.le).tens (under_of_span Submodule.subset_span))).mono le_rfl (δ' := ε)
    (ρ' := max 4 (3 * (8 / s : ℝ) ^ d) * μ) (by linarith) (by push_cast; grw [← le_max_right, mul_div_mul_right _ _ (by positivity)]) le_rfl
  have back (a : 𝔽) := inv_inv (2 * t / r) ▸ flow_inv (inv_pos.2 u) a
  simpa only [image_tens, Finset.coe_image, Set.image_image, inv_inv, (by simpa only [inv_inv] using back : ∀ a : 𝔽, flow (2 * t / r) (flow (2 * t / r)⁻¹ a) = a), Set.image_id']
    using red.image

set_option maxHeartbeats 800000 in
theorem nonempty_thickPoint {β : Set (Blur.Diagonal.Label n)} (cell : β ∈ 𝓝 1) : Nonempty (ThickPoint 𝓖 β) := by
  obtain ⟨α, m, fin⟩ := eventually_smallSets.1 (eventually_reduces 𝓖 two)
  obtain ⟨μ, within, sharp⟩ := Blur.Thick.exists_isSharp two 𝓖 (inter_mem m cell)
  obtain ⟨η, q, half⟩ := exists_sharp_mean sharp (inv_pos.2 two_pos) (inv_pos.2 two_pos)
  obtain ⟨ε, e, l, k⟩ := ((eventually_lt_nhds (div_pos q three_pos)).and (eventually_le_nhds (inv_pos.2 two_pos))).exists_gt
  obtain ⟨⟨C, C0, fin⟩, T, count, gen⟩ := And.intro (fin (α ∩ β) Set.inter_subset_left ε ⟨e, k⟩) ((ground 𝓖).exists_generates 𝓖)
  obtain ⟨P⟩ := (depths μ).nonempty_point (isPair_sq 𝓖) (isSlight_of_thin within) (exists_cofinal (true_wide 𝓖 two) count gen) C0 e fun S δ z =>
    let ⟨A, μ, tiny, large, h⟩ := fin S δ z
    ⟨A, μ, tiny.finite, large, fun g m big => half _ (((tiny.move _).move _).mono (by linarith)) g m (by linarith), h⟩
  refine ⟨P.J, P.φ, P.y, fun δ z => (P.slight δ z).imp fun γ => .imp_right fun h N f thin => ?_, fun δ z => ?_⟩
  · exact (h _ (f.image _) (isSlight_of_thin within fun t m => thin t (Set.image_mono (fun _ => And.right) m))).imp fun w => .imp_right fun h g m => h g ⟨g, m, rfl⟩
  obtain ⟨γ, z, h⟩ := P.sharp δ z
  exact (exists_sharp_mean sharp z z).imp fun η => .imp_right fun s A tiny g m big => h g (s A tiny g m big)

end FormsAsCovers.Summit.Diagonal.True
