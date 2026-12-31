import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.FiniteTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.SmoothComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Frobenius.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations Grand.Limit Filter Topology Robustness.Compare
open FormsAsCovers.Cover.Model (Special)
open Transport (value size IsThick)
open scoped NNReal

variable {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {l : Filter I}

section
variable {P₀ J : Type} [Divisors P₀] {d₀ : ℕ} {X₀ : Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ} {U : P → ℝ} {V : I → Level X pull U} {Y : I → X.Over} {𝒰 : Filter J} {s : J → I} {w η : ℝ}

theorem _root_.FormsAsCovers.Summit.Robustness.Compare.Akin.comp {f : X₀.Hom X pull} {M : ∀ i, Bool → (Y i).Mod (V i).H} {R} (h : Akin f l V w η M R) (lim : Tendsto s 𝒰 l) :
    Akin f 𝒰 (V <| s ·) w η (M <| s ·) (R <| s ·) := ⟨lim.eventually h.1, lim.eventually h.2, lim.eventually h.3, fun _ _ _ a b c e k δ p =>
  (h.4 a b c e k δ p).imp fun _ => .imp_right (·.mono fun _ => lim.eventually)⟩

theorem _root_.FormsAsCovers.Summit.Robustness.Compare.IsSmooth.comp {E : ∀ i, (Y i).Cx (V i).H} (h : IsSmooth l V w E) (lim : Tendsto s 𝒰 l) : IsSmooth 𝒰 (V <| s ·) w (E <| s ·) := fun ε p =>
  let ⟨⟨a, b, c⟩, e⟩ := h ε p; ⟨⟨fun δ z => (a δ z).mono fun _ => lim.eventually, lim.eventually b, lim.eventually c⟩, lim.eventually e⟩

end

theorem deep_of_near {J : Type} {𝒰 : Filter J} {f : J → I} {H : I → (convex P).Convex} {h : J → (convex P).Convex} {p : ∀ i, Deg (H i)} {t : ∀ i, Transport.Test (H i)}
    {T : ∀ j, Transport.Test (h j)} {D} {a ε M : ℝ} (deep : Transport.Deep X l t D p a) (lim : Tendsto f 𝒰 l) (dom : ∀ j, (H (f j)).1 ∈ Deg (h j)) (eq : ∀ j, (h j).1 = p (f j)) (pos : 0 < M)
    (near : ∀ j ⦃Y : X.Over⦄ ⦃E : Y.Cx (h j)⦄, IsThick E → |value (T j) E| ≤ size ((convex P).polar (h j)) E ∧
      |t (f j) (E.obj.chi <| widen (dom j) ·) - M * value (T j) E| ≤ ε * size ((convex P).polar (h j)) E) :
    Transport.Deep X 𝒰 T (D <| f ·) (fun j => (convex P).polar (h j)) (min 1 ((a + ε) / M)) := fun ω modulus δ z => by
  obtain ⟨ι, _, b, θ, weighs, sum, bound⟩ := deep modulus _ (lt_min z (mul_pos z pos))
  have new : Transport.Weighs (b · / M) θ δ := ⟨fun i => div_nonneg (weighs.1 i) pos.le, weighs.2, fun i => (weighs.3 i).trans (min_le_left ..)⟩
  refine ⟨ι, ‹_›, _, θ, new, by simp only [div_mul_eq_mul_div, ← Finset.sum_div]; exact (div_le_iff₀ pos).2 (sum.trans (min_le_right ..)),
    (lim.eventually bound).mono fun j k Y E fine => ?_⟩
  obtain ⟨⟨F, same⟩, full, near⟩ := And.intro (Model.Over.exists_again (dom j) E) (near j fine.thick)
  obtain ⟨-, mass, thin, keeps⟩ := same (p (f j)) ((convex P).polar (h j)) (eq j).symm
  have up := Transport.size_nonneg ((convex P).polar (h j)) E
  dsimp only
  obtain ⟨e, -⟩ | ⟨e, -⟩ := min_cases 1 ((a + ε) / M) <;> rw [e]
  · exact le_add_of_le_of_nonneg (full.trans (le_mul_of_one_le_left up (by linarith))) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (new.1 i) (add_nonneg (Transport.thin_nonneg ..) (mul_nonneg (new.2 i).le up)))
  replace k := k (keeps _ fine)
  simp only [value, Transport.gauges, Transport.gauge, mass, thin, show F.obj.chi = (E.obj.chi <| widen (dom j) ·) from funext fun g => (same g _ rfl).1] at k near ⊢
  grw [min_le_right] at k
  refine le_of_mul_le_mul_left ?_ pos
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  nth_grw 1 [← abs_of_pos pos]
  grw [← abs_mul, ← sub_sub_cancel (t (f j) (E.obj.chi <| widen (dom j) ·)) (M * _), abs_sub, k, near]; exact le_of_eq (by field_simp; ring)

variable {L : Lin} [World L] [Grand.Arith L] {n : ℕ} [Grand.HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {α κ : Type} [Fintype α] {turn : (α → Special n) → P → P}

theorem True.Footed.exists_steady (R : True.Footed 𝓖 X turn) {H} (S : Scales κ R.map.base H l) (cv : IsConvex H) (up : 0 ≤ H) {Λ : Set (P → P)} {b ε}
    (small : ∀ᶠ g in 𝓝 1, g ∈ R.labels .univ → turn g ∈ Λ) (pos : 0 < ε)
    (calm : ∀ ρ : I → Λ, ∃ (q : I → _) (D : ∀ i, PartialClassEmbedding.Test (X.self.all.axes (q i))), (∀ i, LatticeTranslates.Differs (S.T i) (ρ i) 2 (D i)) ∧
      ∀ ⦃κ : Type⦄ (z : ∀ i, κ → Deg (q i)), HasDeepNorm X l D z b) : ∃ U ∈ 𝓝 1, S.IsSteady (R.cell U) ε 2 b := by
  obtain ⟨W, near, above, envelope⟩ := R.exists_envelope cv up pos
  obtain ⟨U, u, inside⟩ := R.exists_cell (((R.eventually_ball cv up pos).and envelope).and small)
  choose! label m same using fun γ (m : γ ∈ R.cell U) => (R.cell_eq U).le m
  refine ⟨U, u, (turn <| label ·), W, near, above, fun γ k =>
    ⟨by simpa only [same γ k] using R.moves (m γ k), fun i => (R.mem_cone.1 (S.E i).2).1.fixed _, (inside _ (m γ k)).1⟩, fun γ => ?_⟩
  obtain ⟨q, D, differs, norm⟩ := calm fun i => ⟨_, (inside _ (m _ (γ i).2)).2 fun j => ⟨(m _ (γ i).2 j).1, trivial⟩⟩
  have dom (i) : (S.h i).1 ∈ Deg (q i) := by
    have x : IsConvex _ := (S.h i).2; have y := R.pulls (label (γ i)) x
    exact ⟨2, ((x.add x).add y).congr fun _ => by rw [(differs i).mean]; dsimp; ring, y.congr fun _ => by rw [(differs i).mean]; dsimp; ring⟩
  exact ⟨_, D, fun i j => widen (dom i) (S.g i j), differs, fun _ _ => rfl, norm _⟩

set_option maxHeartbeats 800000 in
theorem exists_footed (d : ℕ) [NeZero d] : ∃ (N : ℕ) (w K : ℝ), 0 < N ∧ ∀ {L : Lin} [World L] [Grand.Arith L] {n : ℕ} [Grand.HasField n]
    [NeZero n] {𝓖 : Grand.Setting L n} {P I α κ : Type} [Divisors P] [Fintype α] [Fintype κ] {X : Model P d} {turn : (α → Special n) → P → P} (R : True.Footed 𝓖 X turn) {U 𝓜}
    {l : Filter I} {V : I → Level X R.pull U} {E : I → R.map.base.cone} {g : ∀ i, κ → Deg (V i).H} {t : ∀ i, Transport.Test (V i).H} {a : ℝ}, IsLarge U → Tendsto E l R.map.base.deep →
      (∀ᶠ i in l, (V i).Z.1 = E i ∧ (V i).D = Subtype.val '' Set.range (g i) ∧
        ∀ j, 0 ≤ (g i j).1 ∧ (E i).1 - g i j ∈ R.map.base.cone ∧ (convex P).Dominates ((N : ℝ)⁻¹ • (E i).1) (g i j)) →
      NearlyFinite X 𝓜 l (V · |>.p) t → (∀ Λ ∈ 𝓜, ∀ᶠ γ in 𝓝 1, γ ∈ R.labels .univ → turn γ ∈ Λ) → 0 < a → Transport.Deep X l t (V · |>.D) (V · |>.p) a →
        Decides R.map l V w t (K * a) 0 := by
  obtain ⟨J, links, pJ⟩ := ((SheafComparison.hasLinks d).and (eventually_gt_atTop 0)).exists
  obtain ⟨N, w, K, pN, decides⟩ := exists_decides links pJ (Robustness.RegularPairs.exists_hasRegularLatticePairs d ·)
  refine ⟨N, w, K + 1, pN, ?_⟩
  intro L _ _ n _ _ 𝓖 P I α κ _ _ _ X turn R U 𝓜 l V E g t a large deep good ⟨M, pM, finite⟩ moves pa norm I' l' s lim Y F η m Rel pη smooth akin bound
  obtain ⟨ε, pε, le, tiny⟩ := ((eventually_le_nhds pM).and (((continuous_mul_const (K * (η + 2 * |m|) + 2 * |m|)).tendsto' 0 0 (zero_mul _)).eventually_le_const (mul_pos pa pη))).exists_gt
  obtain ⟨Λ, near, A, late, finite⟩ := finite ε pε
  obtain ⟨B, mem, all⟩ := (lim.eventually (good.and late)).exists_mem
  let h (j : B) : (convex P).Convex := ⟨(V (s j)).p, (V (s j)).ample.nef⟩
  have dom (j : B) : (V (s j)).H.1 ∈ Deg (h j) := (Summit.Fibres.deg_polarOf (V (s j)).ample).ge ((convex P).polar _).2
  have down : Tendsto (Subtype.val : B → I') (comap Subtype.val l') l' := tendsto_comap
  obtain ⟨T, plain, close, calm⟩ := finite (f := fun j : B => s j) dom (lim.comp down) fun j => ⟨(all j j.2).2, rfl⟩
  let S : Scales κ R.map.base U (comap (Subtype.val : B → I') l') := ⟨(E <| s ·), h, fun j => congrArg₂ (· + ·) (V _).fixed (all j j.2).1.1, deep.comp (lim.comp down),
    fun _ => (R.mem_cone.1 (E _).2).2, T, plain, fun j k => widen (dom j) (g _ k)⟩
  have kills (j : B) : Subtype.val '' Set.range (S.g j) = (V (s j)).D := by rw [(all j j.2).1.2.1, ← Set.range_comp, ← Set.range_comp]; rfl
  obtain rfl | _ := l'.eq_or_neBot
  · exact eventually_bot
  have key := decides (f := R.map) (L := fun j : B => V (s j)) (b := ε / M) (a := min 1 ((a + ε) / M)) (ζ := ⟨η, pη.le⟩) (m := ‖m‖₊) S (fun j => (V (s j)).p.2)
    (V (s l'.nonempty_of_neBot.some)).nef large (fun j => (all j j.2).1.1) (.of_forall fun j k => kills j ▸ ⟨_, ⟨k, rfl⟩, rfl⟩) R.flow_over_base.spans
    (.of_forall fun j e p _ ⟨u, cv, le, x, sec, eq⟩ => by
      obtain ⟨x, rfl⟩ := mk₂_surjective x
      refine ⟨x, (mk_mem_secs' (Divisors.smul_mem p.le (V _).z.2)).1 (sections_mono₂ (fun q => ?_) (mem_secs_of_mem_self_secs cv sec)), (Seeds.twice_mk ..).symm.trans eq⟩
      obtain ⟨p, onto⟩ := R.onto q
      simpa only [(V _).base, Pi.smul_apply, onto] using le p)
    (.of_forall fun j k => let ⟨x, y, z⟩ := (all j j.2).1.2.2 k; ⟨x, sub_nonneg.1 (R.mem_cone.1 y).2, y, z⟩)
    (fun _ p => let ⟨_, u, steady⟩ := R.exists_steady S (V (s l'.nonempty_of_neBot.some)).nef large.nonneg (moves Λ near) p calm
      ⟨_, _, R.ready.hasKernels R.flow_over_base.isBase u, R.ready.isCell _, steady⟩) one_le_two ⟨div_pos pε pM, (div_le_one pM).2 le⟩ ⟨by positivity, min_le_left ..⟩
    (by simp only [kills]; exact deep_of_near (f := fun j : B => s j) norm (lim.comp down) dom (fun _ => rfl) pM close) pη (fun k => (smooth k).comp down) (akin.comp down)
    ((down.eventually bound).mono fun _ h k => (h k).trans (le_abs_self m))
  filter_upwards [eventually_comap.1 key, mem, bound, eventually_all.2 fun k => (smooth k 1 one_pos).1.has] with j key mem bound has
  have each (k) : |value (t (s j)) (F j k) - M * Robustness.RegularPairs.testOf (T ⟨j, mem⟩) ((F j k).obj.chi <| widen (V (s j)).p.2 ·)| ≤ ε * |m| := by
    obtain ⟨G, same⟩ := Model.Over.exists_again (H := h ⟨j, mem⟩) (V (s j)).p.2 (F j k)
    obtain ⟨-, mass, thin, -⟩ := same ((convex P).polar _) (V (s j)).p rfl
    have := (close ⟨j, mem⟩ (E := G) ((has k).thick.congr (thin · |>.symm))).2
    grw [mass, bound k, le_abs_self m] at this
    simpa [value, PartialClassEmbedding.Test.lin, show G.obj.chi = ((F j k).obj.chi <| widen (V (s j)).p.2 ·) from funext fun g => (same g _ rfl).1] using! this
  replace key := mul_le_mul_of_nonneg_left (key ⟨j, mem⟩ rfl) pM.le
  grw [min_le_right] at key
  nth_rw 1 [← abs_of_pos pM] at key
  replace key := abs_le.1 ((abs_mul ..).trans_le (key.trans_eq (c := K * ((a + ε) * η + 2 * ε * |m|)) (by change M * (K * (_ * η + _ * |m|)) = _; field_simp)))
  have x := abs_le.1 (each true); have y := abs_le.1 (each false)
  exact abs_le.2 ⟨by linarith! only [key, x, y, tiny], by linarith! only [key, x, y, tiny]⟩

end FormsAsCovers.Summit.Diagonal
