import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.PlateauHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.LengthBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.BlurComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Covers
open scoped Grand.Volume NNReal

variable {P : Type} [Divisors P] {d n N K : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn]

variable (K) in
def IsRun.HasBlur {H far b T k 𝓣 δ} {E : Middle.Scene c.toSetup X N far} {p : PolarisationChoice D H} {A : Covers.Setting E H b T k 𝓣 δ} {S} (h : IsRun p A S) (γ : Laurent.Sym)
    (Φ : ℚ → Tolerance n L → Prop) (cell : Set c.𝔾) (u : ℚ) (ε e δ₀ Λ κ z : ℝ) : Prop := ∃ (a t : _) (F : (A.input γ).Sheet) (M : _), ∃ r > 0, Φ a t ∧
  Inner.IsInner K δ₀ a E.T.𝒰 (A.cover h.window true) ∧ Spreads F M true cell u a ε e r t ∧
  (∀ i ∈ Finset.Icc 1 N, ∀ᶠ q in E.T.𝒰, RamanujanBound.len ((F.reading.mod A.scene.terms M q).obj (i • (A.scene.L q).h)) ≤ r * Λ) ∧
  ∃ (τ : ℚ) (x ξ Λ' R : _), 0 ≤ a ∧ (z + A.x ≤ τ ∧ (τ + a : ℝ) ≤ K - 1) ∧ A.IsClose h.window D.unit K z x ξ ∧ Robustness.Fine.IsPlateau E.T.𝒰 (A.cover h.window true) K Λ' z z 0 a x ∧
    M.IsCore R ∧ F.IsProduct (A.scene.terms.lift ⟨0, M.gen, R⟩) ∧ F.LengthBoundedModThick (A.scene.terms.lift ⟨0, M.gen, R⟩) true a τ (r * κ) z

omit [NeZero d] in
theorem rests_mono {far T m} {E : Middle.Scene c.toSetup X N far} {U : Middle.Input E T m} {F : U.Sheet} {M j a τ} {κ κ' z z' : ℝ} (h : F.LengthBoundedModThick M j a τ κ z) (x : κ ≤ κ')
    (y : z ≤ z') : F.LengthBoundedModThick M j a τ κ' z' := fun V l t => (h V l t).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal x) (add_le_add le_rfl (ENNReal.ofReal_le_ofReal y)))

variable (D) in
set_option maxHeartbeats 1600000 in
theorem Data.exists_blur (N0 : 0 < N) (wide : N + 3 ≤ K) : ∃ C ≥ (1 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ⦃cell u ε δ₀⦄, cell ∈ 𝓝 1 → 0 < u → 0 < ε → C * ε ≤ 1 →
    δ₀ ∈ Ioc 0 8⁻¹ → ∃ κ : ℝ≥0, ∀ᶠ z : ℝ in 𝓝[>] 0, ∃ x > (0 : ℝ), ∀ ξ > (0 : ℝ), ∃ T : ℚ, (T : ℝ) ∈ Ioc 0 ξ ∧ (T : ℝ) ≤ z ∧ (T : ℝ) ≤ 1 / 16 ∧
    ∀ᶠ j in atTop, ∀ b : Numbers, b.K = K + d + 5 → b.T = T → b.η ≤ T → b.s = s → ∀ (k) (Φ : ℚ → Tolerance n L → Prop), (∀ a : ℚ, 8 * (K * x) ≤ a → ReachesTolerance N (Φ a)) →
    ∃ 𝓛 : Finset ℚ, ↑𝓛 ⊆ Icc (1 / 16 : ℚ) N ∧ ∀ {H far 𝓣 δ} {E : Middle.Scene c.toSetup X N far} {p : PolarisationChoice D H} {A : Covers.Setting E H b T k 𝓣 δ} {S} (h : IsRun p A S) (γ),
      p.j = j → h.HasBlur K γ (fun a t => Φ a t ∧ t.𝓛 ⊆ 𝓛) cell u ε (C * ε) δ₀ Λ κ z := by
  classical
  obtain ⟨A, C, blurs⟩ := Middle.blurs c.toSetup X
  obtain ⟨Λ, Λ0, plateau⟩ := Robustness.Fine.exists_plateau X K A
  have room : (N + 3 : ℝ) ≤ K := mod_cast wide
  have N1 : (1 : ℝ) ≤ N := mod_cast N0
  refine ⟨max 1 C, le_sup_left, Λ + 4, by linarith only [Λ0], ((eventually_mul 1 one_pos).and (eventually_mul (N * Summit.Transport.cost d ((d + 2) * (K + d + 5 + 8))) (y := 1 / 4))).mono
    fun s ⟨⟨_, s₁⟩, _, s₂⟩ cell u₀ ε δ₀ near u₀0 ε0 ε1 mem => ?_⟩
  obtain ⟨u, ⟨u0, u₁⟩, ⟨-, u₂⟩, -, u₃⟩ := ((eventually_rat_mul Λ (half_pos ε0)).and (Eventually.and (Ioc_mem_nhdsGT u₀0) (Ioc_mem_nhdsGT one_half_pos))).exists
  obtain ⟨w, w0, blurs⟩ := blurs (τ := N + 1) (N * Λ) N0 (lt_add_one _) u0 ε0 near
  have w0' : (0 : ℝ) < w := mod_cast w0
  obtain ⟨y, ⟨y0, y₁⟩, ⟨-, y₂⟩, -, y₃⟩ := ((eventually_mul N (y := 1 / 8)).and ((eventually_mul N (y := w / 4)).and
    (Ioc_mem_nhdsGT (show (0 : ℝ) < (2 * (K + d + 5 : ℝ))⁻¹ by positivity)))).exists
  have yN := le_mul_of_one_le_left y0.le N1
  obtain ⟨𝓥, inside, plateau⟩ := plateau δ₀ mem y y0 _ (blurs.and ((eventually_rat_mul A y0).and (eventually_rat_mul 1 one_pos)))
  choose κ blurs using fun v : 𝓥 => (inside v v.2).2.1
  refine ⟨∑ v, κ v, ((eventually_mul 1 y0).and (eventually_mul 10 ε0)).mono fun z ⟨⟨z0, z₁⟩, _, z₂⟩ => ?_⟩
  obtain ⟨𝓞, plateau⟩ := plateau z z0
  obtain ⟨x, plateau, x₀⟩ := (plateau.and (Ioc_mem_nhdsGT (show (0 : ℝ) < K by linarith only [room, N1]))).exists
  obtain ⟨η₀, plateau, η₀0 : 0 < η₀⟩ := (plateau.and self_mem_nhdsWithin).exists
  obtain ⟨ξ₀, ξ₀0, close⟩ := exists_close K D x₀ η₀0
  refine ⟨x, x₀.1, fun ξ ξ0 => ?_⟩
  obtain ⟨T, ⟨T0, T₁⟩, ⟨-, T₂⟩, -, Tz⟩ := ((eventually_rat_mul 1 ξ0).and ((eventually_rat_mul 1 ξ₀0).and (eventually_rat_mul 11 z0))).exists
  have T0' : (0 : ℝ) < T := mod_cast T0
  rw [one_mul] at z₁ T₁ T₂
  refine ⟨T, ⟨T0', T₁⟩, by linarith only [Tz, z0], by linarith only [Tz, z₁, yN, y₁], close.mono fun j close b eK eT eη es k Φ tolerates => ?_⟩
  let Ω := {o : 𝓥 × 𝓞 // o.2.1 ∈ Icc (o.1.1 / 2) o.1.1 ∧ 8 * (K * x) ≤ o.2.1}
  have power (o : Ω) : o.1.2.1 ∈ Icc 0 o.1.1.1 := ⟨(half_pos (inside _ o.1.1.2).1).le.trans o.2.1.1, o.2.1.2⟩
  choose w₂ first w₂0 w₂1 using fun o : Ω => ((tolerates _ o.2.2).and (Ioc_mem_nhdsGT one_half_pos)).exists
  choose τ₂ δ₂ δ₂0 first using first
  choose K₂ η₂ η₂0 blurs using fun o : Ω => blurs o.1.1 _ (power o) (b.thickness d k c.M.X.tower.v).toNNReal T
    ⟨T0.le, (Rat.cast_le (K := ℝ)).1 (by push_cast; linarith only [Tz, z₁, yN, y₂, w0'])⟩ _ (w₂0 o) (τ₂ o ⊔ (N + 1)) _ (lt_min (δ₂0 o) z0)
  choose 𝓐 𝓛 heights first using fun o => first o (K₂ o) _ (η₂0 o)
  refine ⟨.biUnion .univ 𝓛, fun _ m => let ⟨o, _, m⟩ := Finset.mem_biUnion.1 m; heights o m, fun {H far 𝓣 δ E p U S} h γ ej => ?_⟩
  obtain ⟨close, cover⟩ := close h ej (eT.trans_le T₂) (eη.trans T₂) (by linarith only [es, s₁]) (by linarith only [eK]) (by omega)
  obtain ⟨v₀, mv, a, ma, between, large, flat⟩ := plateau (U.cover h.window) cover
  let o : Ω := ⟨(⟨v₀, mv⟩, ⟨a, ma⟩), between, large⟩
  have Nη : N * (2 * b.η) ≤ N * y := by gcongr; linarith only [eη, Tz, z₁, T0']
  have a1 : (a : ℝ) ≤ 1 := by linarith only [(Rat.cast_le (K := ℝ)).2 between.2, (inside _ mv).2.2.2.2]
  obtain ⟨r, r0, ν, ν0, blurs⟩ := blurs o (𝓐 o)
  obtain ⟨W, M, built, -, ⟨τ, ⟨τ₁, τ₂⟩, cores⟩, blur⟩ := blurs U.scene (U.input γ) fun i =>
    (close y ⟨by linarith only [eT, Tz, z₁, T0'], eK ▸ y₃⟩).isInner γ (s := A * v₀) (by push_cast; exact (flat i).2.1) Λ0.le y0.le (power o).1
      (mul_nonneg A.cast_nonneg (inside _ mv).1.le) le_rfl (by push_cast; exact (inside _ mv).2.2.1.2) (by linarith only [h.x, eT, Tz, z₁, yN, y₂, w0'])
      (by push_cast; linarith only [room, a1]) (by rw [Numbers.range, eK, es]; linarith only [s₂, y₁, Nη]) (by linarith only [y₂, Nη])
  obtain ⟨fits, R, core, prod, rests⟩ := cores true
  replace close := close z ⟨by linarith only [eT, Tz, T0'], z₁.trans (eK ▸ y₃)⟩
  have spreads : Spreads W (M true) true cell u a ε (max 1 C * ε) r ⟨w₂ o, _, _, K₂ o, η₂ o, 𝓐 o, 𝓛 o⟩ :=
    ⟨built, fits, core.src, (blur true).1, ν, ν0, fun σ s a b e j => ((blur true).2 σ s a b e j).trans (by gcongr; exact le_sup_right)⟩
  rify at τ₁ τ₂
  refine ⟨a, _, W, _, r, r0, ⟨first o, Finset.subset_biUnion_of_mem 𝓛 (Finset.mem_univ o)⟩, (flat true).1, Spreads.mono spreads u₂ le_sup_left inf_le_left, fun i m => ?_,
    τ, _, _, _, R, (power o).1, ⟨by linarith only [h.x, eT, Tz, z₁, yN, y₂, w0', τ₁], by linarith only [τ₂, a1, room]⟩, close, (flat true).2.2, core, prod,
    rests_mono rests (by gcongr; exact Finset.single_le_sum (f := κ) (fun _ _ => zero_le) (Finset.mem_univ _)) inf_le_right⟩
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.1 m
  have range {t : ℚ} (k : t ∈ Icc (i - u) i) : z + U.x ≤ t ∧ (t + a : ℝ) ≤ K - 1 := by
    obtain ⟨k, l⟩ := k
    rify at k l u₃ lo hi; constructor <;> linarith only [h.x, eT, Tz, z₁, yN, y₁, k, l, u₃, lo, hi, a1, room]
  exact (spreads.len_le m (power o).1 u0.le (lt_min (δ₂0 o) z0).le r0 (by qify at lo; linarith only [w₂1 o, u₃, lo]) (le_sup_of_le_right (add_le_add (mod_cast hi) (mod_cast a1)))
    Λ0.le z0.le b.η0.le (by linarith only [u₁, z₂, eη, Tz, z0, min_le_right (δ₂ o) z])
    fun _ k _ l => close.interior_le (flat true).2.2 (power o).1 (range k) γ (E.index i) (range l)).mono fun q l =>
      l.trans (mul_le_mul_of_nonneg_left (by linarith only [ε1, eη, Tz, z₁, yN, y₁]) r0.le)

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
