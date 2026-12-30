import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.SmallIndexReductions.CurveAndBox
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TwistedProducts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Topology Fintype NumberField

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Window

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems TranscendenceDegreeOne TranscendenceDegreeOne.E ValLat PP

variable {b : PeriodBoundConeSystems.Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ}
  [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)} {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r}
  {w : FixedPlaceWindow m o}

section

variable {j : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem red_bot : w.D.r j ι ⊥ = ⊥ :=
  RkLat.eq_bot_of_val (show lg _ ≤ 0 by rw [w.D.preserves_length, length_bot₂])

variable (wf : WindowLaws₂ w)
include wf

theorem red_ker (θ : Matrix κ ι (𝓞 K)) :
    w.D.r j ι (Sub.comap (PeriodBoundConeSystems.up θ) ⊥) ≤ Sub.comap (θ.map (o.ρ₀ j)) ⊥ :=
  Sub.map_le_iff.1 <| ((wf.idx j).map θ _).trans <|
    ((w.D.r j κ).monotone (Sub.map_le_iff.2 le_rfl)).trans red_bot.le

theorem map_selection_reduction_le (e : κ → ι) {x : (m.mo j).M.Sub ι} {y : (m.mo j).M.Sub κ}
    (h : Sub.map (sel K e) x ≤ y) : (w.D.r j ι x).map (sel _ e) ≤ w.D.r j κ y := by
  have := (wf.idx j).map (sel _ e) x
  rw [PeriodBoundConeSystems.up, selectionMatrix_map₄, selectionMatrix_map₄] at this
  exact this.trans ((w.D.r j κ).monotone h)

theorem red_pi (x : (m.mo j).M.Sub ι) :
    w.D.r j (ι × κ) (Sub.pi fun _ => x) ≤ Sub.pi fun _ => w.D.r j ι x :=
  le_pi.2 fun q => map_selection_reduction_le wf _ ((le_pi (S := fun _ => x)).1 le_rfl q)

theorem red_pow (U : (m.mo j).M.Sub Unit) : w.D.r j ι (Sub.pow ι U) ≤ (w.D.r j _ U).pow ι :=
  fun x hx => Sub.mem_pow.2 fun a => map_selection_reduction_le wf (fun _ : Unit => a)
    ((Sub.map_pow_le _ _).trans (Sub.pow_unit _).le) (Sub.mem_map_selection_iff.2 ⟨x, hx, rfl⟩)

theorem rel_corner {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] {θ : Matrix κ ι (𝓞 K)}
    {Θ : Matrix μ μ (𝓞 K)} {a : Matrix μ ι (𝓞 K)} {a' : Matrix ι μ (𝓞 K)} {c : Matrix μ κ (𝓞 K)}
    {c' : Matrix κ μ (𝓞 K)} (ha : a' * a = 1) (hc : c' * c = 1) (h : Θ * a = c * θ)
    (h' : c' * Θ = θ * a') (x : (m.mo j).M.Sub ι) :
    rel (w.D.r j κ (x.map (PeriodBoundConeSystems.up θ))) ((w.D.r j ι x).map (θ.map (o.ρ₀ j))) ≤
      rel (w.D.r j μ ((x.map (PeriodBoundConeSystems.up a)).map (PeriodBoundConeSystems.up Θ)))
        ((w.D.r j μ (x.map (PeriodBoundConeSystems.up a))).map (Θ.map (o.ρ₀ j))) := by
  refine ((rel_mono_left ?_ _).trans (rel_anti_right _ ?_)).trans (rel_map_le₂ (c'.map (o.ρ₀ j)) _ _)
  · have := Sub.map_mono (c'.map (o.ρ₀ j)) ((wf.idx j).map c (x.map (PeriodBoundConeSystems.up θ)))
    simpa only [PeriodBoundConeSystems.up, Sub.map_map, ← Matrix.map_mul, hc, h,
      Matrix.map_one _ (map_zero _) (map_one _), Sub.map_one] using this
  · have := Sub.map_mono (θ.map (o.ρ₀ j)) ((wf.idx j).map a' (x.map (PeriodBoundConeSystems.up a)))
    simpa only [PeriodBoundConeSystems.up, Sub.map_map, ← Matrix.map_mul, ha, h',
      Matrix.map_one _ (map_zero _) (map_one _), Sub.map_one] using this

end

theorem e_red {ι : ExponentialSizeIndexSets b} {j : ℕ} (x : W.L.T ι j) :
    w.S.e ((w.D.v ι j).f x) = w.D.r j _ (m.e x) := w.D.e_v x

abbrev sumIx (ι κ : ExponentialSizeIndexSets b) : ExponentialSizeIndexSets b where
  ι j := ι.ι j ⊕ κ.ι j
  small := by
    obtain ⟨C, h⟩ := (ι.mul κ).small
    refine ⟨2 + C, h.mono fun j h => ?_⟩
    have h₁ : (1 : ℝ) ≤ card (ι.ι j) := Nat.one_le_cast.2 card_pos
    have h₂ : (1 : ℝ) ≤ card (κ.ι j) := Nat.one_le_cast.2 card_pos
    rw [card_prod, Nat.cast_mul] at h
    rw [card_sum, Nat.cast_add]
    refine (Real.log_le_log (y := 2 * (card (ι.ι j) * card (κ.ι j))) (by positivity)
      (by nlinarith)).trans ?_
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_le_self zero_le_two, b.ge j]

theorem fine_map (wf : WindowLaws₂ w) {H n : ℕ → ℝ} (bud : PeriodBoundConeSystems.Bud b H) (hn : ∀ j, 0 ≤ n j)
    (fine : Fine w.S o.ρ₀ w.D.v H n) {ι κ : ExponentialSizeIndexSets b} (θ : PeriodBoundConeSystems.Mat (fun _ => 𝓞 K) κ ι) {C C₀ : ℝ}
    (hC : 0 < C) (hcard : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j))
    (hθ : ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C₀ * H j) (θ j)) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in (b.U : Filter ℕ), ∀ x ∈ (W.g H ι).Low D j,
      n j * rel ((w.D.v κ j).f (W.L.mp (PeriodBoundConeSystems.up (θ j)) x))
        (w.S.mp ((θ j).map (o.ρ₀ j)) ((w.D.v ι j).f x)) ≤ ε := by
  let a : PeriodBoundConeSystems.Mat (fun _ => 𝓞 K) (sumIx ι κ) ι := fun _ => Matrix.fromRows 1 0
  let Θ : PeriodBoundConeSystems.Mat (fun _ => 𝓞 K) (sumIx ι κ) (sumIx ι κ) := fun j => Matrix.fromBlocks 0 0 (θ j) 0
  obtain ⟨D', hD'⟩ := low_image_of_card_le (W := W) (C := 1) a 0 bud (.of_forall fun j => by simp)
    (.of_forall fun j => hs_ite (by rintro (x | x) y <;> simp [a, Matrix.one_apply, em]) _) D
  have hΘ : ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C₀ * H j) (Θ j) := hθ.mono fun j h => by
    rintro (x | x) (y | y) σ <;> simp [Θ, Real.exp_nonneg, h _ _ σ]
  filter_upwards [hcard, hD', fine.map _ _ Θ C₀ D' (.refl _) hΘ (ε / (C + 1)) (by positivity)]
    with j hcard hD' h x hx
  refine le_trans ?_ ((le_div_iff₀ (by positivity)).1 (h _ (hD' () x hx)))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hn j)
  rw [rel_e, rel_e w.S, mul_right_comm]
  refine mul_le_mul ?_ ?_ (rel_nonneg _ _) (by positivity)
  · rw [le_inv_mul_iff₀ ((sumIx ι κ).pos j), mul_inv_le_iff₀ (κ.pos j), card_sum, Nat.cast_add]
    linarith
  · rw [w.S.e_mp, w.S.e_mp, e_red, e_red, e_red, e_red, m.e_mp, m.e_mp, m.e_mp]
    exact rel_corner wf (θ := θ j) (Θ := Θ j) (a := a j)
      (a' := Matrix.fromCols 1 0) (c := Matrix.fromRows 0 1)
      (c' := Matrix.fromCols 0 1) (by simp [a, Matrix.fromCols_mul_fromRows])
      (by simp [Matrix.fromCols_mul_fromRows]) (by simp [a, Θ, Matrix.fromBlocks_mul_fromRows])
      (by simp [Θ, Matrix.fromCols_mul_fromBlocks]) _

end MainClauses.AnabelianReciprocity.ProP.Bound.Window
