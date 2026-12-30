import Gln.GaussianModel.AbcAndZeta.WittVanishing.Gluing.Pullback
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet NumberField Size Valuation

noncomputable section

namespace WittVanishing

variable {A : Type} [CommRing A] {η η' σ ι ι' δ δ' : Type} {F : Type} [Field F] [NumberField F]
  {R : OrderWithModulus F} {n m s k k' a a' b G Y : ℕ} {H g : ℝ}

theorem ChartFamily.exists_hasLargeMultipliers {ρ : ChartFamily (𝓞 F) η} {x : η → F}
    (abs_τ_le : ∀ i, |ρ.coordWeight i| ≤ H) (abs_γ_le : |ρ.γ| ≤ H)
    (isNear : ∀ c v i, R.IsNear (ρ.coordWeight i) (aeval x (ρ.coord c i)) v)
    (ne_zero : ∃ c, aeval x (ρ.multiplier c) ≠ 0)
    (le_height : ρ.γ + g ≤ absLogHeight fun c ↦ aeval x (ρ.multiplier c)) :
    ∃ chart, ρ.HasLargeMultipliers R H g x chart := by
  obtain ⟨c, hc⟩ := ne_zero
  have : Nonempty ρ.ChartIndex := ⟨c⟩
  choose chart largest using fun v : Place F ↦
    exists_eq_ciSup_of_finite (f := fun c ↦ v.abs (aeval x (ρ.multiplier c)))
  have pos (v : Place F) : 0 < v.abs (aeval x (ρ.multiplier (chart v))) :=
    largest v ▸ (v.abs.pos hc).trans_le (Finite.le_ciSup_of_le c le_rfl)
  exact ⟨chart,
    { abs_τ_le, abs_γ_le
      mult_ne_zero v := v.abs.pos_iff.1 (pos v)
      isNear v := isNear _ v
      le_placeAverage := by simpa only [largest, absLogHeight_eq_placeAverage] using le_height }⟩

theorem Atlas.VanishingChain.exists_one_lt_multiplier {𝒜 : Atlas A ι δ}
    (𝒯 : 𝒜.VanishingChain n (b + 1) k) (j : 𝒜.J) (hγ : 0 ≤ (𝒜.chartFamily j).γ) :
    ∃ g ∈ 𝒯.T b, ∃ c, 1 < g.v
      (firstCoordPow n (eval₂ (baseChange 𝒯.S 𝒯.σ) 𝒯.x ((𝒜.chartFamily j).multiplier c))) := by
  by_contra! integral
  have clears (g) (hg : g ∈ 𝒯.T b) : (𝒜.chartFamily j).ClearsPoles k 𝒯.σ g 1 := by
    rintro c t ht s hs -
    grw [mul_one, mem_ball, integral g hg c]
    exact Real.one_le_exp (by positivity)
  have zero : 𝒯.π 1 = 0 := (𝒯.cleared j b 1 one_mem_valuesDegreeLE clears).2 b.lt_succ_self
  simp at zero

abbrev ChartFamily.rename (ρ : ChartFamily A η) (f : η → η') : ChartFamily A η' :=
  { ρ with
    coord c i := .rename f (ρ.coord c i)
    multiplier c := .rename f (ρ.multiplier c) }

theorem ChartFamily.HasLargeMultipliers.rename {ρ : ChartFamily (𝓞 F) η} {f : η → η'} {x : η' → F}
    {chart : Place F → ρ.ChartIndex}
    (gains : ρ.HasLargeMultipliers R H g (x ∘ f) chart) :
    (ρ.rename f).HasLargeMultipliers R H g x chart :=
  { gains with
    mult_ne_zero := by simpa only [aeval_rename] using gains.mult_ne_zero
    isNear := by simpa only [aeval_rename] using gains.isNear
    le_placeAverage := by simpa only [aeval_rename] using gains.le_placeAverage }

namespace Atlas

variable {𝒜 : Atlas A ι δ}

def VanishingChain.comap {𝒜' : Atlas A ι' δ'} (𝒯 : 𝒜'.VanishingChain n s k') (hk : k ≤ k')
    {f : ι → ι'} {e : δ → δ'} (den : ∀ j, 𝒜'.den (e j) = rename f (𝒜.den j))
    {r : 𝒜.J → 𝒜'.J} (round : ∀ j, 𝒜'.chartFamily (r j) = (𝒜.chartFamily j).rename (Sum.map f e)) :
    𝒜.VanishingChain n s k :=
  𝒯.pullback (x := 𝒯.x ∘ Sum.map f e) (d := 1) (e := 0)
    (fun j ↦ by simpa [den, eval₂_rename] using! 𝒯.isPoint (e j))
    (fun _ ↦ isIsobaricBelow_valuesWeightLE _ _ _ _) (by simpa) fun j ↦
    ⟨r j, 1, one_mem_valuesDegreeLE, ⟨1, one_mem_valuesDegreeLE, one_mul 1⟩,
      fun _ g _ G _ clears ↦ by
        rw [round]
        simp only [ChartFamily.ClearsPoles, eval₂_rename, one_mul]
        exact fun c t ht s hs le ↦ ball_mono (by gcongr) (clears c t ht s hs le)⟩

variable (i : σ → ι)

def VanishingChain.HasDecayingRelation (𝒯 : 𝒜.VanishingChain n (b + 1) k) (D : ℕ) : Prop :=
  ∃ h : MvPolynomial σ 𝒯.K, h ≠ 0 ∧ h.totalDegree ≤ D ∧
    ∀ g ∈ 𝒯.T b, aeval (fun l ↦ firstCoordPow n (𝒯.x (.inl (i l)))) h ∈ g.decayGE 1

variable (𝒜) in
abbrev join (ℬ : Atlas A (σ ⊕ ι') δ') : Atlas A (ι ⊕ ι') (δ ⊕ δ') where
  J := 𝒜.J ⊕ ℬ.J
  den
    | .inl j => rename .inl (𝒜.den j)
    | .inr j => rename (Sum.map i id) (ℬ.den j)
  chartFamily
    | .inl j => (𝒜.chartFamily j).rename (Sum.map .inl .inl)
    | .inr j => (ℬ.chartFamily j).rename (Sum.map (Sum.map i id) .inr)

variable [Fintype σ] [Fintype ι] [Fintype ι'] [Fintype δ] [Fintype δ']

theorem SizeLE.join {ℬ : Atlas A (σ ⊕ ι') δ'} {C : Set A} (size : 𝒜.SizeLE Y C a)
    (size' : ℬ.SizeLE Y C a') : (𝒜.join i ℬ).SizeLE Y C (a + a') where
  width_le := by
    grw [← size.width_le, ← size'.width_le]
    simp +arith [width, ChartFamily.width]
  den
    | .inl j => rename_mem_smallPolysOver (size.den j) _
    | .inr j => rename_mem_smallPolysOver (size'.den j) _
  coord
    | .inl j, c, l => rename_mem_smallPolysOver (size.coord j c l) _
    | .inr j, c, l => rename_mem_smallPolysOver (size'.coord j c l) _
  mult
    | .inl j, c => rename_mem_smallPolysOver (size.mult j c) _
    | .inr j, c => rename_mem_smallPolysOver (size'.mult j c) _

end Atlas

variable (R k a Y g) in
structure HasForcedRelation [Fintype σ] (t : σ → F) : Prop where
  height_le (l) : absLogHeight₁ (t l) ≤ Y * g
  exists_hasDecayingRelation {ι δ : Type} [Fintype ι] [Fintype δ] {ℬ : Atlas (𝓞 F) (σ ⊕ ι) δ} {y}
    (size : ∀ C, ℬ.SizeLE Y C a) (gains : ℬ.HasLargeMultipliers R (Y * g) g y)
    (point_eq : y ∘ .inl ∘ .inl = t) :
    ∃ m b, ∃ 𝒯 : ℬ.VanishingChain (m + 1) (b + 1) 1, 𝒯.HasDecayingRelation .inl k

theorem Atlas.hasForcedRelation [Fintype σ] [Fintype ι] [Fintype δ] {𝒜 : Atlas (𝓞 F) ι δ}
    {x : ι ⊕ δ → F} {i : σ → ι} {w : ℕ} {Λ : ℝ}
    (relation : ∀ 𝒯 : 𝒜.VanishingChain (m + 1) (b + 1) k, k < 𝒯.p → 𝒯.HasDecayingRelation i k)
    (gains : 𝒜.HasLargeMultipliers R (Y * g) g x) (size : 𝒜.SizeLE Y (R.logHouseBall Λ) w)
    (degree_le : k ≤ Y ^ 2) (threshold_le : 2 * R.minkowskiThreshold ≤ g)
    (range : InVanishingRange R (w + a) (b + 1) (m + 1) Y Λ (Y * g)) :
    HasForcedRelation R k a Y g (x ∘ .inl ∘ i) := by
  refine ⟨fun _ ↦ gains.height_le _, fun {ι' δ' _ _ ℬ y} size' gains' shared ↦ ?_⟩
  let z := Sum.elim (Sum.elim (x ∘ .inl) (y ∘ .inl ∘ .inr)) (Sum.elim (x ∘ .inr) (y ∘ .inr))
  have x_eq : z ∘ Sum.map .inl .inl = x := by ext (l | j) <;> rfl
  have y_eq : z ∘ Sum.map (Sum.map i id) .inr = y := by
    ext ((l | l) | j)
    · exact congrFun shared.symm l
    all_goals rfl
  rw [← x_eq] at gains
  rw [← y_eq] at gains'
  have gains_z : (𝒜.join i ℬ).HasLargeMultipliers R (Y * g) g z :=
    { isPoint
        | .inl j => by simpa [eval₂_rename] using! gains.isPoint j
        | .inr j => by simpa [eval₂_rename] using! gains'.isPoint j
      height_le
        | .inl l => gains.height_le l
        | .inr l => gains'.height_le (.inr l)
      chartFamily
        | .inl j => (gains.chartFamily j).imp fun _ ↦ .rename
        | .inr j => (gains'.chartFamily j).imp fun _ ↦ .rename }
  have two_le : 2 ≤ Y := (Nat.le_self_pow (by omega) 2).trans range.two_pow_le
  have g_pos : 0 < g := by linarith [R.one_le_minkowskiThreshold]
  have le_gain := calc R.minkowskiThreshold + Y * g / Y ^ 2
    _ = R.minkowskiThreshold + g / Y := by field_simp
    _ ≤ g / 2 + g / 2 := by
      gcongr
      · linarith
      · exact mod_cast two_le
    _ = g := add_halves g
  obtain ⟨𝒯, hp⟩ : ∃ 𝒯 : (𝒜.join i ℬ).VanishingChain (m + 1) (b + 1) (Y ^ 2), k < 𝒯.p :=
    range.exists_vanishingChain (size.join i (size' _)) gains_z le_gain k
  let 𝒯₁ : 𝒜.VanishingChain (m + 1) (b + 1) k :=
    𝒯.comap degree_le (fun _ ↦ rfl) (r := .inl) fun _ ↦ rfl
  let 𝒯₂ : ℬ.VanishingChain (m + 1) (b + 1) 1 :=
    𝒯.comap (show 1 ≤ Y ^ 2 by nlinarith) (fun _ ↦ rfl) (r := .inr) fun _ ↦ rfl
  obtain ⟨h, ne_zero, h_degree, tiny⟩ : 𝒯₁.HasDecayingRelation i k := relation 𝒯₁ hp
  exact ⟨m, b, 𝒯₂, h, ne_zero, h_degree,
    Set.forall_mem_image.2 fun g hg ↦ tiny (g.comap _) ⟨g, hg, rfl⟩⟩

variable (A G) in
abbrev heightAtlas : Atlas A (Unit ⊕ Empty) Empty where
  J := Unit
  den := nofun
  chartFamily _ :=
    { ChartIndex := Fin 2, CoordIndex := Empty, coord _ := nofun, coordWeight := 0, γ := 0
      multiplier := ![X (.inl (.inl ())) ^ G, 1] }

theorem not_hasDecayingRelation_heightAtlas (hn : 0 < n)
    (𝒯 : (heightAtlas A G).VanishingChain n (b + 1) 1) : ¬ 𝒯.HasDecayingRelation .inl k := by
  rintro ⟨h, ne_zero, -, tiny⟩
  obtain ⟨g, hg, c, pole⟩ := 𝒯.exists_one_lt_multiplier () le_rfl
  let t := firstCoordPow n <| 𝒯.x (.inl (.inl ()))
  have product : aeval (fun _ ↦ t) h * t ∈ g.v.ball 𝒯.K 0 := by
    simpa using! mul_mem_ball (tiny g hg) ((g.le _).firstCoordPow_mem_ball hn)
  have integral : g.v t ^ G ≤ 1 := pow_le_one' (le_one_of_aeval_mul_mem ne_zero product) G
  refine pole.not_ge ?_
  match c with
  | 0 => simpa using integral
  | 1 => simp

theorem HasForcedRelation.mul_absLogHeight₁_lt {t : F}
    (forced : HasForcedRelation R k 8 Y g fun _ : Unit ↦ t) (hG : G ≤ Y) :
    G * absLogHeight₁ t < g := by
  by_contra! le
  let ℬ := heightAtlas (𝓞 F) G
  have size (C) : ℬ.SizeLE Y C 8 :=
    { width_le := by simp [ℬ, Atlas.width, ChartFamily.width]
      den := nofun
      coord := nofun
      mult
        | _, 0 => smallPolysOver_mono (by simpa) subset_rfl
          (pow_mem_smallPolyValues_mul (X_mem_smallPolysOver _) G)
        | _, 1 => one_mem_smallPolyValues }
  have multiplier_eq (c) : aeval (fun _ ↦ t) ((ℬ.chartFamily ()).multiplier c) = ![t ^ G, 1] c := by
    fin_cases c <;> simp [ℬ]
  have height_le : absLogHeight₁ t ≤ Y * g := forced.height_le ()
  have gains : ℬ.HasLargeMultipliers R (Y * g) g fun _ ↦ t :=
    { isPoint := nofun
      height_le _ := height_le
      chartFamily _ := ChartFamily.exists_hasLargeMultipliers (abs_τ_le := nofun)
        (abs_γ_le := abs_zero.trans_le ((absLogHeight₁_nonneg t).trans height_le))
        (isNear := fun _ _ ↦ nofun) (ne_zero := ⟨1, by simp [ℬ]⟩)
        (le_height := by
          rw [funext multiplier_eq, ← absLogHeight₁_eq_absLogHeight]
          simpa [ℬ] using le) }
  obtain ⟨m, b, 𝒯, relation⟩ := forced.exists_hasDecayingRelation size gains rfl
  exact not_hasDecayingRelation_heightAtlas m.succ_pos 𝒯 relation

end WittVanishing
