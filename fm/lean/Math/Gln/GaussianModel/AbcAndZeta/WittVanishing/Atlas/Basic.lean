import Gln.GaussianModel.AbcAndZeta.WittVanishing.Atlas.BoundedValuation
import Gln.GaussianModel.AbcAndZeta.WittVanishing.Atlas.OrderWithModulus
import Gln.ForMathlib.Elimination.Polynomial.Ball
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet NumberField Size

noncomputable section

namespace WittVanishing

structure ChartFamily (A : Type) [CommRing A] (η : Type) where
  (ChartIndex CoordIndex : Type)
  [finite_chart : Finite ChartIndex]
  [finite_coord : Finite CoordIndex]
  coord : ChartIndex → CoordIndex → MvPolynomial η A
  coordWeight : CoordIndex → ℝ
  multiplier : ChartIndex → MvPolynomial η A
  γ : ℝ

structure Atlas (A : Type) [CommRing A] (ι δ : Type) where
  J : Type
  [fintypeFamilyIndex : Fintype J]
  den : δ → MvPolynomial ι A
  chartFamily : J → ChartFamily A (ι ⊕ δ)

attribute [instance] ChartFamily.finite_chart ChartFamily.finite_coord Atlas.fintypeFamilyIndex

variable {A : Type} [CommRing A] {η ι δ : Type} {F : Type} [Field F] [NumberField F]
  {R : OrderWithModulus F} {n s k Y : ℕ} {H H' g g' : ℝ}

namespace ChartFamily

variable (ρ : ChartFamily A η)

variable (k) in
def ClearsPoles {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CommRing S] [Algebra K S]
    [CharP S p] (σ : A →+* WittVector p K) {x : η → WittVector p S}
    (g : BoundedValuation K n x) (G : S) : Prop :=
  ∀ f, ∀ t ≥ 0, ∀ s ≥ 0,
    (∀ i, g.v.WittSizeLE K n (t * ρ.coordWeight i + s) (eval₂ (baseChange S σ) x (ρ.coord f i))) →
      firstCoordPow n (eval₂ (baseChange S σ) x (ρ.multiplier f)) * G ∈ g.v.ball K
        ((t * ρ.γ + k * s) * p ^ (n - 1))

def width : ℕ := Nat.card ρ.ChartIndex * (Nat.card ρ.CoordIndex + 2) + 1

variable (R H g) in
structure HasLargeMultipliers (ρ : ChartFamily (𝓞 F) η) (x : η → F)
    (chart : Place F → ρ.ChartIndex) : Prop where
  abs_τ_le : ∀ i, |ρ.coordWeight i| ≤ H
  abs_γ_le : |ρ.γ| ≤ H
  mult_ne_zero : ∀ v, aeval x (ρ.multiplier (chart v)) ≠ 0
  isNear : ∀ v i, R.IsNear (ρ.coordWeight i) (aeval x (ρ.coord (chart v) i)) v
  le_placeAverage : ρ.γ + g ≤ placeAverage fun v ↦
    Real.log (v.abs (aeval x (ρ.multiplier (chart v))))

end ChartFamily

namespace Atlas

variable (𝒜 : Atlas A ι δ)

def IsPoint {B : Type*} [CommRing B] (σ : A →+* B) (x : ι ⊕ δ → B) : Prop :=
  ∀ j, eval₂ σ (x ∘ Sum.inl) (𝒜.den j) * x (Sum.inr j) = 1

variable (n s k) in
structure VanishingChain where
  p : ℕ
  [prime : Fact p.Prime]
  S : Type
  [commRing : CommRing S]
  [algebra : Algebra (AlgebraicClosure (ZMod p)) S]
  [charP : CharP S p]
  σ : A →+* WittVector p (AlgebraicClosure (ZMod p))
  x : ι ⊕ δ → WittVector p S
  isPoint : 𝒜.IsPoint (baseChange S σ) x
  T : ℕ → Set (BoundedValuation (AlgebraicClosure (ZMod p)) n x)
  π : S →ₐ[AlgebraicClosure (ZMod p)] AlgebraicClosure (ZMod p)
  cleared : ∀ j a, ∀ G ∈ valuesDegreeLE (AlgebraicClosure (ZMod p)) n k x,
    (∀ g ∈ T a, (𝒜.chartFamily j).ClearsPoles k σ g G) → (∀ g ∈ T (a + 1), G ∈ g.decayGE k) ∧
      (a < s → π G = 0)

attribute [instance] VanishingChain.prime VanishingChain.commRing VanishingChain.algebra
  VanishingChain.charP

variable {𝒜} in
abbrev VanishingChain.K (𝒯 : 𝒜.VanishingChain n s k) : Type := AlgebraicClosure (ZMod 𝒯.p)

variable {𝒜} in
def VanishingChain.pullback {ι' δ' : Type} {𝒜' : Atlas A ι' δ'} {k' d e : ℕ}
    (𝒯 : 𝒜'.VanishingChain n s k') {x : ι ⊕ δ → WittVector 𝒯.p 𝒯.S}
    (isPoint : 𝒜.IsPoint (baseChange 𝒯.S 𝒯.σ) x)
    (hx : ∀ l, (x l).IsIsobaricBelow (valuesWeightLE 𝒯.K n 𝒯.x) n d) (le : e + k * d ≤ k')
    (clears : ∀ j, ∃ j', ∃ ω ∈ valuesDegreeLE 𝒯.K n e 𝒯.x,
      (∃ ω' ∈ valuesDegreeLE 𝒯.K n e 𝒯.x, ω' * ω = 1) ∧
      ∀ a, ∀ g ∈ 𝒯.T a, ∀ G ∈ valuesDegreeLE 𝒯.K n (k * d) 𝒯.x,
        (𝒜.chartFamily j).ClearsPoles k 𝒯.σ (g.comap hx) G →
          (𝒜'.chartFamily j').ClearsPoles k' 𝒯.σ g (ω * G)) : 𝒜.VanishingChain n s k :=
  { 𝒯 with
    x, isPoint
    T a := (·.comap hx) '' 𝒯.T a
    cleared j a G hG cleared := by
      obtain ⟨j', ω, ω_mem, ⟨ω', ω'_mem, inverse⟩, clears⟩ := clears j
      replace hG := valuesDegreeLE_le hx hG
      obtain ⟨decays, vanishes⟩ := 𝒯.cleared j' a (ω * G)
        (valuesDegreeLE_mono le (mul_mem_valuesDegreeLE ω_mem hG))
        fun g hg ↦ clears a g hg G hG (cleared _ ⟨g, hg, rfl⟩)
      rw [show G = ω' * (ω * G) by rw [← mul_assoc, inverse, one_mul], Set.forall_mem_image]
      refine ⟨fun g hg ↦ Valuation.ball_mono ?_
        (Valuation.mul_mem_ball (g.mem_ball ω'_mem) (decays g hg)),
        fun lt ↦ by rw [map_mul, vanishes lt, mul_zero]⟩
      have nonneg := g.nonneg
      grw [← le]
      exact le_of_eq (by push_cast [BoundedValuation.comap]; ring) }

def width [Fintype ι] [Fintype δ] : ℕ :=
  Fintype.card δ + Fintype.card ι + ∑ j, (𝒜.chartFamily j).width + 2

variable (Y) in
structure SizeLE [Fintype ι] [Fintype δ] (C : Set A) (a : ℕ) : Prop where
  width_le : 𝒜.width ≤ a
  den : ∀ j, 𝒜.den j ∈ smallPolysOver Y C ι
  coord : ∀ j f i, (𝒜.chartFamily j).coord f i ∈ smallPolysOver Y C (ι ⊕ δ)
  mult : ∀ j f, (𝒜.chartFamily j).multiplier f ∈ smallPolysOver Y C (ι ⊕ δ)

variable (R H g) in
structure HasLargeMultipliers (𝒜 : Atlas (𝓞 F) ι δ) (x : ι ⊕ δ → F) : Prop where
  isPoint : 𝒜.IsPoint (algebraMap (𝓞 F) F) x
  height_le : ∀ l, absLogHeight₁ (x (.inl l)) ≤ H
  chartFamily : ∀ j, ∃ chart, (𝒜.chartFamily j).HasLargeMultipliers R H g x chart

theorem HasLargeMultipliers.mono {𝒜 : Atlas (𝓞 F) ι δ} {x : ι ⊕ δ → F}
    (gains : 𝒜.HasLargeMultipliers R H g x) (hH : H ≤ H')
    (hg : g' ≤ g) : 𝒜.HasLargeMultipliers R H' g' x :=
  { gains with
    height_le l := (gains.height_le l).trans hH
    chartFamily j := (gains.chartFamily j).imp fun _ gains ↦
      { gains with
        abs_τ_le i := (gains.abs_τ_le i).trans hH
        abs_γ_le := gains.abs_γ_le.trans hH
        le_placeAverage := gains.le_placeAverage.trans' (by gcongr) } }

end Atlas

variable (i : ι) (j : δ) (b : Bool) (e : ℤ)

variable (A) in
def unitVarPow : MvPolynomial (ι ⊕ δ) A :=
  bif b then X (.inl i) ^ e.toNat * X (.inr j) ^ (-e).toNat else 1

variable {i j}

theorem eval₂_unitVarPow {B : Type} [CommRing B] (φ : A →+* B) {x : ι ⊕ δ → B} (u : Bˣ)
    (hi : x (.inl i) = u) (hj : x (.inr j) = u⁻¹.val) :
    eval₂ φ x (unitVarPow A i j b e) = ((bif b then u else 1) ^ e).val := by
  obtain ⟨m, rfl | rfl⟩ := e.eq_nat_or_neg <;> cases b <;> simp [unitVarPow, hi, hj, ← inv_pow]

variable {e} in
theorem unitVarPow_mem_smallPolysOver {C : Set A} (le : e.natAbs ≤ Y) :
    unitVarPow A i j b e ∈ smallPolysOver Y C _ := by
  have power_mem (l) (m : ℕ) : X l ^ m ∈ smallPolysOver (m * 1) C (ι ⊕ δ) :=
    pow_mem_smallPolyValues_mul (X_mem_smallPolysOver l) m
  cases b
  · exact one_mem_smallPolyValues
  · exact smallPolysOver_mono (by omega) subset_rfl
      (mul_mem_smallPolyValues_add (power_mem _ _) (power_mem _ _))

end WittVanishing
