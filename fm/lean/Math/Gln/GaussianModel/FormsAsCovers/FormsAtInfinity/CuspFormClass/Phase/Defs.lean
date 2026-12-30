import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.GoodPlaces

namespace FormsAsCovers.Infinity.Phase
open Grand NumberField FormsAsCovers.Graph Patch
open FormsAsCovers.Tube (view)
open FormsAsCovers.Boundary.Leaf (IsWeak isWeak_iff isWeak_smul)
variable {n k : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] (K : Complexify n k) (K' : Complexify (base n) 1)

def InPhase (δ₀ : ℂ) (p : Pair n) : Prop := ∀ ⦃b : BlurredBall n n⦄ ⦃b' : BlurredBall (base n) (base n)⦄ ⦃x q⦄, (view p.chain 1).IsSmoothedChain b →
  Represents K b.toBallForms x → (view p.det 1).IsSmoothedChain b' → Represents K' b'.toBallForms q → detAt x ^ 4 = δ₀ * q.1 0 0 ^ 4

def inPhasePairs [NeZero n] (ε : ℝ) (δ₀ : ℂ) : Set (Pair n) := {p ∈ Pole.good n ε | IsWeak p.chain ε → InPhase K K' δ₀ p}

variable [NeZero n] {K K'} {ε : ℝ} {δ₀ : ℂ} {p : Pair n}

theorem inPhasePairs_subset : inPhasePairs K K' ε δ₀ ⊆ Pole.good n ε := fun _ => And.left

theorem phase_eq (m : p ∈ inPhasePairs K K' ε δ₀) {b : BlurredBall n n} {b' : BlurredBall (base n) (base n)} {x q} (hb : (view p.chain 1).IsSmoothedChain b)
    (r : Represents K b.toBallForms x) (ne : detAt x ≠ 0) (small : ‖yAt x‖ ≤ ε) (hb' : (view p.det 1).IsSmoothedChain b')
    (r' : Represents K' b'.toBallForms q) : detAt x ^ 4 = δ₀ * q.1 0 0 ^ 4 := by
  refine m.2 (isWeak_smul.1 ((isWeak_iff r hb).2 ?_)) hb r hb' r'
  rw [yAt, norm_div, div_le_iff₀ (by positivity)] at small
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) small 2

end FormsAsCovers.Infinity.Phase
