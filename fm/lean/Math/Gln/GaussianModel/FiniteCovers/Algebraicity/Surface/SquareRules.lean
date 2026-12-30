import Gln.GaussianModel.Foundations.Motives.Averages.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Existence.RootsStatement

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Places Filter Real Set
open Integers (placesOver)
variable {W : Lin} [World W] [Sheaves W] [Places W]

structure Cells (D : PrimeDivisors W Nat.Primes) (G : Type) where
  Split : ℕ → Prop
  prime {p} : Split p → p.Prime
  cell : Nat.Primes → W.Place → G
  isPart {p : Nat.Primes} (γ) : Split p → IsPart D p {v | cell p v = γ}
  law {p : Nat.Primes} (γ) : Split p → (placesOver D p).real {v | cell p v = γ} = (Nat.card G : ℝ)⁻¹

structure Strip (G : Type) where
  (lo hi h : ℝ)
  σ : G

namespace Strip
variable {G : Type}

structure Ok (B : Strip G) : Prop where
  le : B.lo ≤ B.hi
  short : B.hi - B.lo ≤ 1 / 2
  nonneg : 0 ≤ B.h

def mass [Fintype G] (B : Strip G) : ℝ := B.h * (B.hi - B.lo) / Fintype.card G

structure Family {ι : Type} (s : Finset ι) (B : ι → Strip G) : Prop where
  ok : ∀ i ∈ s, (B i).Ok
  apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B i).σ = (B j).σ → (B i).hi ≤ (B j).lo ∨ (B j).hi ≤ (B i).lo

end Strip

variable {D : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G]

structure Square (K : Cells D G) where
  Good : ℕ → Prop
  prime {p} : Good p → p.Prime
  eventually_good : ∀ᶠ p in atTop, p.Prime → Good p
  good_of_split {p} : K.Split p → Good p
  share : ∃ c : ℝ, 0 < c ∧ ∀ᶠ L in atTop, open Classical in c * (window L).card ≤ {p ∈ window L | K.Split p}.card
  ord (p : Nat.Primes) (a : ℝ) : W.Sub Unit
  anti_ord {p : Nat.Primes} : Good p → AntitoneOn (ord p) (Icc 0 1)
  neutral_ord {p : Nat.Primes} : Good p → ∀ a ∈ Icc 0 1, GaussianFoundations.Neutral (ord p a)
  rk_ord {p : Nat.Primes} : Good p → ∀ a ∈ Icc 0 1, rk (ord p a) = 1 - a
  curve (p : Nat.Primes) (γ : G) (a : ℝ) : W.Sub Unit
  anti_curve {p : Nat.Primes} (γ) : K.Split p → AntitoneOn (curve p γ) (Ioo 0 1)
  neutral_curve {p : Nat.Primes} (γ) : K.Split p → ∀ a ∈ Ioo 0 1, GaussianFoundations.Neutral (curve p γ a)
  rk_curve {p : Nat.Primes} (γ) : K.Split p → ∀ a ∈ Ioo 0 1, 1 - a / Nat.card G ≤ rk (curve p γ a)
  ker : Strip G → W.Sub Unit
  ker_anti {B B' : Strip G} : B.Ok → B'.Ok → B.σ = B'.σ → B.lo ≤ B'.lo → B'.hi ≤ B.hi → B'.h ≤ B.h → ker B ≤ ker B'
  rk_ker {ι : Type} {s : Finset ι} {B : ι → Strip G} {p : Nat.Primes} {a : ℝ} : Good p → Strip.Family s B → 0 ≤ a →
    a + ∑ i ∈ s, (B i).mass ≤ 1 → rk ((s.inf fun i => ker (B i)) ⊓ ord p a) = 1 - a - ∑ i ∈ s, (B i).mass
  cost : ℝ
  cost_one_le_constant : 1 ≤ cost
  ht_ker {B : Strip G} : B.Ok → B.lo < B.hi → B.h ≤ 1 →
    Flag.extendedHeight (ker B) ≤ .ofReal (B.mass * exp B.lo * (1 + cost * (B.hi - B.lo + B.h * log (2 / (B.hi - B.lo)))))
  far (S : Finset ℕ) {Z : Strip G} {ε : ℝ} : Z.Ok → Z.h ≤ 1 → 0 < ε → ∃ δ > 0, ∀ B : Strip G, B.Ok → B.hi - B.lo ≤ δ →
    B.h ≤ δ → δ⁻¹ ≤ B.lo → B.h * B.lo ≤ δ → ∃ (s : Finset Nat.Primes) (Δ : Nat.Primes → ℝ) (E : Nat.Primes → Set W.Place),
      (Z.mass - ε) * exp B.lo ≤ ∑ p ∈ s, Δ p * (placesOver D p).real (E p) ∧ ∀ p ∈ s, p.val ∉ S ∧ 0 < Δ p ∧ MeasurableSet (E p) ∧
        ∀ᵐ v ∂placesOver D p, v ∈ E p → ReductionLE v (Δ p * D.ord p v) (ker Z) (ker B)
  frob : Nat.Primes → W.Place → Equiv.Perm G
  frob_split {p : Nat.Primes} : K.Split p → ∀ᵐ v ∂placesOver D p, frob p v = 1
  generate (S : Finset ℕ) {f : ℝ → G → ℝ} : (∀ σ, Continuous (f · σ)) →
    (∀ p : Nat.Primes, Good p → p.val ∉ S → ∀ᵐ v ∂placesOver D p, ∀ ξ σ, f (ξ + log p.val) (frob p v σ) = f ξ σ) → ∀ ξ σ, f ξ σ = f 0 1
  vanish {p : Nat.Primes} {B : Strip G} {a a' Δ : ℝ} : Good p → B.Ok → 0 ≤ a → a ≤ a' → a' ≤ 1 → 0 < Δ →
    Δ < (a' - a - B.h * log p.val) * exp B.lo → ∀ᵐ v ∂placesOver D p, ReductionLE v (Δ * D.ord p v) (ord p a') (ker B ⊓ ord p a)
  curve_vanish {p : Nat.Primes} (γ) {B : Strip G} {a Δ : ℝ} : K.Split p → B.Ok → a ∈ Ioo 0 1 → 0 < Δ →
    Δ < (a - B.h * log p.val) * exp B.lo → ∀ᵐ v ∂placesOver D p, K.cell p v = γ * B.σ → ReductionLE v (Δ * D.ord p v) (curve p γ a) (ker B)
  onto {p : Nat.Primes} {ι : Type} {s : Finset ι} {B : ι → Strip G} {a ξ : ℝ} : Good p → Strip.Family s B → a ∈ Icc 0 1 →
    (∀ i ∈ s, ξ ≤ (B i).lo ∧ (B i).hi ≤ ξ + log p.val ∧ a + (B i).h * log p.val ≤ 1) →
    ∀ᵐ v ∂placesOver D p, ∑ i ∈ s, (B i).mass ≤ exc (val v (ord p a)) (s.inf fun i => val v (ker (B i) ⊓ ord p a))
  cross {p : Nat.Primes} {B : Strip G} {a : ℝ} (σ) : Good p → B.Ok → 0 ≤ a → a + B.h * log p.val ≤ 1 → ∀ᵐ v ∂placesOver D p,
    frob p v B.σ = σ → val v (ker ⟨B.lo + log p.val, B.hi + log p.val, B.h, σ⟩ ⊓ ord p a) = val v (ker B ⊓ ord p a)
  measurableSet_frob {p : Nat.Primes} (φ) : Good p → MeasurableSet {v | frob p v = φ}

end FiniteCoverTheory.DivisibilityMarkings.Av
