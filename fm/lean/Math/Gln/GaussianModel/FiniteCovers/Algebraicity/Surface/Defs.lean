import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags Filter Real
open scoped ENNReal
open GaussianFoundations.Integers (placesOver)
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells 𝒟 G} [Terms W K]

structure Polys (W : Lin) [World W] (G : Type) where
  ord (p : ℕ) : GaussianFoundations.Flag (W.Sub Unit)
  curve (v : ℕ × G) : GaussianFoundations.Flag (W.Sub Unit)
  ker : Strip G → W.Sub Unit

structure Polys.IsPlace (Q : Polys W G) (p : ℕ) (ω : W.Place) (φ : Equiv.Perm G) : Prop where
  vanish {B : Strip G} {a : ℝ} : B.Ok → 0 ≤ a → a + B.h * log p ≤ 1 →
    (fibreAt ω).red ((Q.ord p) (a + B.h * log p)) ≤ (fibreAt ω).red (Q.ker B ⊓ (Q.ord p) a)
  onto {ι : Type} {s : Finset ι} {B : ι → Strip G} {a ξ : ℝ} : Strip.Family s B → 0 ≤ a →
    (∀ i ∈ s, ξ ≤ (B i).lo ∧ (B i).hi ≤ ξ + log p ∧ a + (B i).h * log p ≤ 1) →
    GaussianFoundations.exc ((fibreAt ω).red ((Q.ord p) a)) (s.inf fun i => (fibreAt ω).red (Q.ker (B i) ⊓ (Q.ord p) a)) = ∑ i ∈ s, (B i).mass
  cross {B : Strip G} {a : ℝ} : B.Ok → 0 ≤ a → a + B.h * log p ≤ 1 →
    (fibreAt ω).red (Q.ker ⟨B.lo + log p, B.hi + log p, B.h, φ B.σ⟩ ⊓ (Q.ord p) a) =
      (fibreAt ω).red (Q.ker B ⊓ (Q.ord p) a)

variable (K) in
structure Surface extends Polys W G where
  Good : ℕ → Prop
  prime {p} : Good p → p.Prime
  eventually_good : ∀ᶠ p in atTop, p.Prime → Good p
  good_of_split {p} : K.Split p → Good p
  share : ∃ c : ℝ, 0 < c ∧ ∀ᶠ L in atTop, open Classical in c * (window L).card ≤ {p ∈ window L | K.Split p}.card
  neutral_ord {p} : Good p → Neutral (ord p)
  inCap_ord {p} : Good p → (ord p ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const 1))
  len_ord {p} {a : ℝ} : Good p → 0 ≤ a → a ≤ 1 → GaussianFoundations.rk ((ord p) a) = 1 - a
  curve_eq_ord_of_not_split {v : ℕ × G} : ¬K.Split v.1 → curve v = ord v.1
  neutral_curve {v : ℕ × G} : Good v.1 → Neutral (curve v)
  inCap_curve {v : ℕ × G} : Good v.1 → (curve v ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const 1))
  len_curve {v : ℕ × G} {a : ℝ} : K.Split v.1 → 0 ≤ a → a ≤ 1 → 1 - a / Nat.card G ≤ GaussianFoundations.rk ((curve v) a)
  ker_anti {B B' : Strip G} : B.Ok → B'.Ok → B.σ = B'.σ → B.lo ≤ B'.lo → B'.hi ≤ B.hi → B'.h ≤ B.h → ker B ≤ ker B'
  len_ker {ι : Type} {s : Finset ι} {B : ι → Strip G} {p} {a : ℝ} : Good p → Strip.Family s B → 0 ≤ a →
    a + ∑ i ∈ s, (B i).mass ≤ 1 → GaussianFoundations.rk ((s.inf fun i => ker (B i)) ⊓ (ord p) a) = 1 - a - ∑ i ∈ s, (B i).mass
  cost : ℝ
  cost_one_le_constant : 1 ≤ cost
  ht_ker {B : Strip G} : B.Ok → B.lo < B.hi → B.h ≤ 1 →
    extendedHeight (ker B) ≤ .ofReal (B.mass * exp B.lo * (1 + cost * (B.hi - B.lo + B.h * log (2 / (B.hi - B.lo)))))
  J_ord {p} {B : Strip G} (γ : G) : Good p → B.Ok → B.lo < B.hi → B.h ≤ 1 →
    exp B.lo * (GaussianFoundations.Flag.mean (ord p) - B.mass * B.h * log p) ≤ J (p, γ) (GaussianFoundations.Flag.ind (ker B)) ((exp B.lo : ℝ) • ord p)
  J_curve {v : ℕ × G} {B : Strip G} : Good v.1 → B.Ok → B.lo < B.hi → B.h ≤ 1 →
    exp B.lo * (GaussianFoundations.Flag.mean (curve v) - B.mass * B.h * log v.1) ≤ J (v.1, v.2 * B.σ) (GaussianFoundations.Flag.ind (ker B)) ((exp B.lo : ℝ) • curve v)
  far (S : Finset ℕ) {Z : Strip G} {ε : ℝ} : Z.Ok → Z.h ≤ 1 → 0 < ε → ∃ δ > 0, ∀ B : Strip G, B.Ok → B.hi - B.lo ≤ δ →
    B.h ≤ δ → δ⁻¹ ≤ B.lo → B.h * B.lo ≤ δ → Lies 𝒟 S (ker Z) (ker B) ((Z.mass - ε) * exp B.lo)
  vanish_deep {p : Nat.Primes} {B : Strip G} {a a' Δ : ℝ} : Good p → B.Ok → 0 ≤ a → a ≤ a' → a' ≤ 1 → 0 < Δ →
    Δ < (a' - a - B.h * log p.val) * exp B.lo → ∀ᵐ ω ∂placesOver 𝒟 p,
    (deepAt ω (Δ * 𝒟.ord p ω)).red ((ord p) a') ≤ (deepAt ω (Δ * 𝒟.ord p ω)).red (ker B ⊓ (ord p) a)
  onto_deep {p : Nat.Primes} {ι : Type} {s : Finset ι} {B : ι → Strip G} {a ξ Δ : ℝ} : Good p → Strip.Family s B → 0 ≤ a → a ≤ 1 →
    0 < Δ → (∀ i ∈ s, ξ ≤ (B i).lo ∧ (B i).hi ≤ ξ + log p.val ∧ a + (B i).h * log p.val ≤ 1) → ∀ᵐ ω ∂placesOver 𝒟 p,
    GaussianFoundations.exc ((deepAt ω (Δ * 𝒟.ord p ω)).red ((ord p) a))
      (s.inf fun i => (deepAt ω (Δ * 𝒟.ord p ω)).red (ker (B i) ⊓ (ord p) a)) = ∑ i ∈ s, (B i).mass
  place : ℕ × G → W.Place
  isPlace {v : ℕ × G} : Good v.1 → ∃ φ, toPolys.IsPlace v.1 (place v) φ ∧ (K.Split v.1 → φ = 1)
  curve_vanish {v : ℕ × G} {B : Strip G} : K.Split v.1 → B.Ok → B.σ = 1 → B.h * log v.1 ≤ 1 →
    (fibreAt (place v)).red ((curve v) (B.h * log v.1)) ≤ (fibreAt (place v)).red (ker B)
  generate (S : Finset ℕ) {f : ℝ → G → ℝ} : (∀ σ, Continuous (f · σ)) →
    (∀ p ω φ, Good p → p ∉ S → toPolys.IsPlace p ω φ → ∀ ξ σ, f (ξ + log p) (φ σ) = f ξ σ) → ∀ ξ σ, f ξ σ = f 0 1

def Tails {L : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (C : ℕ × G → GaussianFoundations.Flag L) (R η : ℝ) : Prop :=
  0 ≤ R ∧ (mass fun v => dist (C v) (clip (C v) (-R) R)) ≤ η

namespace Surface
variable (Q : Surface K)

def Agree (v : ℕ × G) (C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (σ : G) (η : ℝ) : Prop := ∀ s > 0,
  dist (GaussianFoundations.Flag.map (translateAverage C s σ) (fibreAt (Q.place v)).red) (GaussianFoundations.Flag.map (translateAverage C' s σ) (fibreAt (Q.place v)).red) ≤ η

structure Scaling : Prop where
  norm_translateAverage {S} {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {s : ℝ} (σ : G) : MarkedAt K.Split Q.Good S C →
    (∀ v, Neutral (C v)) → 0 < s → ‖translateAverage C s σ‖ = ‖av C‖
  pair_translateAverage {S} {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {s : ℝ} (σ : G) {z : GaussianFoundations.Flag (W.Sub Unit)} : MarkedAt K.Split Q.Good S C →
    (∀ v, Neutral (C v)) → 0 < s → Neutral z → GaussianFoundations.Flag.pair (translateAverage C s σ) z = GaussianFoundations.Flag.pair (av C) z
  cross {S p ω φ} {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {s : ℝ} (σ : G) : Q.Good p → Q.IsPlace p ω φ →
    MarkedAt K.Split Q.Good S C → (∀ v, Neutral (C v)) → p ∉ S → 0 < s →
    GaussianFoundations.Flag.map (translateAverage C (p * s) (φ σ)) (fibreAt ω).red = GaussianFoundations.Flag.map (translateAverage C s σ) (fibreAt ω).red
  depth : ∃ k : ℝ, ∀ {S} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {y : GaussianFoundations.Flag (W.Sub Unit)} {v : ℕ × G} {a R c η s : ℝ} (σ : G),
    MarkedAt K.Split Q.Good S C → MarkedAt K.Split Q.Good S C' → (∀ v, Neutral (C v)) → (∀ v, Neutral (C' v)) →
    Neutral y → 0 < a → (y ∈ Set.Icc (GaussianFoundations.Flag.const (-a)) (GaussianFoundations.Flag.const a)) → Tails C R a → Tails C' R a → Q.Good v.1 → v.1 ∉ S → 0 < s →
    1 + log v.1 + ∑ q ∈ S, log q + log (2 + R / a) ≤ c → (∀ σ, (K.Split v.1 → σ = 1) → Q.Agree v C C' σ η) →
    |J (v.1, v.2 * σ) (translateAverage C s σ) ((s : ℝ) • y) - J (v.1, v.2 * σ) (translateAverage C' s σ) ((s : ℝ) • y)| ≤
      k * s * a * (η + a * c / log v.1)

end Surface

structure Gated (φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)) (ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)) (fixed : Set (GaussianFoundations.Flag (W.Sub Unit))) (c : GaussianFoundations.Flag (W.Sub Unit))
    (L : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (E : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) : Prop where
  prod : IsProd φ ψ
  neutral (v) : Neutral (L v)
  len_eq (v) : GaussianFoundations.Flag.mean (L v) = 0
  neutral_c : Neutral c
  len_c : GaussianFoundations.Flag.mean c = 0
  graded (v) : (GaussianFoundations.Flag.map c φ + E v) = (GaussianFoundations.Flag.map c φ + GaussianFoundations.Flag.map (L v) ψ)
  gate (v) : ∃ g, IsEmb g ∧ GaussianFoundations.Flag.map (GaussianFoundations.Flag.map (L v) ψ) g = E v ∧ ∀ y ∈ insert c fixed, GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y φ) g = GaussianFoundations.Flag.map y φ

def Centre (c : GaussianFoundations.Flag (W.Sub Unit)) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) : Prop :=
  ∃ c', Neutral c' ∧ (c + c' : GaussianFoundations.Flag _) = 0 ∧ ∀ v, GaussianFoundations.Flag.pair (C v) c + GaussianFoundations.Flag.pair (C v) c' = 0

def Surface.Seesaw (Q : Surface K) : Prop := ∀ p, Q.Good p → ∃ (k : ℝ) (κ : ℕ), ∀
  {φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {φ₁ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {ψ₂ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {C₁ : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)}
  {L : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {M : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {E : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {c₀ : GaussianFoundations.Flag (W.Sub Unit)} {c₁ : GaussianFoundations.Flag (W.Sub Unit)} {z z' : GaussianFoundations.Flag (W.Sub Unit)} {S}
  {ε D c η R : ℝ}, MarkedAt K.Split Q.Good S (fun v => (C v, C' v, L v, M v, E v)) → p ∉ S →
  (∀ v, Neutral (C v)) → (∀ v, Neutral (C' v)) → (∀ v, GaussianFoundations.Flag.map (C₁ v) φ₁ = GaussianFoundations.Flag.map (C' v) φ) →
  Gated φ ψ (.range C ∪ .range C') c₀ L E → Gated φ₁ ψ₂ (.range C₁) c₁ M E → Centre c₀ C →
  0 < ε → ε ≤ 1 → 0 < η → c * η ≤ ε ^ κ * D → Tails C R η → Tails C' R η → 1 + ∑ q ∈ S, log q + log (2 + R / η) ≤ c →
  (∀ s ∈ Set.Icc (1 : ℝ) 2, ∃ h, IsEmb h ∧ GaussianFoundations.Flag.map (GaussianFoundations.Flag.map c₀ φ) h = GaussianFoundations.Flag.map c₀ φ ∧ (mass fun v =>
    dist (GaussianFoundations.Flag.map ((s : ℝ) • C v) φ + E v) (GaussianFoundations.Flag.map (GaussianFoundations.Flag.map ((s : ℝ) • C v) φ + GaussianFoundations.Flag.map (L v) ψ) h)) ≤ η) →
  (∀ σ, Q.Agree (p, 1) C C' σ η) →
  height z ≠ ∞ → GaussianFoundations.Flag.mean z = 0 → dist z (av L) ≤ D → dist z' (av L) ≤ ε * D → GaussianFoundations.Flag.shift z (-(D / ε)) ≤ z' → z' ≤ GaussianFoundations.Flag.shift z (D / ε) →
  GaussianFoundations.Flag.pair z (av L) - (loc E (GaussianFoundations.Flag.map z ψ) - (height z).toReal) ≤ ε * D ^ 2 →
  ‖av L‖ ^ 2 - k * ε * D ^ 2 ≤ ‖av M‖ ^ 2

end FiniteCoverTheory.DivisibilityMarkings.Av
