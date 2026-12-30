import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Homomorphisms
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.BoxLinearAlgebra

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter Carrier

structure Primes where
  G : Type
  [group : Group G]
  [fintype : Fintype G]
  Good : ℕ → Prop
  Split : ℕ → Prop
  prime {p} : Good p → p.Prime
  eventually_good : ∀ᶠ p : ℕ in atTop, p.Prime → Good p
  good_of_split {p} : Split p → Good p
  share : ∃ c : ℝ, 0 < c ∧ ∀ᶠ L in atTop, open Classical in c * (window L).card ≤ {p ∈ window L | Split p}.card

attribute [instance] Primes.group Primes.fintype

variable {I : Index} {X : Primes} {A B : Carrier I} {ι : Type}

structure Mark (A : Carrier I) where
  pole : I.P → A.Hom A
  form : I.P → A.Hom A
  modulus : I.P → I.Z
  up : I.K
  down : I.K
  up_nonneg : 0 ≤ up
  down_nonneg : 0 ≤ down
  internal_pole : Internal pole
  internal_form : Internal form
  internal_modulus : Internal modulus
  modulus_ne_zero (p) : modulus p ≠ 0
  pole_pole (p) (x : Point A) : pole p (pole p x) = pole p x
  form_pole (p) (x : Point A) : form p (pole p x) = 0

def Mark.Layer (m : Mark A) (p : I.P) (u : I.K) (x : Point A) : Prop :=
  (m.up < u → x = 0) ∧ (0 < u → m.pole p x = x) ∧ (-m.down < u → ∃ y, m.form p x = m.modulus p • y)

abbrev Mark.dvd (θ : I.K) : Mark (int I) := ⟨fun _ => 0, fun _ => .id _, (·.pow θ), 0, 1, le_rfl, zero_le_one, by fun_prop,
  by fun_prop, by fun_prop, by simp, by simp, by simp⟩

structure Marking (X : Primes) (ι : Type) (A : Carrier I) where
  primes : ι → PrimeSet I
  mark : ι → X.G → Mark A
  width : A.Widths
  disjoint {b b' p} : p ∈ primes b → p ∈ primes b' → b = b'
  good {b p} : p ∈ primes b → p.Has X.Good
  split (b) : (∀ p ∈ primes b, p.Has X.Split) ∨ ∀ γ, mark b γ = mark b 1
  few : (∀ b, (primes b).IsSparsePrimeSet) ∨ ∀ b γ,
    (mark b γ).up = 0 ∧ (mark b γ).form = (fun _ => .id A) ∧ ∃ θ, (mark b γ).modulus = (·.pow θ)

namespace Marking

def turn (M : Marking X ι A) (σ : X.G) : Marking X ι A :=
  { M with
    mark b γ := M.mark b (γ * σ⁻¹)
    split b := (M.split b).imp_right fun k _ => (k _).trans (k _).symm
    few := M.few.imp_right fun h _ _ => h _ _ }

def dvd (s : PrimeSet I) (good : ∀ p ∈ s, p.Has X.Good) (θ : I.K) : Marking X Unit (int I) where
  primes _ := s
  mark _ _ := .dvd θ
  width := 0
  disjoint _ _ := rfl
  good := good _
  split _ := .inr fun _ => rfl
  few := .inr fun _ _ => ⟨rfl, rfl, θ, rfl⟩

structure Maps (M : Marking X ι A) (M' : Marking X ι B) (f : A.Hom B) (a : I.K) : Prop where
  primes : M.primes = M'.primes
  pos : 0 < a
  layer {b γ p u x} : p ∈ M.primes b → (M.mark b γ).Layer p (a * u) x → (M'.mark b γ).Layer p u (f x)

structure Free (M : Marking X ι A) (p : I.P) (γ : Option X.G) : Prop where
  good : p.Has X.Good
  unmarked (b) : p ∉ M.primes b
  split : γ = none ∨ p.Has X.Split

def logConductor [Fintype ι] (M : Marking X ι A) (p : I.P) : I.K :=
  I.st fun i => Real.log (Real.log (I.U i) + Real.log (p.out i) + ∑ b, ∑ q ∈ (M.primes b).set i, Real.log q)

end Marking

structure Pretheory (I : Index) (X : Primes) where
  gen : Model I
  rk : gen.Rank
  loc : Model I
  marking₂ (p : I.P) (γ : Option X.G) (δ : I.K) : loc.Rank
  hat {A : Carrier I} : gen.Noise A → loc.Noise A
  O {A : Carrier I} (t : I.K) : AddSubgroup (loc.E A)
  fit {A : Carrier I} (m : Mark A) (p : I.P) (γ : X.G) (δ : I.K) : gen.Noise A → I.K
  Ht {A : Carrier I} : I.K → gen.Noise A → I.K → Prop
  piece {ι : Type} [Fintype ι] {A : Carrier I} (M : Marking X ι A) (t ξ u : I.K) : gen.Noise A
  h0 {ι : Type} [Fintype ι] {A : Carrier I} (M : Marking X ι A) (t u : I.K) : I.K
  lack {ι : Type} [Fintype ι] {A : Carrier I} (M : Marking X ι A) (p : I.P) (γ : Option X.G) (t u τ : I.K) (α : Point A) : I.K

def Pretheory.gain [Fintype ι] (T : Pretheory I X) (M : Marking X ι A) (ξ : I.K) (Y : T.gen.Noise A) : I.K :=
  ∑ b, (∑ γ, let m := M.mark b γ; let s := M.primes b
    ((m.up + m.down) * s.family.mean (T.fit m · γ (ξ + (m.up + m.down).log - s.logCard) Y) - m.down * T.rk.dim Y)) /
      Fintype.card X.G

def Pretheory.defect (T : Pretheory I X) (s : PrimeSet I) (δ : I.K) (f : A.Hom B) (Y : T.gen.Noise A)
    (Z : T.gen.Noise B) : I.K :=
  T.rk.dim (Y.map f ⊔ Z) - s.family.mean fun p => (T.marking₂ p none δ).dim ((T.hat Y).map f ⊔ T.hat Z)

structure Pretheory.Reduces (T : Pretheory I X) : Prop where
  rk_faithful {A : Carrier I} {Y Z : T.gen.Noise A} : T.rk.gap Y Z = 0 → Y ≤ Z
  reductionRank_faithful {A : Carrier I} {Y Z : T.loc.Noise A} : (∀ p γ δ, (T.marking₂ p γ δ).gap Y Z = 0) → Y ≤ Z
  internal_hat {A : Carrier I} : Internal (T.hat (A := A))
  internal_reductionRank {A : Carrier I} (γ) : Internal fun x : I.P × I.K × T.loc.Noise A => (T.marking₂ x.1 γ x.2.1).dim x.2.2
  hat_β (w) : T.hat (T.gen.β w) = T.loc.β w
  hat_map {A B : Carrier I} {f : A.Hom B} {Y : T.gen.Noise A} {Z} : Y.map f ≤ Z → (T.hat Y).map f ≤ T.hat Z
  reductionRank_hat {A : Carrier I} (p γ δ) (Y : T.gen.Noise A) : (T.marking₂ p γ δ).dim (T.hat Y) = T.rk.dim Y
  reductionRank_none {A : Carrier I} (p δ) (Y : T.loc.Noise A) :
    Fintype.card X.G * (T.marking₂ p none δ).dim Y = ∑ γ, (T.marking₂ p (some γ) δ).dim Y
  reductionRank_mono {A B : Carrier I} (p γ) (f : A.Hom B) (Y) : Monotone fun δ => (T.marking₂ p γ δ).dim ((T.hat Y).map f)
  O_anti {A : Carrier I} : Antitone (T.O (A := A))
  mem_O_zero {A : Carrier I} (x : T.loc.E A) : x ∈ T.O 0
  app_mem_O {A B : Carrier I} (f : A.Hom B) {t} {x : T.loc.E A} : x ∈ T.O t → f x ∈ T.O t
  exists_O {A : Carrier I} (Y : T.loc.Noise A) (t) : ∃ Z : T.loc.Noise A, ∀ x, x ∈ Z ↔ x ∈ Y ∧ x ∈ T.O t
  reductionRank_between_orders {A B : Carrier I} (p γ δ) {f : A.Hom B} {Y a b} {Z Z' : T.loc.Noise A} : 0 ≤ a → a < b → b ≤ 1 →
    (∀ x, x ∈ Z ↔ x ∈ T.hat Y ∧ x ∈ T.O a) → (∀ x, x ∈ Z' ↔ x ∈ Z ∧ f x ∈ T.O b) →
    (T.marking₂ p γ δ).dim Z - (T.marking₂ p γ δ).dim Z' = (b - a) * (T.marking₂ p γ (δ + (b - a).log)).dim ((T.hat Y).map f)
  meanRankEq {A : Carrier I} {m : Mark A} {p Y} (γ δ) {Z : T.loc.Noise A} :
    (∀ x, x ∈ Z ↔ x ∈ T.hat Y ∧ x - m.pole p x ∈ T.O (m.up / (m.up + m.down)) ∧ ∃ y, m.form p x = m.modulus p • y) →
    T.fit m p γ δ Y = (T.marking₂ p (some γ) δ).dim Z
  internalMeanRank {A : Carrier I} (m : Mark A) (γ) : Internal fun x : I.P × I.K × T.gen.Noise A => T.fit m x.1 γ x.2.1 x.2.2
  ht_nonneg {A : Carrier I} {Y : T.gen.Noise A} {ξ H} : T.Ht ξ Y H → 0 ≤ H
  ht_mono {A : Carrier I} {Y : T.gen.Noise A} {ξ ξ' H H'} : T.Ht ξ Y H → ξ ≤ ξ' → H ≤ H' → T.Ht ξ' Y H'
  ht_closed {A : Carrier I} {Y : T.gen.Noise A} {ξ H} : (∀ H' > H, T.Ht ξ Y H') → T.Ht ξ Y H
  ht_unit {A : Carrier I} {Y : T.gen.Noise A} {ξ H} {a : I.K} : 0 < a → (T.Ht (ξ + a.log) Y H ↔ T.Ht ξ Y (a * H))
  ht_bot {A : Carrier I} (ξ) : T.Ht ξ (⊥ : T.gen.Noise A) 0
  ht_β (ξ w) : T.Ht ξ (T.gen.β w) 0
  ht_pi {A : Carrier I} {n ξ H} {Y : I.N → T.gen.Noise A} : Internal Y →
    (T.Ht ξ (.pi n Y) H ↔ ∃ h : I.N → I.K, Internal h ∧ (∀ j < n, T.Ht ξ (Y j) (h j)) ∧ n.sum h ≤ H)
  ht_split {A B : Carrier I} (f : A.Hom B) {Y Z ξ H H' δ} {c : I.K} {s : PrimeSet I} : T.Ht ξ Y H → T.Ht ξ Z H' →
    (0 < c → ξ + c.log ≤ δ + s.logCard) →
    ∃ H₁ H₂, T.Ht ξ (Y.pull f Z) H₁ ∧ T.Ht ξ (Y.map f ⊔ Z) H₂ ∧ H₁ + H₂ + c * T.defect s δ f Y Z ≤ H + H'

structure Pretheory.HasPieces (T : Pretheory I X) (ι : Type) [Fintype ι] : Prop where
  gain_split {A B : Carrier I} {M : Marking X ι A} {M' : Marking X ι B} {f a Y Z ξ H H' δ} {c : I.K} {s : PrimeSet I} :
    M.Maps M' f a → T.Ht ξ Y H → T.Ht ξ Z H' → (0 < c → ξ + c.log ≤ δ + s.logCard ∧ ∀ p ∈ s, ∀ b, p ∉ M.primes b) →
    ∃ H₁ H₂, T.Ht ξ (Y.pull f Z) H₁ ∧ T.Ht ξ (Y.map f ⊔ Z) H₂ ∧
      T.gain M ξ Y + a * T.gain M' (ξ + a.log) Z + H₁ + H₂ + c * T.defect s δ f Y Z ≤
        T.gain M ξ (Y.pull f Z) + a * T.gain M' (ξ + a.log) (Y.map f ⊔ Z) + H + H'
  le_h0 {A : Carrier I} (M : Marking X ι A) {t Y ξ H} (u) : Y ≤ T.gen.box M.width t → T.Ht ξ Y H →
    T.gain M ξ Y - H + u * T.rk.dim Y ≤ T.h0 M t u
  piece_le {A : Carrier I} (M : Marking X ι A) (t ξ u) : T.piece M t ξ u ≤ T.gen.box M.width t
  ht_piece {A : Carrier I} (M : Marking X ι A) (t ξ u) :
    T.Ht ξ (T.piece M t ξ u) (T.gain M ξ (T.piece M t ξ u) + u * T.rk.dim (T.piece M t ξ u) - T.h0 M t u)
  internal_piece {A : Carrier I} {J} {M : I.Seq J → Marking X ι A} {t ξ u : I.Seq J → I.K} {m w} :
    (∀ j, (M j).mark = m ∧ (M j).width = w) → (∀ b, Internal fun j => (M j).primes b) → Exact t → Exact ξ → Exact u →
    IsPlot fun j => T.piece (M j) (t j) (ξ j) (u j)
  internal_h0 {A : Carrier I} {J} {M : I.Seq J → Marking X ι A} {t u : I.Seq J → I.K} {m w} :
    (∀ j, (M j).mark = m ∧ (M j).width = w) → (∀ b, Internal fun j => (M j).primes b) → Internal t → Internal u →
    IsPlot fun j => T.h0 (M j) (t j) (u j)
  h0_turn {A : Carrier I} (M : Marking X ι A) (σ t u) : T.h0 (M.turn σ) t u = T.h0 M t u
  rk_translate {A B : Carrier I} (M : Marking X ι A) (f : A.Hom B) (σ t ξ ξ') {u u'} : u < u' →
    T.rk.dim ((T.piece M t ξ u).pull f ⊥) ≤ T.rk.dim ((T.piece (M.turn σ) t ξ' u').pull f ⊥)

structure Pretheory.HasVectors (T : Pretheory I X) (C : ℕ) (ι : Type) [Fintype ι] : Prop where
  lack_nonneg {A : Carrier I} {M : Marking X ι A} {p γ} (t u τ α) : M.Free p γ → 0 ≤ T.lack M p γ t u τ α
  lack_zero {A : Carrier I} {M : Marking X ι A} {p γ} (t u τ) : M.Free p γ → T.lack M p γ t u τ 0 = 0
  lack_add {A : Carrier I} {M : Marking X ι A} {p γ} (t u τ α α') : M.Free p γ →
    T.lack M p γ t u τ (α + α') ≤ T.lack M p γ t u τ α + T.lack M p γ t u τ α'
  lack_smul {A : Carrier I} {M : Marking X ι A} {p γ τ τ'} {N : I.Z} (t u α) : M.Free p γ → τ' + N.size ≤ τ →
    T.lack M p γ t u τ α = 0 → T.lack M p γ t u τ' (N • α) = 0
  lack_widen {A : Carrier I} {M : Marking X ι A} {p γ t t' u u'} {N : I.Z} (τ α) : M.Free p γ → t + N.size ≤ t' → u < u' →
    T.lack M p γ t u τ α = 0 → T.lack M p γ t' u' τ (N • α) = 0
  internal_lack {A : Carrier I} {M : Marking X ι A} {p γ} (t u τ) : M.Free p γ → Internal (T.lack M p γ t u τ)
  lang {A B : Carrier I} {M : Marking X ι A} {p γ t u u' ξ₀ n} {g : B.Hom A} {Y : T.gen.Noise B} {w : B.Widths}
      (bad : ∀ i, Finset (B i)) : M.Free p γ → u < u' → Y ≤ T.gen.box w 0 →
    (∀ ξ ∈ Set.Icc ξ₀ (ξ₀ + p.log), ∀ σ, γ = none ∨ σ = 1 → Y.map g ≤ T.piece (M.turn σ) t ξ u) →
    I.IsTameRepresentative (fun i => Real.log (bad i).card / I.U i) n → n < T.rk.dim Y →
    ∃ α : Point B, (∀ᶠ i in I.𝒰, α.out i ∉ bad i ∧ ∀ j, |B.coord i (α.out i) j| ≤ Real.exp (w.out i j * I.U i)) ∧
      ∀ τ ≥ 0, T.lack M p γ (t + τ) u' τ (g α) = 0
  depth {A : Carrier I} {M : Marking X ι A} {p γ t u τ α σ ξ} {g ε : I.K} : M.Free p γ → T.lack M p γ t u τ α = 0 →
    0 ≤ τ → 0 < g → 0 < ε → (T.gen.β τ).map α.hom ≤ T.piece (M.turn σ) t ξ (u + g / ε) →
    (T.marking₂ p (γ.map (· * σ)) (ξ + (ε ^ 2 * g * p.log).log - M.logConductor p)).gap
      ((T.loc.β τ).map α.hom) (T.hat (T.piece (M.turn σ) t ξ (u + g))) ≤ C * ε * τ

def Pretheory.HasFans (T : Pretheory I X) (C : ℕ) : Prop := ∀ θ L w ξ, 0 < θ → I.logU ^ C ≤ L → 2 * θ * L ≤ w →
  ∃ F ≤ T.gen.β w, T.Ht (ξ + L) F 0 ∧ |w - T.rk.dim F - θ * L| ≤ θ * I.logU ^ C ∧ ∀ L' ≥ L, 2 * θ * L' ≤ w →
    (PrimeSet.window L').family.mean (fun p => (T.marking₂ p none ξ).gap (p.pow θ • T.loc.β (w - θ * p.log)) (T.hat F)) ≤
      θ * I.logU ^ C

structure Reductions (I : Index) (X : Primes) extends Pretheory I X, toPretheory.Reduces

structure Theory (I : Index) (X : Primes) extends Reductions I X where
  const : ℕ
  pieces {ι : Type} [Fintype ι] : toPretheory.HasPieces ι
  vectors {ι : Type} [Fintype ι] : toPretheory.HasVectors const ι
  fans : toPretheory.HasFans const

structure Arithmetic (X : Primes) where
  theory (I : Index) : Theory I X
  H0 : Finset ℕ → ℕ → ℝ → ℝ → ℝ
  is_H0 {I : Index} (s : PrimeSet I) (good) {k : I → ℕ} {W v : I → ℝ} {θ w u} : I.IsTameRepresentative (fun i => k i / I.U i) θ →
    I.IsTameRepresentative (fun i => W i / I.U i) w → I.IsTameRepresentative v u → 0 < w →
    I.IsTameRepresentative (fun i => H0 (s.set i) (k i) (W i) (v i) / I.U i) ((theory I).h0 (.dvd s good θ) w u)

end FiniteCoverTheory.DivisibilityMarkings
