import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Statement
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Partitions.FiniteSet
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.RingTheory.MvPowerSeries.Basic
import Gln.AbcConjecture.Foundations.HarderNarasimhan.Forms

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

def Mon (V : Type) (T : ℕ) : Type := {d : V →₀ ℕ // d.degree ≤ T}
instance (V : Type) [Finite V] (T : ℕ) : Fintype (Mon V T) := (Finsupp.finite_of_degree_le T).fintype
instance (V : Type) (T : ℕ) : DecidableEq (Mon V T) := Classical.decEq _
instance (V : Type) (T : ℕ) : Nonempty (Mon V T) := ⟨⟨0, by simp⟩⟩
instance (V : Type) [Finite V] (T : ℕ) : Group (Mon V T) :=
  haveI : NeZero (card (Mon V T)) := ⟨card_ne_zero⟩
  ((equivFin _).trans ((ZMod.finEquiv (card (Mon V T))).toEquiv.trans Multiplicative.ofAdd)).group
def evM {V S : Type} [CommRing S] (T : ℕ) (x : Mon V T → V → S) : Matrix (Mon V T) (Mon V T) S :=
  fun s e => e.1.prod fun v k => x s v ^ k
def ptM {V : Type} (S : Type) [CommRing S] {T : ℕ} (s : Mon V T) (v : V) : S := (s.1 v : S)

@[ext] structure Aff (R C S : Type) where
  a : Matrix R R S
  b : Matrix R C S
namespace Aff
variable {R C S S' : Type} [Fintype R] [DecidableEq R] [CommRing S] [CommRing S']
instance instMonoid : Monoid (Aff R C S) where
  mul h k := ⟨h.a * k.a, h.a * k.b + h.b⟩
  one := ⟨1, 0⟩
  mul_assoc h k l := Aff.ext (Matrix.mul_assoc _ _ _) (by
    change h.a * k.a * l.b + (h.a * k.b + h.b) = h.a * (k.a * l.b + k.b) + h.b
    rw [Matrix.mul_add, Matrix.mul_assoc, add_assoc])
  one_mul h := Aff.ext (Matrix.one_mul _) (by change 1 * h.b + 0 = h.b; simp)
  mul_one h := Aff.ext (Matrix.mul_one _) (by change h.a * 0 + h.b = h.b; simp)
@[simp] theorem mul_a (h k : Aff R C S) : (h * k).a = h.a * k.a := rfl
@[simp] theorem mul_b (h k : Aff R C S) : (h * k).b = h.a * k.b + h.b := rfl
@[simp] theorem one_a : (1 : Aff R C S).a = 1 := rfl
@[simp] theorem one_b : (1 : Aff R C S).b = 0 := rfl
def map (f : S →+* S') : Aff R C S →* Aff R C S' where
  toFun h := ⟨h.a.map f, h.b.map f⟩
  map_one' := Aff.ext (Matrix.map_one _ f.map_zero f.map_one) (Matrix.map_zero _ f.map_zero)
  map_mul' h k := Aff.ext Matrix.map_mul (by
    change (h.a * k.b + h.b).map f = h.a.map f * k.b.map f + h.b.map f
    rw [Matrix.map_add _ f.map_add, Matrix.map_mul])
def app [Fintype C] (h : Aff R C S) (x : R → S) (ξ : C → S) : R → S := h.a *ᵥ x + h.b *ᵥ ξ
def tr (b : Matrix R C S) : (Aff R C S)ˣ := ⟨⟨1, b⟩, ⟨1, -b⟩, Aff.ext (by simp) (by simp), Aff.ext (by simp) (by simp)⟩
def nil (a : Matrix R R S) (h : a * a = 0) : (Aff R C S)ˣ := ⟨⟨1 + a, 0⟩, ⟨1 - a, 0⟩,
  Aff.ext (by simp [Matrix.add_mul, Matrix.mul_sub, h]) (by simp), Aff.ext (by simp [Matrix.mul_add, Matrix.sub_mul, h]) (by simp)⟩
def sh {r r' : R} (h : r ≠ r') (c : S) : (Aff R C S)ˣ := nil (Matrix.single r r' c) (Matrix.single_mul_single_of_ne _ _ _ _ h.symm _)
def lin : Matrix R R S →* Aff R C S where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' _ _ := Aff.ext rfl (by simp)
def tau (C' : Type) (T : ℕ) (h : Aff R C S) : Matrix (Mon (R × (C ⊕ C')) T) (Mon (R × (C ⊕ C')) T) S := fun d e =>
  (e.1.prod fun v k => (∑ r, MvPolynomial.C (h.a v.1 r) * MvPolynomial.X (r, v.2) +
    MvPolynomial.C (Sum.elim (h.b v.1) 0 v.2)) ^ k : MvPolynomial _ S).coeff d.1
end Aff
def shift {V S : Type} [CommRing S] (T : ℕ) (b : V → S) : Matrix (Mon V T) (Mon V T) S := fun d e =>
  (e.1.prod fun v k => (MvPolynomial.X v + MvPolynomial.C (b v)) ^ k : MvPolynomial _ S).coeff d.1

open Aff in
structure TauProperties (R C C' : Type) [Fintype R] [DecidableEq R] [Fintype C] [Fintype C'] (T : ℕ) : Prop where
  one : ∀ S [CommRing S], tau C' T (1 : Aff R C S) = 1
  mul : ∀ {S} [CommRing S] (h k : Aff R C S), tau C' T (h * k) = tau C' T k * tau C' T h
  map : ∀ {S S'} [CommRing S] [CommRing S'] (f : S →+* S') (h : Aff R C S), tau C' T (Aff.map f h) = (tau C' T h).map f
  bd : ∀ (h : Aff R C ℂ) (m : ℝ), 1 ≤ m → (∀ r r', ‖h.a r r'‖ ≤ m) → (∀ r c, ‖h.b r c‖ ≤ m) → ∀ d e,
    ‖tau C' T h d e‖ ≤ ((card R + 1) * m) ^ T
  ev : ∀ {S} [CommRing S] (h : Aff R C S) (x : Mon (R × (C ⊕ C')) T → R × (C ⊕ C') → S), evM T x * tau C' T h =
    evM T fun s v => ∑ r, h.a v.1 r * x s (r, v.2) + Sum.elim (h.b v.1) 0 v.2
  jet : ∀ (n : ℕ) (a : Fin n → Matrix R R ℤ), (∀ i k, a i * a k = 0) → (∀ i r r', |a i r r'| ≤ 1) →
    ∃ X : (Fin n →₀ ℕ) → Matrix (Mon (R × (C ⊕ C')) T) (Mon (R × (C ⊕ C')) T) ℤ, X 0 = 1 ∧ (∀ d e, X (d + e) = X d * X e) ∧
      (∀ d, T < d.degree → X d = 0) ∧ (∀ d s s', |X d s s'| ≤ ((n * card R + 1) * (T + 1) : ℕ) ^ T) ∧
      ∀ α : Fin n → ℂ, tau C' T (lin (1 + ∑ i, α i • intCastMatrix₂ ℂ (a i)) : Aff R C ℂ) =
        ∑ d : Mon (Fin n) T, (∏ i, α i ^ d.1 i / ((d.1 i).factorial : ℂ)) • intCastMatrix₂ ℂ (X d.1)
structure ShiftProperties (V : Type) [Fintype V] (T : ℕ) : Prop where
  card_le : card (Mon V T) ≤ (T + 1) ^ card V ∧ (T + 1) ^ card V ≤ (card V).factorial * card (Mon V T)
  add : ∀ {S} [CommRing S] (b b' : V → S), shift T (b + b') = shift T b * shift T b' ∧ shift T (0 : V → S) = 1
  map : ∀ {S S'} [CommRing S] [CommRing S'] (f : S →+* S') (b : V → S), shift T (f ∘ b) = (shift T b).map f
  bd : ∀ (b : V → ℤ) (m : ℕ), (∀ v, |b v| ≤ m) → ∀ d e, |shift T b d e| ≤ (m + 1) ^ T
  ev : ∀ {S} [CommRing S] (b : V → S) x, evM T x * shift T b = evM T fun s => x s + b
  unit : ∀ F [Field F], (∀ k : ℕ, 0 < k → k ≤ T → (k : F) ≠ 0) → IsUnit (evM T (ptM (V := V) F))
def MonomialMatrixTauStatement : Prop := (∀ (R C C' : Type) [Fintype R] [DecidableEq R] [Fintype C] [Fintype C'] T, TauProperties R C C' T) ∧
  ∀ V [Fintype V] T, ShiftProperties V T

open Classical in
def IsNearUniform {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (ε : ℝ) (f : Ω → Γ) : Prop :=
  ∑ a, |((Finset.univ.filter fun ω => f ω = a).card : ℝ) / card Ω - 1 / card Γ| ≤ ε

structure UniformizingLabelling (Ω : Type) (w : ℕ) where
  I : Finset Name
  e : Wd I ≃ Ω × Fin w.factorial
  π : Equiv.Perm Ω →* GG Name
  hπ : ∀ g ω, e (rs I ((π g).1 ω)) = Prod.map g id (e (rs I ω))
def UniformizingLabelling.par {Ω : Type} {w : ℕ} (ν : UniformizingLabelling Ω w) (Y : Setoid Ω) : LeveledPartitionParty Name := LeveledPartitionParty.F (vr ν.e (Setoid.comap Prod.fst Y))

open Classical in
structure NameLaws {Ω : Type} [Fintype Ω] {w : ℕ} (ν : UniformizingLabelling Ω w) {F : Type} [Field F] (W : LeveledPartitionPartyModel F) : Prop where
  plus : ∀ Y, (ν.par Y).Plus
  mv : ∀ (g : Equiv.Perm Ω) Y, W.mv (ν.π g) (W.F (ν.par Y)) = W.F (ν.par (Setoid.comap g.symm Y))
  top : W.F (ν.par ⊤) = 0
  law : ∀ Y a, FiniteLengthSystem.lg ((W.F (ν.par Y)).step a) =
    (ProbabilityTheory.gaussianReal 0 1).real {z | a ≤ nrm (W.F (ν.par Y)) * z}
  ip_le : ∀ Y Y', Y ≤ Y' → ip (W.F (ν.par Y)) (W.F (ν.par Y')) = nrm (W.F (ν.par Y')) ^ 2
  det : ∀ m Y Y', Det m Y Y' → Det m Y' Y → dist (W.F (ν.par Y)) (W.F (ν.par Y')) ≤ 2 * √(Real.log m)
  flat : ∀ {ι : Type} [Fintype ι] {Γ : ι → Type} [∀ i, Fintype (Γ i)] [∀ i, Nonempty (Γ i)] (Y : ∀ i, Ω → Γ i) (ε : ℝ),
    card (∀ i, Γ i) ≤ w → IsNearUniform ε (fun ω i => Y i ω) → ∃ Ψ : (ι → ℝ≥0) → W.M.F, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧
      (∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a) ∧
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ i, Real.log (card (Γ i)) * ((a i : ℝ) - b i) ^ 2) ∧
      (∀ i, ∃ x : LeveledPartitionParty Name, x.Plus ∧ Ψ (Pi.single i 1) = W.F x) ∧
      ∀ J : Set ι, dist (Ψ (J.indicator 1)) (W.F (ν.par (Setoid.ker fun ω (i : J) => Y i ω))) ≤
        2 * √(ε * Real.log (card (∀ i, Γ i)) + 1)
def MonomialMatrixLimitStatement : Prop := (∀ Ω [Fintype Ω] [Nonempty Ω] w, Nonempty (UniformizingLabelling Ω w)) ∧
  (∀ Ω [Fintype Ω] w (ν : UniformizingLabelling Ω w) F [Field F] (W : LeveledPartitionPartyModel F), NameLaws ν W) ∧
  ∀ (C ε : ℝ), 0 < ε → ∃ a : ℝ≥0, ∀ F [Field F] (W : LeveledPartitionPartyModel F) (x : LeveledPartitionParty Name) (c : ℝ≥0), x.Plus →
    nrm (c • W.F x) ≤ C → dist (c • W.F x) ((c • W.F x).clip a) ≤ ε

def CurveProperty : Prop := ∀ η > 0, ∃ ε > 0, ∃ p₀ : ℕ, ∀ (P : Nat.Primes) [NeZero P.1] (W : LeveledPartitionPartyModel (Kbar P)) (Ω : Type)
  [Fintype Ω] (w : ℕ) (ν : UniformizingLabelling Ω w) (E E' : Ω → ZMod P) (m : ℕ) (a : ℝ), p₀ ≤ P.1 → P.1 ^ 2 ≤ w →
  IsNearUniform ε (fun ω => (E ω, E' ω)) → (P.1 : ℝ) ^ (1 - ε) ≤ m → ∃ (Γ : W.M.Sub (Fin m)) (Bad : Finset (ZMod P)),
    (Bad.card : ℝ) ≤ η * m ∧ (∀ s : ZMod P, m * (FiniteLengthSystem.lg ((W.F (ν.par (Setoid.ker (E + s • E')))).step a) - η) ≤ FiniteLengthSystem.lg Γ) ∧
    ∀ s ∉ Bad, ValLat.rel (Γ.map (fun (_ : Unit) (i : Fin m) => ((s.val : Kbar P)) ^ (i : ℕ)) : W.M.Sub Unit)
      ((W.F (ν.par (Setoid.ker (E + s • E')))).step a) ≤ η

def GridCoordinateInvariance : Prop := ∀ (b : ℕ) (η : ℝ), 0 < η → ∃ ε > 0, ∃ p₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : Nat.Primes)
  [NeZero P.1] (W : LeveledPartitionPartyModel (Kbar P)) (Ω : Type) [Fintype Ω] (w : ℕ) (ν : UniformizingLabelling Ω w) (E₀ : Ω → ZMod P)
  (E : V → Ω → ZMod P) (T : ℕ) (a : ℝ) (V₁ : Set V) (c : (V → ZMod P) → V → ZMod P), card V ≤ b → p₀ ≤ P.1 → P.1 ^ 2 ≤ w →
  (P.1 : ℝ) ^ (1 - ε) ≤ T → T < P.1 → (∀ x : V → ZMod P, IsNearUniform ε (E₀ + ∑ v, x v • E v)) →
  (∀ v, E v = 0 ∨ ∀ x : V → ZMod P, IsNearUniform ε fun ω => ((E₀ + ∑ v, x v • E v) ω, E v ω)) →
  (∀ x, ∀ v ∉ V₁, c x v = 0) → (∀ x x', (∀ v ∉ V₁, x v = x' v) → c x = c x') →
  let J : (Mon V T → V → ZMod P) → W.M.Sub (Mon V T) := fun x =>
    (HarderNarasimhan.directSumSub fun s => (W.F (ν.par (Setoid.ker (E₀ + ∑ v, x s v • E v)))).step a).comap
      (evM T fun s v => ((x s v).val : Kbar P))
  ValLat.d1 (J (ptM _)) (J fun s => ptM _ s + c (ptM _ s)) ≤ η * card (Mon V T)

section
variable {𝕀 : Type} (𝓕 : Filter 𝕀) {W : 𝕀 → Type} [∀ i, Fintype (W i)] (Lg : 𝕀 → ℝ)
def HasFewClasses (Y : ∀ i, Setoid (W i)) : Prop := ∃ C : ℝ, ∀ᶠ i in 𝓕, ∃ m : ℕ, Real.log m ≤ C * Lg i ∧ Det m ⊤ (Y i)
open Classical in
structure PtSys {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] (pt : (∀ i, Setoid (W i)) → Y) : Prop where
  det : ∀ y y' (m : 𝕀 → ℕ), HasFewClasses 𝓕 Lg y → Tendsto (fun i => Real.log (m i) / Lg i) 𝓕 (𝓝 0) →
    (∀ᶠ i in 𝓕, Det (m i) (y i) (y' i) ∧ Det (m i) (y' i) (y i)) → pt y = pt y'
  ip_le : ∀ y {Γ : 𝕀 → Type} [∀ i, Fintype (Γ i)] (f : ∀ i, W i → Γ i) (c : ℝ), HasFewClasses 𝓕 Lg y →
    (∀ ε > 0, ∀ᶠ i in 𝓕, IsNearUniform ε (f i)) → Tendsto (fun i => Real.log (card (Γ i)) / Lg i) 𝓕 (𝓝 c) →
    (∀ᶠ i in 𝓕, y i ≤ Setoid.ker (f i)) → ip (pt y) (pt fun i => Setoid.ker (f i)) = c
  flat : ∀ {ι : Type} [Fintype ι] {Γ : ι → 𝕀 → Type} [∀ k i, Fintype (Γ k i)] (f : ∀ k i, W i → Γ k i) (c : ι → ℝ),
    (∀ ε > 0, ∀ᶠ i in 𝓕, IsNearUniform ε fun ω k => f k i ω) →
    (∀ k, Tendsto (fun i => Real.log (card (Γ k i)) / Lg i) 𝓕 (𝓝 (c k))) →
    ∃ Ψ : (ι → ℝ≥0) → Y, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧ (∀ (t : ℝ≥0) a, Ψ (t • a) = t • Ψ a) ∧
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ k, c k * ((a k : ℝ) - b k) ^ 2) ∧
      ∀ J : Set ι, Ψ (J.indicator 1) = pt fun i => Setoid.ker fun ω (k : J) => f k i ω
end

end HeightLimitLattices
