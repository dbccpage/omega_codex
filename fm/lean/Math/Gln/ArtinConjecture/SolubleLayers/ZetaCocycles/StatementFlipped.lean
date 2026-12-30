import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryField
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Hodge

noncomputable section

namespace ArtinSoluble.Z

open Filter Topology Ultra

variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L₁ : LimitField p} {A : Type} [CommRing A]

structure Coeffs (B : Base p) where
  C : Type
  [field : NormedField C]
  [algebra : NormedAlgebra (PadicAlgCl p) C]
  bd : P.Boundary p C
  emb : C →+* Ultra ℂ_[p]
  norm_emb : ∀ c, ‖emb c‖ = ‖c‖
  emb_alg : ∀ a : PadicAlgCl p, emb (algebraMap _ C a) = algebraMap ℂ_[p] _ (a : ℂ_[p])
  range_j : ∀ z, (∃ a, emb (bd.j a) = z) ↔ ∃ c : ℕ → WittSubring p, HasLim (fun m => (c m : ℂ_[p])) z
  zeta : ∀ n, (bd.ζ n : ℂ_[p]) = B.ι (Complex.exp (2 * Real.pi * Complex.I / p ^ n))

attribute [instance] Coeffs.field Coeffs.algebra

abbrev Twist (L : LimitField p) : Type := L.toSubgroup →ₜ* (PadicAlgCl p)ˣ

abbrev Coords (L : LimitField p) (σ : Type) : Type := L.toSubgroup →ₜ* Multiplicative (σ → ℤ_[p])

def binom {σ : Type} (t : Coords L σ) (n : σ →₀ ℕ) (g : L.toSubgroup) : PadicAlgCl p :=
  algebraMap ℚ_[p] _ ((n.prod fun i k => Ring.choose ((t g).toAdd i) k : ℤ_[p]) : ℚ_[p])

def Base.loc (B : Base p) (g : GQ) (s : PadicHodge.Γ p) : GQ := Classical.epsilon fun h : GQ =>
  ∀ (x : Qb) (y : PadicAlgCl p), (y : ℂ_[p]) = B.ι (Qb.toC (g x)) → ((s y : PadicAlgCl p) : ℂ_[p]) = B.ι (Qb.toC (g (h x)))

open Classical in
def Base.wt (B : Base p) (χ : Twist L) (g : GQ) : PadicAlgCl p :=
  P.wt (fun s => if h : ofAbsGaloisRat p (B.loc g s) ∈ L then χ ⟨_, h⟩ else 1) 1

namespace Flip

variable (F : Flip B)

def mix : Set (Place p) := {w | ∃ v ∈ F.mixed, ∃ g, toAbsoluteGalois p g = 1 ∧ w = g • Place.ofQ p v}

structure InComp (k : GQ → Finset ℤ) (τ : GQ) (S : Set (Place p)) (a : GQ → ℤ) (χ : Twist L) : Prop where
  induces : F.Induces τ
  unr : UnrOut S χ
  X1 : ∀ g ∈ F.embeddingsOver₂ τ, B.wt χ g = a g ∧ ∀ i ∈ k g, i + a g ≤ 0
  X1' : ∀ g ∈ F.embeddingsOver₂ (Qb.conj * τ), B.wt χ g = a g ∧ ∀ i ∈ k g, 1 ≤ i + a g
  X2 : ∃ (M : OpenSubgroup GQ) (c : PadicAlgCl p), M ≤ F.k ∧ (∀ g ∈ L, toAbsoluteGalois p g ∈ M) ∧
    (∀ g : GQ, Qb.conj⁻¹ * (g * Qb.conj * g⁻¹) ∈ M) ∧
    ∀ g, F.Induces g → (∀ h ∈ M, B.wt χ (g * h) = B.wt χ g) ∧ B.wt χ g + B.wt χ (Qb.conj * g) = c

def MemTwistComponent (k : GQ → Finset ℤ) (τ : GQ) (S : Set (Place p)) (χ : Twist L) : Prop := ∃ a, F.InComp k τ S a χ

def OfType (n : ℕ) (τ : GQ) : Prop := ∃ φ, F.v.IsFrob φ ∧ F.τ₀ * φ⁻¹ ^ n ∈ F.embeddingsOver₂ τ

def IsCrit (τ : GQ) (π : ℕ → Form) (S' : ℕ → Set QPlace) (χ : Twist L) (π' : ℕ → Form) : Prop :=
  ∃ (χ' : ℕ → GQ → ℂ_[p]) (χ₀ : GQ → ℂ_[p]) (n : ℕ), 0 < n ∧
    IsFnSeq (fun g => algebraMap ℂ_[p] _ ((χ g : PadicAlgCl p) : ℂ_[p])) χ' ∧
    ∀ᶠ m in NatHyperfilter, IsChar (π m).G (S' m) (χ' m) ∧ (∀ g ∈ (π m).G, χ' m g ^ n = χ₀ g) ∧
      (π m).IsTwist B.ι (χ' m) (π' m) ∧ (π' m).Critical (F.type τ)

structure IsEll (S : Set (Place p)) (ℓ : L.toSubgroup →ₜ* Multiplicative ℚ_[p]) : Prop where
  unr : UnrOut S ℓ
  eq : ∀ v ∈ F.mixed, ∀ g : L.toSubgroup, ↑g ∈ (Place.ofQ p v).I →
    (v ∈ B.P false → (ℓ g).toAdd = P.padicLogarithm ((eps p g : ℤ_[p]) : ℚ_[p])) ∧
    (v ∈ B.P true → (ℓ g).toAdd = -P.padicLogarithm ((eps p g : ℤ_[p]) : ℚ_[p]))

end Flip

def Coeffs.theta (𝒞 : Coeffs B) (ℓ : L.toSubgroup →ₜ* Multiplicative ℚ_[p]) (n : ℕ) : Twist L :=
  𝒞.bd.e.comp <| ContinuousMonoidHom.comp
    { toFun := fun a : Multiplicative ℚ_[p] => .ofAdd (a.toAdd / (p : ℚ_[p]) ^ n)
      map_one' := by simp
      map_mul' := by simp [add_div]
      continuous_toFun := continuous_ofAdd.comp (continuous_toAdd.div_const _) } ℓ

def OnTorus {Y : Type} [TopologicalSpace Y] (S : Set (Place p)) (f : L.toSubgroup → Y) : Prop :=
  Continuous f ∧ ∀ g h, IsOfFinOrder (toCl L.toSubgroup S h) → f (g * h) = f g

namespace Family

variable (X : Family B L A) (𝒞 : Coeffs B)

def IsConst (b : A) (c : 𝒞.C) : Prop := ∀ x ∈ X.pts, x b = 𝒞.emb c

structure IsLin {J : Type} [NormedAddCommGroup J] [NormedSpace 𝒞.C J] (y : A → J) : Prop where
  finite : Module.Finite 𝒞.C J
  add : ∀ a b, y (a + b) = y a + y b
  smul : ∀ a b c, X.IsConst 𝒞 b c → y (b * a) = c • y a
  cont : ∀ r > 0, ∃ n : ℕ, ∀ a ∈ @IsLocalRing.maximalIdeal A _ X.isLocalRing ^ n, ‖y a‖ ≤ r

structure Flippable (F : Flip B) (k : GQ → Finset ℤ) : Prop where
  fixed : IsFixedField L.toSubgroup
  le_k : ∀ g ∈ L, toAbsoluteGalois p g ∈ F.k
  wt : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, (X.π x m).wt = k
  unr : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, ∀ v ∈ F.mixed, (X.π x m).Unr v
  algebraic : ∀ x ∈ X.pts, ∃ y : A →+* 𝒞.C, x = 𝒞.emb.comp y ∧ ∀ a, IsAlgebraic 𝒞.bd.j.range (y a)
  stable : ∀ x ∈ X.pts, ∀ y : A →+* 𝒞.C, X.IsLin 𝒞 y → RingHom.ker y = RingHom.ker x → 𝒞.emb.comp y ∈ X.pts

def OnOpen {A₁ : Type} [CommRing A₁] (X₁ : Family B L₁ A₁) (j : A₁ →+* A) (r : Form → Form → Prop) : Prop :=
  ∃ d ∈ nonZeroDivisors A, ∀ x ∈ X.pts, x d ≠ 0 → x.comp j ∈ X₁.pts ∧ ∀ᶠ m in NatHyperfilter, r (X.π x m) (X₁.π (x.comp j) m)

end Family

structure Flipped (X : Family B L A) (𝒞 : Coeffs B) (F : Flip B) (k : GQ → Finset ℤ) where
  flippable : X.Flippable 𝒞 F k
  e : ℕ → A
  e_null : ∀ n : ℕ, ∀ᶠ i in atTop, e i ∈ @IsLocalRing.maximalIdeal A _ X.isLocalRing ^ n
  θ : ℕ → GQ → Set (Place p) → (L.toSubgroup → PadicAlgCl p) →ₗ[PadicAlgCl p] 𝒞.C
  hol : ∀ τ S, IsLevel L S → X.S₀ ⊆ S → ∀ (σ : Type) [Fintype σ] (γ : Coords L σ) (χ : Twist L) a,
    UnrOut S γ → ∀ r : ℝ, 0 < r → r < 1 → ∃ M : ℝ, ∀ i (f : Cl L.toSubgroup (S \ F.mix) → PadicAlgCl p),
    Continuous f → (∀ g, ‖f g‖ ≤ 1) → ∃ s : MvPowerSeries σ 𝒞.C, P.ConvOn r s ∧
      (∀ n, ‖s.coeff n‖ * r ^ n.degree ≤ M) ∧
      ∀ ξ : P.Chars p σ, F.InComp k τ S a (χ * ξ.comp γ) → (∀ j, ‖P.coord ξ j‖ ≤ r) →
        θ i τ S (fun g => (χ * ξ.comp γ) g * f (toCl _ _ g)) = P.ev s ξ
  interp : ∀ τ S, F.Induces τ → IsLevel L S → X.S₀ ⊆ S → ∀ x ∈ X.pts, ∀ S' (χ : Twist L) π', IsSetSeq S S' →
    F.IsCrit τ (X.π x) S' χ π' → F.MemTwistComponent k τ S χ ∧
      HasLim (fun m => F.Val τ (π' m) (S' m)) (∑' i, 𝒞.emb (θ i τ S fun g => χ g) * x (e i))

namespace Flipped

variable {X : Family B L A} {𝒞 : Coeffs B} {F : Flip B} {k : GQ → Finset ℤ} (Θ : Flipped X 𝒞 F k)
  {J σ : Type} [NormedAddCommGroup J] [NormedSpace 𝒞.C J]

def val (y : A → J) (τ : GQ) (S : Set (Place p)) (χ : Twist L) (f : L.toSubgroup → PadicAlgCl p) : J :=
  ∑' i, Θ.θ i τ S (fun g => χ g * f g) • y (Θ.e i)

def series (y : A → J) (τ : GQ) (S : Set (Place p)) (χ : Twist L) (t : Coords L σ) : MvPowerSeries σ J :=
  fun n => Θ.val y τ S χ (binom t n)

def IsCoeff (F : Flip B) (S : Set (Place p)) (f : L.toSubgroup → PadicAlgCl p) : Prop :=
  OnTorus S f ∧ (∀ w ∈ F.mix, ∀ g h : L.toSubgroup, ↑h ∈ w.I → f (g * h) = f g) ∧
    ∀ g, ∃ a : ℤ_[p], f g = algebraMap ℚ_[p] _ a

structure Boundary where
  θ : ℕ → (L.toSubgroup →ₜ* Multiplicative ℚ_[p]) → Set (Place p) →
    (L.toSubgroup → PadicAlgCl p) →ₗ[PadicAlgCl p] 𝒞.bd.F
  bound : ∀ S ℓ, IsLevel L S → X.S₀ ⊆ S → F.IsEll S ℓ → ∀ i f, OnTorus S f →
    (∀ r : ℝ, (∀ g, ‖f g‖ ≤ r) → ‖θ i ℓ S f‖ ≤ r) ∧
    ((∀ g, ∃ a : ℤ_[p], f g = algebraMap ℚ_[p] _ a) → θ i ℓ S f ∈ 𝒞.bd.O {c | ∃ b, X.IsConst 𝒞 b c})
  z : ℕ → Aˣ
  b : ℕ → L.toSubgroup
  const : Twist L → ℕ → 𝒞.Cˣ
  start : Twist L → ℕ
  const_eq : ∀ χ χ' : Twist L, (∀ w ∈ F.mix, ∀ g : L.toSubgroup, ↑g ∈ w.I → χ g = χ' g) →
    const χ = const χ' ∧ start χ = start χ'
  bounded_overconvergent : ∀ S ℓ, IsLevel L S → X.S₀ ⊆ S → F.IsEll S ℓ → ∀ τ (χ : Twist L), F.MemTwistComponent k τ S χ → OnTorus S χ →
    𝒞.bd.Bounded (start χ) {a | ∃ i f, IsCoeff F S f ∧ a = θ i ℓ S fun g => χ g * f g}
  value : ∀ S ℓ, IsLevel L S → X.S₀ ⊆ S → F.IsEll S ℓ → ∀ τ (χ : Twist L), F.MemTwistComponent k τ S χ → OnTorus S χ →
    ∀ n ≥ start χ, F.OfType n τ → ∀ f, IsCoeff F S f → ∀ y : A → 𝒞.C, X.IsLin 𝒞 y →
      ∑' i, 𝒞.bd.ι n (θ i ℓ S fun g => χ g * f g) * y (Θ.e i) =
        const χ n * ((𝒞.theta ℓ n * χ) (b n) : PadicAlgCl p) •
          Θ.val (fun a => y (z n * a)) τ S (𝒞.theta ℓ n * χ) fun g => f (b n * g)
  norm : ∀ S ℓ, IsLevel L S → X.S₀ ⊆ S → F.IsEll S ℓ → ∀ w ∉ S, ∀ φ : L.toSubgroup, w.IsFrob L φ →
    ∃ t, 𝒞.bd.Takes atTop t (fun n => algebraMap (PadicAlgCl p) _ (𝒞.theta ℓ n φ)) ∧
      ∀ f, OnTorus S f → ∀ y : A → 𝒞.C, X.IsLin 𝒞 y → ∑' i, y (Θ.e i) • θ i ℓ (S ∪ w.prime L) f =
        ∑ j ∈ Finset.range (X.N + 1), t ^ j * ∑' i, y ((X.H w).coeff j * Θ.e i) • θ i ℓ S fun g => f (φ ^ j * g)

end Flipped

def Family.HasFlipped (X : Family B L A) (𝒞 : Coeffs B) (F : Flip B) (k : GQ → Finset ℤ) : Prop :=
  ∃ Θ : Flipped X 𝒞 F k, Nonempty Θ.Boundary

structure FlippedJetIdentities (𝒞 : Coeffs B) (F : Flip B) : Prop where
  one : ∀ (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A) k x (E : IntermediateField ℚ_[p] ℂ_[p]),
    FiniteDimensional ℚ_[p] E → X.Flippable 𝒞 F k → X.pts = {x} →
    (∀ᶠ m in NatHyperfilter, ∀ᶠ v in almostAll, ∀ i, ((X.π x m).H B.ι v).coeff i ∈ E) →
    (∀ z, z ∈ x.range ↔ ∃ c, HasLim c z ∧ ∀ m, c m ∈ WittSubring p ⊔ Subring.closure {a | a ∈ E ∧ ‖a‖ ≤ 1}) →
    X.HasFlipped 𝒞 F k
  unique : ∀ (L : LimitField p) (A A' : Type) [CommRing A] [CommRing A'] (X : Family B L A) (X' : Family B L A') k
    (Θ : Flipped X 𝒞 F k) (Θ' : Flipped X' 𝒞 F k) (y : A →+* 𝒞.C) (y' : A' →+* 𝒞.C),
    𝒞.emb.comp y ∈ X.pts → 𝒞.emb.comp y' ∈ X'.pts →
    (∀ᶠ m in NatHyperfilter, (X.π (𝒞.emb.comp y) m).IsConj 1 (X'.π (𝒞.emb.comp y') m)) →
    ∀ τ S χ, IsLevel L S → X.S₀ ⊆ S → X'.S₀ ⊆ S → F.MemTwistComponent k τ S χ →
    ∀ f : Cl L.toSubgroup (S \ F.mix) → PadicAlgCl p, Continuous f →
      Θ.val y τ S χ (f ∘ toCl _ _) = Θ'.val y' τ S χ (f ∘ toCl _ _)
  norm : ∀ (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A) k (Θ : Flipped X 𝒞 F k) τ S χ,
    IsLevel L S → X.S₀ ⊆ S → F.MemTwistComponent k τ S χ → ∀ w ∉ S, ∀ φ : L.toSubgroup, w.IsFrob L φ →
    ∀ f : Cl L.toSubgroup (S \ F.mix) → PadicAlgCl p, Continuous f → ∀ y : A → 𝒞.C, X.IsLin 𝒞 y →
      Θ.val y τ (S ∪ w.prime L) χ (f ∘ toCl _ _) = ∑ j ∈ Finset.range (X.N + 1), (χ φ : PadicAlgCl p) ^ j •
        Θ.val (fun a => y ((X.H w).coeff j * a)) τ S χ fun g => f (toCl _ _ (φ ^ j * g))
  artin : ∀ (L L₁ : LimitField p) (ι : L₁.toSubgroup →ₜ* L.toSubgroup), (∀ g, (ι g : 𝔾 p) = g) →
    ∀ (A A₁ : Type) [CommRing A] [CommRing A₁] (X : Family B L A) (X₁ : Family B L₁ A₁) k (Θ : Flipped X 𝒞 F k)
    (Θ₁ : Flipped X₁ 𝒞 F k) (j : A₁ →+* A), X.OnOpen X₁ j Form.IsBC →
    ∀ (I : Type) [Fintype I] (α : I → Twist L), Fintype.card I = L₁.toSubgroup.relIndex L → (∀ i g, α i (ι g) = 1) →
    Function.Injective α → ∃ u : 𝒞.C, u ^ 4 = 1 ∧ (Odd (Fintype.card I) → u = 1) ∧
    ∀ τ S χ, IsLevel L S → X.S₀ ⊆ S → X₁.S₀ ⊆ S → UnramOutside L L₁ S ∨ (Fintype.card I).Prime → F.MemTwistComponent k τ S χ →
    ∀ (σ : Type) [Fintype σ] (t : Coords L σ), UnrOut (S \ F.mix) t →
    ∀ (J : Type) [NormedCommRing J] [NormedAlgebra 𝒞.C J] (y : A →+* J), X.IsLin 𝒞 y →
      Θ₁.series (y.comp j) τ S (χ.comp ι) (t.comp ι) =
        u • ∏ i, Θ.series y τ (S ∪ {w | ∃ g : L.toSubgroup, ↑g ∈ w.I ∧ α i g ≠ 1}) (χ * α i) t
  invariant : ∀ (L L₁ : LimitField p) (a : 𝔾 p) (ι : L₁.toSubgroup →ₜ* L₁.toSubgroup), toAbsoluteGalois p a ∈ F.k →
    (∀ g, (ι g : 𝔾 p) = a * g * a⁻¹) →
    ∀ (A A₁ : Type) [CommRing A] [CommRing A₁] (X : Family B L A) (X₁ : Family B L₁ A₁) k (Θ₁ : Flipped X₁ 𝒞 F k)
    (j : A₁ →+* A), X.Flippable 𝒞 F k → X.OnOpen X₁ j (fun _ π => π.IsConj (toAbsoluteGalois p a) π) →
    ∀ τ S χ, IsLevel L₁ S → X₁.S₀ ⊆ S → (∀ w, a • w ∈ S ↔ w ∈ S) → F.MemTwistComponent k τ S χ →
    ∀ f : Cl L₁.toSubgroup (S \ F.mix) → PadicAlgCl p, Continuous f → ∀ y : A → 𝒞.C, X.IsLin 𝒞 y →
      Θ₁.val (y ∘ j) τ S (χ.comp ι) (f ∘ toCl _ _ ∘ ι) = Θ₁.val (y ∘ j) τ S χ (f ∘ toCl _ _)
  val_ind : ∀ G G₁ : Subgroup GQ, G ≤ F.k → ∃ u : ℂ_[p], u ^ 4 = 1 ∧ ∀ τ (π π₁ : Form) S, F.Induces τ → π.G = G →
    π₁.G = G₁ → π.IsInd π₁ → π.Critical (F.type τ) → B.IsModulus false G S (B.P false) →
      F.Val τ π₁ S = u ^ π₁.N * F.Val τ π S

end ArtinSoluble.Z
