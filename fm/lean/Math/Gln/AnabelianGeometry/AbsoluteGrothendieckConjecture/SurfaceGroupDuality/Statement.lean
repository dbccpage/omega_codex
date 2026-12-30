import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality
open AbsoluteGrothendieck.SecondMomentDistributions Matrix
noncomputable section

abbrev Gen (g n : ℕ) := Fin g ⊕ Fin g ⊕ Fin n
abbrev ga {g n : ℕ} (i : Fin g) : Gen g n := Sum.inl i
abbrev gb {g n : ℕ} (i : Fin g) : Gen g n := Sum.inr (Sum.inl i)
abbrev gx {g n : ℕ} (c : Fin n) : Gen g n := Sum.inr (Sum.inr c)

def surfaceRelator₄ {G : Type} [Group G] {g n : ℕ} (s : Gen g n → G) : G :=
  (List.ofFn fun i : Fin g => s (ga i) * s (gb i) * (s (ga i))⁻¹ * (s (gb i))⁻¹).prod *
    (List.ofFn fun c : Fin n => s (gx c)).prod

@[ext] structure TwistedHeisenbergMatrix (R : Type) [CommRing R] where
  u : Rˣ
  a : R
  b : R
  z : R

instance {R : Type} [CommRing R] : Mul (TwistedHeisenbergMatrix R) :=
  ⟨fun A B => ⟨A.u * B.u, A.a + A.u * B.a, A.b + (A.u⁻¹ : Rˣ) * B.b, A.z + B.z + A.b * A.u * B.a⟩⟩
instance {R : Type} [CommRing R] : One (TwistedHeisenbergMatrix R) := ⟨⟨1, 0, 0, 0⟩⟩
instance {R : Type} [CommRing R] : Inv (TwistedHeisenbergMatrix R) :=
  ⟨fun A => ⟨A.u⁻¹, -((A.u⁻¹ : Rˣ) * A.a), -(A.u * A.b), A.b * A.a - A.z⟩⟩

theorem TwistedHeisenbergMatrix.mul_def {R : Type} [CommRing R] (A B : TwistedHeisenbergMatrix R) : A * B =
    ⟨A.u * B.u, A.a + A.u * B.a, A.b + (A.u⁻¹ : Rˣ) * B.b, A.z + B.z + A.b * A.u * B.a⟩ := rfl
theorem TwistedHeisenbergMatrix.one_def {R : Type} [CommRing R] : (1 : TwistedHeisenbergMatrix R) = ⟨1, 0, 0, 0⟩ := rfl
theorem TwistedHeisenbergMatrix.inv_def {R : Type} [CommRing R] (A : TwistedHeisenbergMatrix R) :
    A⁻¹ = ⟨A.u⁻¹, -((A.u⁻¹ : Rˣ) * A.a), -(A.u * A.b), A.b * A.a - A.z⟩ := rfl

instance {R : Type} [CommRing R] : Group (TwistedHeisenbergMatrix R) := Group.ofLeftAxioms
  (fun A B C => by
    have h := A.u.inv_mul
    apply TwistedHeisenbergMatrix.ext
    · simp only [TwistedHeisenbergMatrix.mul_def, mul_assoc]
    · simp only [TwistedHeisenbergMatrix.mul_def, Units.val_mul]; ring
    · simp only [TwistedHeisenbergMatrix.mul_def, _root_.mul_inv_rev, Units.val_mul]; ring
    · simp only [TwistedHeisenbergMatrix.mul_def, Units.val_mul]
      linear_combination (B.b * B.u * C.a) * h)
  (fun A => by apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.one_def])
  (fun A => by
    have h := A.u.inv_mul
    apply TwistedHeisenbergMatrix.ext
    · simp [TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.one_def, TwistedHeisenbergMatrix.inv_def]
    · simp [TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.one_def, TwistedHeisenbergMatrix.inv_def]
    · simp [TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.one_def, TwistedHeisenbergMatrix.inv_def]
    · simp only [TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.one_def, TwistedHeisenbergMatrix.inv_def]
      linear_combination (-(A.b * A.a)) * h)

section Alg
variable {R : Type} [CommRing R] {g n : ℕ}

def ev (u : Gen g n → Rˣ) (a b : Gen g n → R) : TwistedHeisenbergMatrix R := surfaceRelator₄ fun s : Gen g n => (⟨u s, a s, b s, 0⟩ : TwistedHeisenbergMatrix R)
def foxRelatorValue (u : Gen g n → Rˣ) (a : Gen g n → R) : R := (ev u a 0).a
def rho (u : Gen g n → Rˣ) : Gen g n → R := fun s => foxRelatorValue u (Pi.single s 1)
def bd (u : Gen g n → Rˣ) : Gen g n → R := fun s => (u s : R) - 1
def jd (u : Gen g n → Rˣ) : Gen g n → R :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun c => (((u (gx c))⁻¹ : Rˣ) : R) - 1)
def UnderlyingCochain (u : Gen g n → Rˣ) (w : Gen g n → R) : Gen g n → R := fun s => jd u s * w s
def cb (u : Gen g n → Rˣ) : Gen g n → R :=
  Sum.elim (fun i => bd u⁻¹ (ga i)) (Sum.elim (fun i => bd u⁻¹ (gb i)) fun _ => 1)
def cup (u : Gen g n → Rˣ) (a w : Gen g n → R) : R :=
  ∑ c : Fin n, w (gx c) * a (gx c) - (ev u a (UnderlyingCochain u w)).z
def CupProductMatrix (u : Gen g n → Rˣ) : Matrix (Gen g n) (Gen g n) R :=
  fun s t => cup u (Pi.single s 1) (Pi.single t 1)
def ChainToCochainMatrix (u : Gen g n → Rˣ) : Matrix (Gen g n) (Gen g n) R := diagonal (jd u) * (CupProductMatrix u)⁻¹
def bf (u : Gen g n → Rˣ) (h h' : Gen g n → R) : R := h' ⬝ᵥ (ChainToCochainMatrix u *ᵥ h)
def AtCusps (u : Gen g n → Rˣ) (h : Gen g n → R) : Prop :=
  (∀ i : Fin g, h (ga i) = 0) ∧ (∀ i : Fin g, h (gb i) = 0) ∧ ∀ c : Fin n, bd u (gx c) * h (gx c) = 0
end Alg

def FormStatement : Prop := ∀ (R : Type) [CommRing R] (g n : ℕ) (u : Gen g n → Rˣ), surfaceRelator₄ u = 1 →
    (∀ a : Gen g n → R, foxRelatorValue u a = a ⬝ᵥ rho u) ∧ bd u ⬝ᵥ rho u = 0 ∧ (∀ c : Fin n, IsUnit (rho u (gx c))) ∧
    (∀ a w : Gen g n → R, cup u a w = a ⬝ᵥ (CupProductMatrix u *ᵥ w)) ∧ IsUnit (CupProductMatrix u).det ∧
    (∀ h' : Gen g n → R, bf u (rho u) h' = bd u⁻¹ ⬝ᵥ h') ∧
    (∀ h : Gen g n → R, bf u h (rho u⁻¹) = -(bd u ⬝ᵥ h)) ∧
    (∀ h h' : Gen g n → R, bf u h h' + bf u⁻¹ h' h = -((bd u ⬝ᵥ h) * (bd u⁻¹ ⬝ᵥ h'))) ∧
    (n = 0 → IsUnit (ChainToCochainMatrix u).det) ∧
    (u = 1 → ∀ h h' : Gen g n → R, bf u h h' = ∑ i : Fin g, (h (ga i) * h' (gb i) - h (gb i) * h' (ga i)))

def BaseStatement : Prop :=
  (∀ (R R' : Type) [CommRing R] [CommRing R'] (θ : R →+* R') (g n : ℕ) (u : Gen g n → Rˣ) (u' : Gen g n → R'ˣ),
    surfaceRelator₄ u = 1 → (∀ s : Gen g n, θ (u s) = u' s) →
    rho u' = θ ∘ rho u ∧ CupProductMatrix u' = (CupProductMatrix u).map θ ∧ ChainToCochainMatrix u' = (ChainToCochainMatrix u).map θ) ∧
  ∀ (R : Type) [CommRing R] (ι : R →+* R) (g n : ℕ) (u : Gen g n → Rˣ), surfaceRelator₄ u = 1 → (∀ r : R, ι (ι r) = r) →
    (∀ s : Gen g n, ι (u s) = ((u s)⁻¹ : Rˣ)) → ∀ v w : Gen g n → R, bd u ⬝ᵥ v = 0 →
      bf u v (ι ∘ w) = -ι (bf u w (ι ∘ v))

def CompactSupportCohomologyCone : Prop := ∀ (R : Type) [CommRing R] (g n : ℕ) (u : Gen g n → Rˣ), surfaceRelator₄ u = 1 →
    Function.Bijective (CupProductMatrix u).mulVec ∧ CupProductMatrix u *ᵥ cb u = rho u ∧ UnderlyingCochain u (cb u) = bd u⁻¹ ∧
    (∀ w : Gen g n → R, bd u ⬝ᵥ (CupProductMatrix u *ᵥ w) = -foxRelatorValue u⁻¹ (UnderlyingCochain u w)) ∧
    (∀ w : Gen g n → R, ChainToCochainMatrix u *ᵥ (CupProductMatrix u *ᵥ w) = UnderlyingCochain u w) ∧
    (∀ b : Gen g n → R, (∃ h : Gen g n → R, bd u ⬝ᵥ h = 0 ∧ ChainToCochainMatrix u *ᵥ h = b) ↔
      foxRelatorValue u⁻¹ b = 0 ∧ ∀ c : Fin n, bd u⁻¹ (gx c) ∣ b (gx c)) ∧
    ∀ (h : Gen g n → R) (lam : R), ChainToCochainMatrix u *ᵥ h = lam • bd u⁻¹ ↔ AtCusps u (h - lam • rho u)

def ValuedFieldDistanceBound : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (g n : ℕ) (u : Gen g n → Kˣ) (c0 : ℝ),
    surfaceRelator₄ u = 1 → (∀ s : Gen g n, ‖(u s : K)‖ = 1) → c0 ≤ 1 → (∀ c : Fin n, c0 ≤ ‖(u (gx c) : K) - 1‖) →
    ∀ v : Gen g n → K, ∃ (h' : Gen g n → K) (lam : K), bd u⁻¹ ⬝ᵥ h' = 0 ∧ ‖h'‖ ≤ 1 ∧
      c0 * ‖v - lam • rho u‖ ≤ ‖bf u v h'‖

variable (p : ℕ) [Fact p.Prime]

def IsCoef (R : Type) [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R] : Prop :=
  IsUniformAddGroup R ∧ IsTopologicalRing R ∧ NonarchimedeanAddGroup R ∧ CompleteSpace R ∧ T2Space R ∧
    ContinuousSMul ℤ_[p] R

section Grp
variable {V : Type} [Group V] [TopologicalSpace V] {g n g' n' : ℕ}
def Pres (s : Gen g n → V) : Prop :=
  surfaceRelator₄ s = 1 ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ σ : Gen g n → P, surfaceRelator₄ σ = 1 →
    ∃! t : V →* P, IsLocallyConstant t ∧ ∀ j : Gen g n, t (s j) = σ j
def omG (s : Gen g n → V) (l l' : V → ℤ_[p]) : ℤ_[p] :=
  ∑ i : Fin g, (l (s (ga i)) * l' (s (gb i)) - l (s (gb i)) * l' (s (ga i)))
def Over (s : Gen g n → V) (s' : Gen g' n' → V) (d : ℤ_[p]) (π : Fin n' → Fin n) (k : Fin n' → ℤ_[p])
    (t : Fin n' → V) : Prop :=
  surfaceRelator₄ s' = 1 ∧ (∃ e : Fin n → Multiplicative ℤ_[p] →* V, (∀ c : Fin n, Continuous (e c)) ∧
    (∀ c : Fin n, e c (Multiplicative.ofAdd 1) = s (gx c)) ∧
    ∀ c : Fin n', s' (gx c) = t c * e (π c) (Multiplicative.ofAdd (k c)) * (t c)⁻¹) ∧
  (∀ c : Fin n, ∑ c' ∈ Finset.univ.filter (fun c' : Fin n' => π c' = c), k c' = d) ∧
  (n = 0 → ∀ l l' : V → ℤ_[p], IsHom p ⊤ l → IsHom p ⊤ l' → omG p s' l l' = d * omG p s l l')
variable {R : Type} [CommRing R] [TopologicalSpace R]
def IsCoc (ψ : V →* Rˣ) (φ : V → R) : Prop := Continuous φ ∧ ∀ v w : V, φ (v * w) = φ v + ψ v * φ w
def Push (ψ : V →* Rˣ) (s' : Gen g' n' → V) (h : Gen g' n' → R) (s : Gen g n → V) (k : Gen g n → R) : Prop :=
  ∀ φ : V → R, IsCoc ψ φ → (φ ∘ s') ⬝ᵥ h = (φ ∘ s) ⬝ᵥ k
def relativeCochain {V R : Type} (s : Gen g n → V) (φ' : V → R) (m : Fin n → R) : Gen g n → R :=
  Sum.elim (fun i => φ' (s (ga i))) (Sum.elim (fun i => φ' (s (gb i))) m)
end Grp

def LinkStatement : Prop := ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] (g n : ℕ) (s : Gen g n → V), ProP p V → Pres p s →
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R], IsCoef p R →
    ∀ ψ : V →* Rˣ, Continuous (fun v : V => (ψ v : R)) →
      (∀ φ : V → R, IsCoc ψ φ → foxRelatorValue (ψ ∘ s) (φ ∘ s) = 0) ∧
      ∀ a : Gen g n → R, foxRelatorValue (ψ ∘ s) a = 0 → ∃! φ : V → R, IsCoc ψ φ ∧ φ ∘ s = a

def CupProductMulDegree : Prop := ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] (g n g' n' : ℕ) (s : Gen g n → V) (s' : Gen g' n' → V) (d : ℤ_[p])
    (π : Fin n' → Fin n) (k : Fin n' → ℤ_[p]) (t : Fin n' → V), ProP p V → Pres p s → Over p s s' d π k t →
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R], IsCoef p R →
    ∀ ψ : V →* Rˣ, Continuous (fun v : V => (ψ v : R)) → ∀ (φ φ' : V → R) (m : Fin n → R) (m' : Fin n' → R),
      IsCoc ψ φ → IsCoc ψ⁻¹ φ' → UnderlyingCochain (ψ ∘ s) (relativeCochain s φ' m) = φ' ∘ s →
      (∀ c : Fin n', m' c = ((ψ (t c))⁻¹ : Rˣ) * m (π c) - φ' (t c)) →
      UnderlyingCochain (ψ ∘ s') (relativeCochain s' φ' m') = φ' ∘ s' ∧
        cup (ψ ∘ s') (φ ∘ s') (relativeCochain s' φ' m') = d • cup (ψ ∘ s) (φ ∘ s) (relativeCochain s φ' m)

def DegreeLowerBound : Prop := ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] (g n g' n' : ℕ) (s : Gen g n → V) (s' : Gen g' n' → V) (d : ℤ_[p])
    (π : Fin n' → Fin n) (k : Fin n' → ℤ_[p]) (t : Fin n' → V), ProP p V → Pres p s → Over p s s' d π k t →
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R], IsCoef p R →
    ∀ ψ : V →* Rˣ, Continuous (fun v : V => (ψ v : R)) → ∀ y : Gen g n → R, bd (ψ ∘ s) ⬝ᵥ y = 0 →
      ∃ y' : Gen g' n' → R, bd (ψ ∘ s') ⬝ᵥ y' = 0 ∧
        (∀ (h' : Gen g' n' → R) (h : Gen g n → R), Push ψ⁻¹ s' h' s h → bf (ψ ∘ s') y' h' = bf (ψ ∘ s) y h) ∧
        Push ψ s' y' s (d • y)

def NaturalityStatement : Prop := ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] (g n : ℕ) (s : Gen g n → V) (e : MulAut V) (χ : ℤ_[p])
    (π : Equiv.Perm (Fin n)) (t : Fin n → V), ProP p V → Pres p s → Continuous e → IsUnit χ →
    Over p s (e ∘ s) χ π (fun _ => χ) t →
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R], IsCoef p R →
    ∀ ψ : V →* Rˣ, Continuous (fun v : V => (ψ v : R)) →
    ∀ (R0 : Type) [CommRing R0] (θ : R0 →+* R) (u0 : Gen g n → R0ˣ), surfaceRelator₄ u0 = 1 →
      (∀ j : Gen g n, θ (u0 j) = ψ (e (s j))) → ∀ v w : Gen g n → R0, bd u0 ⬝ᵥ v = 0 → bd u0⁻¹ ⬝ᵥ w = 0 →
      (∃ y : Gen g n → R, Push ψ (e ∘ s) (θ ∘ v) s y) ∧
      ∀ y y' : Gen g n → R, Push ψ (e ∘ s) (θ ∘ v) s y → Push ψ⁻¹ (e ∘ s) (θ ∘ w) s y' →
        bd (ψ ∘ s) ⬝ᵥ y = 0 ∧ bf (ψ ∘ s) y y' = χ • θ (bf u0 v w)

def TorsionZerosProportionBound : Prop :=
  (∀ (d : ℕ) (f : (Fin d →₀ ℕ) → ℂ_[p]) (m0 : Fin d →₀ ℕ), f m0 ≠ 0 → (∀ m : Fin d →₀ ℕ, ‖f m‖ ≤ ‖f m0‖) →
    ∃ N : ℕ, ∀ k : ℕ, Set.ncard {ζ : Fin d → ℂ_[p] | (∀ i : Fin d, ζ i ^ p ^ k = 1) ∧
      HasSum (fun m : Fin d →₀ ℕ => f m * ∏ i : Fin d, (ζ i - 1) ^ m i) 0} * p ^ k ≤ N * p ^ (k * d)) ∧
  ∀ (L : IntermediateField ℚ_[p] ℂ_[p]) (ι : Type) (f : ι → ℂ_[p]), FiniteDimensional ℚ_[p] L →
    (∀ m : ι, f m ∈ L ∧ ‖f m‖ ≤ 1) → f ≠ 0 → ∃ m0 : ι, f m0 ≠ 0 ∧ ∀ m : ι, ‖f m‖ ≤ ‖f m0‖

open scoped MvPowerSeries.WithPiTopology in
def CoefficientProperties : Prop :=
  (∀ (R : Type) [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [Algebra ℤ_[p] R] [IsScalarTower ℤ_[p] ℚ_[p] R]
    [IsUltrametricDist R] [CompleteSpace R], IsCoef p R) ∧
  ∀ d : ℕ, IsCoef p (MvPowerSeries (Fin d) ℤ_[p]) ∧
    ∃ κ : Multiplicative (Fin d → ℤ_[p]) →* (MvPowerSeries (Fin d) ℤ_[p])ˣ,
      Continuous (fun b : Multiplicative (Fin d → ℤ_[p]) => (κ b : MvPowerSeries (Fin d) ℤ_[p])) ∧
      (∀ i : Fin d, (κ (Multiplicative.ofAdd (Pi.single i 1)) : MvPowerSeries (Fin d) ℤ_[p]) =
        1 + MvPowerSeries.X i) ∧
      ∀ A : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]),
        ∃ θ : MvPowerSeries (Fin d) ℤ_[p] →ₐ[ℤ_[p]] MvPowerSeries (Fin d) ℤ_[p], Continuous θ ∧
          ∀ b : Fin d → ℤ_[p], θ (κ (Multiplicative.ofAdd b)) = κ (Multiplicative.ofAdd (A b))
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality
