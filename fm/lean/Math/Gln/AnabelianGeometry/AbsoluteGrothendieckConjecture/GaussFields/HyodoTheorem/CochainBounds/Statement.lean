import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Statement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def kummerKernel (S : gaussFieldSetting p CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) : Set (isometricAutFixing S.FF) :=
  {σ | ∀ i, κ i σ = 0}

def rootsAdjoinClosure (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) : Set CC :=
  closure (Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2)) :
    Set CC)

def hasComponentMapAtLevel (S : gaussFieldSetting p CC) (m0 : ℕ) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∃ (s : Fin S.g → isometricAutFixing S.FF) (R : CC → CC),
      (∀ i j, κ i (s j) = if i = j then (p : ℤ_[p]) ^ m0 else 0) ∧
      (∀ a ∈ rootsAdjoinClosure S r, R a ∈ rootsAdjoinClosure S r) ∧
      (∀ a ∈ rootsAdjoinClosure S r, ∀ b ∈ rootsAdjoinClosure S r, R (a + b) = R a + R b) ∧
      (∀ j, ∀ a ∈ rootsAdjoinClosure S r, R ((s j).1 a) = R a) ∧
      (∀ a ∈ S.FF, R a = a) ∧
      (∀ a ∈ rootsAdjoinClosure S r, ‖S.de * R a‖ ≤ ‖a‖)

def hasComponentMap (S : gaussFieldSetting p CC) : Prop :=
  ∃ m0 : ℕ, p ^ m0 ≤ S.F.natDegree ∧ hasComponentMapAtLevel S m0

def axLemmaTowerLimit (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) : Prop :=
  ∀ (x : CC) (e : ℝ), (∀ σ ∈ kummerKernel S κ, ‖σ.1 x - x‖ ≤ e) →
    ∃ x'' ∈ rootsAdjoinClosure S r, ‖x - x''‖ ≤ (p : ℝ) ^ 2 * e

def axLemmaBaseField (S : gaussFieldSetting p CC) : Prop :=
  ∀ (x : CC) (e : ℝ), (∀ σ : isometricAutFixing S.FF, ‖σ.1 x - x‖ ≤ e) →
    ∃ x'' ∈ S.FF, ‖x - x''‖ ≤ (p : ℝ) ^ 2 * e

def hasAlmostSurjectiveTrace (S : gaussFieldSetting p CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) : Prop :=
  ∀ T : Finset CC, finsetAlgebraicOver S.FF T →
    ∃ (H : Subgroup (isometricAutFixing S.FF)) (Sg : Finset (isometricAutFixing S.FF)) (b : CC),
      (∀ h ∈ H, h ∈ kummerKernel S κ) ∧
      (∀ h ∈ H, ∀ g ∈ kummerKernel S κ, g * h * g⁻¹ ∈ H) ∧
      (∀ h ∈ H, ∀ t ∈ T, h.1 t = t) ∧
      (∀ τ ∈ Sg, τ ∈ kummerKernel S κ) ∧
      (∀ g ∈ kummerKernel S κ, ∃! τ, τ ∈ Sg ∧ τ⁻¹ * g ∈ H) ∧
      (∀ h ∈ H, h.1 b = b) ∧ ‖b‖ ≤ 1 ∧ (p : ℝ)⁻¹ ≤ ‖∑ τ ∈ Sg, τ.1 b‖

def cupSymmetryBoundOfInputs.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    hasComponentMap S →
    (∀ ε r κ, isKummerData S ε r κ → axLemmaTowerLimit S r κ ∧ hasAlmostSurjectiveTrace S κ) →
    cupSymmetryBoundAt S

def cupSymmetryBoundAtLevelOfInputs.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (m0 : ℕ),
    hasComponentMapAtLevel S m0 →
    (∀ ε r κ, isKummerData S ε r κ → axLemmaTowerLimit S r κ ∧ hasAlmostSurjectiveTrace S κ) →
    ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (k : ℕ) (γ : Fin S.g → Fin S.g → CC) (z : isometricAutFixing S.FF → CC),
      (∀ j l, γ j l ∈ S.FF ∧ ‖γ j l‖ ≤ 1) → (∀ σ, ‖z σ‖ ≤ 1) → factorsModPower S.FF p k z →
      (∀ σ τ : isometricAutFixing S.FF,
        ‖σ.1 (z τ) - z (σ * τ) + z σ -
          ∑ j, ∑ l, γ j l * S.zp (κ j σ) * S.zp (κ l τ)‖ ≤ (p : ℝ) ^ (-(k : ℝ))) →
      ∀ j l, ‖S.de * (p : CC) ^ (3 + 2 * m0) * (γ j l - γ l j)‖ ≤ (p : ℝ) ^ (-(k : ℝ))

def HyodoKummerIndependenceOfInputs.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (m0 : ℕ),
    hasComponentMapAtLevel S m0 →
    (∀ ε r κ, isKummerData S ε r κ → axLemmaTowerLimit S r κ) →
    HyodoKummerIndependenceAt S ((m0 : ℝ) + 2 - Real.logb p ‖S.de‖)

def HyodoKummerIndependenceUniformOfInputs.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (r0 : ℝ),
    ∀ (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
      [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
      S.F.natDegree = N → ‖S.de‖ = r0 → hasComponentMap S →
      (∀ ε r κ, isKummerData S ε r κ → axLemmaTowerLimit S r κ) →
      HyodoKummerIndependenceAt S ((N : ℝ) + 2 - Real.logb p r0)

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
