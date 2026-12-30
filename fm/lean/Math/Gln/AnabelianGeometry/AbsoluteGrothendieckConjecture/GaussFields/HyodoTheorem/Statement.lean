import Mathlib

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

def mvPolynomialGaussNorm {CC : Type*} [NormedField CC] {C' : Subfield CC} {g : ℕ}
    (P : MvPolynomial (Fin g) C') : ℝ :=
  ((P.support.sup fun m => ‖((P.coeff m : C') : CC)‖₊ : NNReal) : ℝ)

def isAlgebraicOverSubfield {CC : Type*} [Field CC] (K : Subfield CC) (s : CC) : Prop :=
  ∃ q : Polynomial CC, q ≠ 0 ∧ (∀ n, q.coeff n ∈ K) ∧ q.eval s = 0

structure gaussFieldSetting (p : ℕ) [Fact p.Prime] (CC : Type*) [NontriviallyNormedField CC] where
  norm_p : ‖(p : CC)‖ = (p : ℝ)⁻¹
  zp : ℤ_[p] →+* CC
  zp_cont : Continuous zp
  g : ℕ
  C' : Subfield CC
  C'_closed : IsClosed (C' : Set CC)
  C'_algClosed : IsAlgClosed C'
  y : Fin g → CC
  gauss : ∀ P : MvPolynomial (Fin g) C', ‖MvPolynomial.eval₂ C'.subtype y P‖ = mvPolynomialGaussNorm P
  FF0 : Subfield CC
  FF0_eq : (FF0 : Set CC) = closure (Subfield.closure ((C' : Set CC) ∪ Set.range y) : Set CC)
  x : CC
  F : Polynomial CC
  F_monic : F.Monic
  F_coeff : ∀ n, F.coeff n ∈ FF0 ∧ ‖F.coeff n‖ ≤ 1
  F_root : F.eval x = 0
  F_min : ∀ q : Polynomial CC, q ≠ 0 → (∀ n, q.coeff n ∈ FF0) → q.eval x = 0 →
    F.natDegree ≤ q.natDegree
  FF : Subfield CC
  FF_eq : FF = Subfield.closure ((FF0 : Set CC) ∪ {x})
  dense : closure {s : CC | isAlgebraicOverSubfield FF s} = Set.univ

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def gaussFieldSetting.de (S : gaussFieldSetting p CC) : CC := S.F.derivative.eval S.x

def isometricAutFixing (K : Subfield CC) : Subgroup (RingAut CC) where
  carrier := {σ | (∀ a, ‖σ a‖ = ‖a‖) ∧ ∀ a ∈ K, σ a = a}
  mul_mem' := by
    intro σ τ hσ hτ
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · change ‖σ (τ a)‖ = ‖a‖
      rw [hσ.1, hτ.1]
    · change σ (τ a) = a
      rw [hτ.2 a ha, hσ.2 a ha]
  one_mem' := ⟨fun a => rfl, fun a _ => rfl⟩
  inv_mem' := by
    intro σ hσ
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · have h := hσ.1 (σ⁻¹ a)
      rw [← h]
      change ‖σ (σ.symm a)‖ = ‖a‖
      rw [RingEquiv.apply_symm_apply]
    · have h := hσ.2 a ha
      change σ.symm a = a
      conv_lhs => rw [← h]
      exact RingEquiv.symm_apply_apply σ a

def isCompatibleRootsOfUnity (p : ℕ) (ε : ℕ → CC) : Prop :=
  ε 0 = 1 ∧ ε 1 ≠ 1 ∧ ∀ n, ε (n + 1) ^ p = ε n

def isCompatiblePowRoots (p : ℕ) (a : CC) (r : ℕ → CC) : Prop :=
  r 0 = a ∧ ∀ n, r (n + 1) ^ p = r n

def isKummerMap (K : Subfield CC) (ε r : ℕ → CC) (κ : isometricAutFixing K → ℤ_[p]) : Prop :=
  ∀ (σ : isometricAutFixing K) (n : ℕ), σ.1 (r n) = ε n ^ (PadicInt.toZModPow n (κ σ)).val * r n

def isKummerData (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) : Prop :=
  isCompatibleRootsOfUnity p ε ∧ ∀ i, isCompatiblePowRoots p (S.y i) (r i) ∧ isKummerMap S.FF ε (r i) (κ i)

def finsetAlgebraicOver (K : Subfield CC) (T : Finset CC) : Prop := ∀ s ∈ T, isAlgebraicOverSubfield K s

def isKrullContinuous (K : Subfield CC) {I : Type*} (b : isometricAutFixing K → I → CC) : Prop :=
  ∀ (σ : isometricAutFixing K) (e : ℝ), 0 < e → ∃ T : Finset CC, finsetAlgebraicOver K T ∧
    ∀ τ : isometricAutFixing K, (∀ s ∈ T, τ.1 s = σ.1 s) → ∀ i, ‖b τ i - b σ i‖ ≤ e

def factorsThroughFiniteQuotient (K : Subfield CC) {Y : Type*} (z : isometricAutFixing K → Y) : Prop :=
  ∃ T : Finset CC, finsetAlgebraicOver K T ∧
    ∀ σ τ : isometricAutFixing K, (∀ s ∈ T, σ.1 s = τ.1 s) → z σ = z τ

def factorsModPower (K : Subfield CC) (p k : ℕ) (z : isometricAutFixing K → CC) : Prop :=
  ∃ T : Finset CC, finsetAlgebraicOver K T ∧
    ∀ σ τ : isometricAutFixing K, (∀ s ∈ T, σ.1 s = τ.1 s) → ‖z σ - z τ‖ ≤ (p : ℝ) ^ (-(k : ℝ))

def TendstoZeroAlongCofinite {I : Type*} (f : I → CC) : Prop := Filter.Tendsto f Filter.cofinite (nhds 0)

def HyodoCocycleSplittingAt.{u} (S : gaussFieldSetting p CC) (c : ℝ) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (I : Type u) (b : isometricAutFixing S.FF → I → CC),
      (∀ σ i, ‖b σ i‖ ≤ 1) → (∀ σ, TendstoZeroAlongCofinite (b σ)) → isKrullContinuous S.FF b →
      (∀ σ τ i, b (σ * τ) i = σ.1 (b τ i) + b σ i) →
      ∃ (β : Fin S.g → I → CC) (x' : I → CC),
        (∀ j i, β j i ∈ S.FF) ∧ (∀ j, TendstoZeroAlongCofinite (β j)) ∧ TendstoZeroAlongCofinite x' ∧
        (∀ j i, ‖β j i‖ ≤ (p : ℝ) ^ c) ∧ (∀ i, ‖x' i‖ ≤ (p : ℝ) ^ c) ∧
        ∀ σ i, b σ i = ∑ j, β j i * S.zp (κ j σ) + (σ.1 (x' i) - x' i)

def HyodoKummerIndependenceAt (S : gaussFieldSetting p CC) (c : ℝ) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (β : Fin S.g → CC) (x' : CC) (k : ℕ), (∀ j, β j ∈ S.FF) →
      (∀ σ : isometricAutFixing S.FF,
        ‖∑ j, β j * S.zp (κ j σ) - (σ.1 x' - x')‖ ≤ (p : ℝ) ^ (-(k : ℝ))) →
      ∀ j, ‖β j‖ ≤ (p : ℝ) ^ (c - k)

def HyodoKummerCupIndependenceAt (S : gaussFieldSetting p CC) (c : ℝ) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (k : ℕ) (β : Fin S.g → Fin S.g → CC) (z : isometricAutFixing S.FF → CC),
      (∀ i l, β i l ∈ S.FF ∧ ‖β i l‖ ≤ 1) → (∀ σ, ‖z σ‖ ≤ 1) → factorsModPower S.FF p k z →
      (∀ σ τ : isometricAutFixing S.FF,
        ‖σ.1 (z τ) - z (σ * τ) + z σ -
          ∑ i, ∑ l, (if i < l then β i l * S.zp (κ i σ) * S.zp (κ l τ) else 0)‖ ≤
          (p : ℝ) ^ (-(k : ℝ))) →
      ∀ i l, i < l → ‖β i l‖ ≤ (p : ℝ) ^ (c - k)

def cupSymmetryBoundAt (S : gaussFieldSetting p CC) : Prop :=
  ∃ m0 : ℕ, p ^ m0 ≤ S.F.natDegree ∧
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (k : ℕ) (γ : Fin S.g → Fin S.g → CC) (z : isometricAutFixing S.FF → CC),
      (∀ j l, γ j l ∈ S.FF ∧ ‖γ j l‖ ≤ 1) → (∀ σ, ‖z σ‖ ≤ 1) → factorsModPower S.FF p k z →
      (∀ σ τ : isometricAutFixing S.FF,
        ‖σ.1 (z τ) - z (σ * τ) + z σ -
          ∑ j, ∑ l, γ j l * S.zp (κ j σ) * S.zp (κ l τ)‖ ≤ (p : ℝ) ^ (-(k : ℝ))) →
      ∀ j l, ‖S.de * (p : CC) ^ (3 + 2 * m0) * (γ j l - γ l j)‖ ≤ (p : ℝ) ^ (-(k : ℝ))


def HyodoCocycleSplittingUniform.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (r0 : ℝ), ∃ c : ℝ,
    ∀ (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
      [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
      S.F.natDegree = N → ‖S.de‖ = r0 → HyodoCocycleSplittingAt.{u, u} S c

def HyodoKummerIndependenceUniform.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (r0 : ℝ), ∃ c : ℝ,
    ∀ (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
      [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
      S.F.natDegree = N → ‖S.de‖ = r0 → HyodoKummerIndependenceAt S c

def HyodoKummerCupIndependenceUniform.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (r0 : ℝ), ∃ c : ℝ,
    ∀ (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
      [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
      S.F.natDegree = N → ‖S.de‖ = r0 → HyodoKummerCupIndependenceAt S c

def cupSymmetryBound.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC), cupSymmetryBoundAt S

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
