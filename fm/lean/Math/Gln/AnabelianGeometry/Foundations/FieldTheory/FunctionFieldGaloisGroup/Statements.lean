import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Defs

namespace PadicSections
namespace G

section Moves
variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem valuationSubringImage_mul (g h : GaloisClosureAutGroup E A) (W : ValuationSubring A) :
    ValuationSubringImage g (ValuationSubringImage h W) = ValuationSubringImage (g * h) W := by
  ext x
  simp only [ValuationSubringImage, ValuationSubring.mem_comap]
  rfl

theorem valuationSubringImage_one (W : ValuationSubring A) : ValuationSubringImage (1 : GaloisClosureAutGroup E A) W = W := by
  ext x
  simp only [ValuationSubringImage, ValuationSubring.mem_comap]
  rfl

theorem fixesValuationSubring_pow {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} (h : FixesValuationSubring g W) :
    ∀ n : ℕ, FixesValuationSubring (g ^ n) W
  | 0 => by simp [FixesValuationSubring, valuationSubringImage_one]
  | n + 1 => by
      have ih := fixesValuationSubring_pow h n
      unfold FixesValuationSubring at *
      rw [pow_succ, ← valuationSubringImage_mul, h, ih]

theorem isProPrimeElement_zpow {r : ℕ} {z : GaloisClosureAutGroup E A} (hz : IsProPrimeElement r z) (n : ℤ) :
    IsProPrimeElement r (z ^ n) := by
  intro a
  obtain ⟨k, hk⟩ := hz a
  refine ⟨k, ?_⟩
  have hfix : ∀ m : ℤ, ((z ^ (r ^ k)) ^ m) a = a := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih =>
        rw [zpow_add_one, AlgEquiv.mul_apply, hk, ih]
    | pred i ih =>
        rw [zpow_sub_one, AlgEquiv.mul_apply]
        have : (z ^ (r ^ k))⁻¹ a = a := by
          conv_lhs => rw [← hk]
          exact (z ^ (r ^ k)).symm_apply_apply a
        rw [this, ih]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  exact hfix n

end Moves

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

def IsFiniteFunctionFieldSetting : Prop :=
  p.Prime ∧ Finite ka ∧ CharP ka p ∧ B.IsFunField ka E ∧ IsAlgClosure E A

def InertiaOfPowerRelation (r : ℕ) [Fact r.Prime] : Prop :=
  ∀ x y : GaloisClosureAutGroup E A, x ∈ GeometricAutSubgroup p E A → x ≠ 1 → IsProPrimeElement r x →
    ∀ a : ℤ_[r], IsUnit a → (∀ n : ℕ, 1 ≤ n → a ^ n ≠ 1) → IsConjugateAdicPower r x y a →
      ∃ W : ValuationSubring A, W ≠ ⊤ ∧ IsInertiaElement x W

def ProRFixesAtMostOnePlace (r : ℕ) : Prop :=
  ∀ z : GaloisClosureAutGroup E A, z ≠ 1 → IsProPrimeElement r z →
    ∀ W W' : ValuationSubring A, W ≠ ⊤ → W' ≠ ⊤ → FixesValuationSubring z W → FixesValuationSubring z W' → W = W'

def GaloisGroupTorsionFree : Prop := ∀ g : GaloisClosureAutGroup E A, ∀ n : ℕ, 1 ≤ n → g ^ n = 1 → g = 1

def IsPadicPow (r : ℕ) [Fact r.Prime] (τ x : GaloisClosureAutGroup E A) (b : ℤ_[r]) : Prop :=
  ∀ (N : ℕ) (a : A), (τ ^ (r ^ N)) a = a → x a = (τ ^ (PadicInt.appr b N)) a

def TameGeneratorAndFrattiniForm (r : ℕ) [Fact r.Prime] : Prop :=
  ∀ W : ValuationSubring A, W ≠ ⊤ → ∃ τ : GaloisClosureAutGroup E A, τ ≠ 1 ∧ IsInertiaElement τ W ∧ IsProPrimeElement r τ ∧
    (∀ x : GaloisClosureAutGroup E A, IsInertiaElement x W → IsProPrimeElement r x → ∃ w : GaloisClosureAutGroup E A, IsInertiaElement w W ∧
      IsProPrimeElement p w ∧ ∃ b : ℤ_[r], IsPadicPow E A r τ (w * x * w⁻¹) b) ∧
    ∀ g : GaloisClosureAutGroup E A, FixesValuationSubring g W → ∃ w h : GaloisClosureAutGroup E A, IsInertiaElement w W ∧ IsProPrimeElement p w ∧
      g = w * h ∧ ∃ c : ℤ_[r], IsUnit c ∧ IsConjugateAdicPower r τ h c ∧
        ∀ (N : ℕ) (ζ : A), ζ ^ (r ^ N) = 1 → h ζ = ζ ^ (PadicInt.appr c N)

structure GaloisInertiaProperties : Prop where
  n1 : ∀ r : ℕ, ∀ _ : Fact r.Prime, IsFiniteFunctionFieldSetting p ka E A → r ≠ p → InertiaOfPowerRelation p E A r
  n2 : ∀ r : ℕ, r.Prime → IsFiniteFunctionFieldSetting p ka E A → r ≠ p → ProRFixesAtMostOnePlace E A r
  n3 : IsFiniteFunctionFieldSetting p ka E A → GaloisGroupTorsionFree E A
  n4 : ∀ r : ℕ, ∀ _ : Fact r.Prime, IsFiniteFunctionFieldSetting p ka E A → r ≠ p → TameGeneratorAndFrattiniForm p E A r

variable {p ka E A}

theorem fixesValuationSubring_iff {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} :
    FixesValuationSubring g W ↔ ∀ a : A, g a ∈ W ↔ a ∈ W := by
  constructor
  · intro h a
    have h1 : (g a ∈ ValuationSubringImage g W) ↔ g a ∈ W := by rw [h]
    rw [← h1]
    simp only [ValuationSubringImage, ValuationSubring.mem_comap]
    show g.symm (g a) ∈ W ↔ a ∈ W
    rw [g.symm_apply_apply]
  · intro h
    ext a
    simp only [ValuationSubringImage, ValuationSubring.mem_comap]
    show g.symm a ∈ W ↔ a ∈ W
    rw [← h (g.symm a), g.apply_symm_apply]

theorem isProPrimeElement_up {r : ℕ} {z : GaloisClosureAutGroup E A} {a : A} {N : ℕ} (h : (z ^ (r ^ N)) a = a) :
    ∀ M : ℕ, N ≤ M → (z ^ (r ^ M)) a = a := by
  intro M hM
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  have hfix : ∀ j : ℕ, ((z ^ (r ^ N)) ^ j) a = a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]
  rw [pow_add, pow_mul]
  exact hfix _

theorem isProPrimeElement_conj {r : ℕ} {z : GaloisClosureAutGroup E A} (hz : IsProPrimeElement r z) (y : GaloisClosureAutGroup E A) :
    IsProPrimeElement r (y * z * y⁻¹) := by
  intro a
  obtain ⟨k, hk⟩ := hz (y⁻¹ a)
  refine ⟨k, ?_⟩
  rw [conj_pow, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hk]
  show y (y⁻¹ a) = a
  exact y.apply_symm_apply a

theorem isConjugateAdicPower_fixes {r : ℕ} [Fact r.Prime] {z y : GaloisClosureAutGroup E A} {c : ℤ_[r]}
    (hr : IsProPrimeElement r z) (hc : IsConjugateAdicPower r z y c) {W : ValuationSubring A} (hf : FixesValuationSubring z W) :
    FixesValuationSubring (y * z * y⁻¹) W := by
  rw [fixesValuationSubring_iff]
  intro a
  obtain ⟨k1, h1⟩ := hr a
  obtain ⟨k2, h2⟩ := hr (y.symm a)
  have e := hc (max k1 k2) a (isProPrimeElement_up h1 _ (le_max_left _ _))
    (isProPrimeElement_up h2 _ (le_max_right _ _))
  rw [e]
  exact (fixesValuationSubring_iff.mp (fixesValuationSubring_pow hf _)) a

theorem fixesValuationSubring_of_isConjugateAdicPower (L : GaloisInertiaProperties p ka E A) (hS : IsFiniteFunctionFieldSetting p ka E A)
    {r : ℕ} [Fact r.Prime] (hrp : r ≠ p)
    (z : GaloisClosureAutGroup E A) (h1 : z ≠ 1) (hr : IsProPrimeElement r z)
    (W : ValuationSubring A) (hW : W ≠ ⊤) (hf : FixesValuationSubring z W)
    (y : GaloisClosureAutGroup E A) (c : ℤ_[r]) (hc : IsConjugateAdicPower r z y c) :
    FixesValuationSubring y W := by
  have hne : y * z * y⁻¹ ≠ 1 := by
    intro h0
    apply h1
    have : y⁻¹ * (y * z * y⁻¹) * y = y⁻¹ * 1 * y := by rw [h0]
    simpa [mul_assoc] using this
  have hfW := isConjugateAdicPower_fixes hr hc hf
  have hfY : FixesValuationSubring (y * z * y⁻¹) (ValuationSubringImage y W) := by
    unfold FixesValuationSubring at *
    rw [valuationSubringImage_mul, inv_mul_cancel_right, ← valuationSubringImage_mul, hf]
  have hYt : ValuationSubringImage y W ≠ ⊤ := by
    intro ht
    apply hW
    calc W = ValuationSubringImage y⁻¹ (ValuationSubringImage y W) := by rw [valuationSubringImage_mul, inv_mul_cancel, valuationSubringImage_one]
      _ = ValuationSubringImage y⁻¹ ⊤ := by rw [ht]
      _ = ⊤ := by ext x; simp [ValuationSubringImage]
  exact (L.n2 r Fact.out hS hrp (y * z * y⁻¹) hne (isProPrimeElement_conj hr y) W (ValuationSubringImage y W) hW hYt
    hfW hfY).symm

theorem fixesValuationSubring_of_commute (L : GaloisInertiaProperties p ka E A) (hS : IsFiniteFunctionFieldSetting p ka E A)
    {r : ℕ} (hr0 : r.Prime) (hrp : r ≠ p)
    (z : GaloisClosureAutGroup E A) (h1 : z ≠ 1) (hr : IsProPrimeElement r z)
    (W : ValuationSubring A) (hW : W ≠ ⊤) (hf : FixesValuationSubring z W)
    (y : GaloisClosureAutGroup E A) (hy : Commute y z) : FixesValuationSubring y W := by
  have hfY : FixesValuationSubring z (ValuationSubringImage y W) := by
    unfold FixesValuationSubring at *
    have : z = y * z * y⁻¹ := by rw [hy.eq, mul_inv_cancel_right]
    rw [valuationSubringImage_mul]
    conv_lhs => rw [this]
    rw [inv_mul_cancel_right, ← valuationSubringImage_mul, hf]
  have hYt : ValuationSubringImage y W ≠ ⊤ := by
    intro ht
    apply hW
    calc W = ValuationSubringImage y⁻¹ (ValuationSubringImage y W) := by rw [valuationSubringImage_mul, inv_mul_cancel, valuationSubringImage_one]
      _ = ValuationSubringImage y⁻¹ ⊤ := by rw [ht]
      _ = ⊤ := by ext x; simp [ValuationSubringImage]
  exact (L.n2 r hr0 hS hrp z h1 hr W (ValuationSubringImage y W) hW hYt hf hfY).symm

end G
end PadicSections
