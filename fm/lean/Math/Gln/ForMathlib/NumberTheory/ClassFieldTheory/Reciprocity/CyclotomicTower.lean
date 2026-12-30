import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Cyclotomic
import Gln.ForMathlib.NumberTheory.NumberField.GaloisExtensions

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory
open scoped Classical IsMulCommutative

set_option linter.unusedSectionVars false

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

theorem isCyclotomicExtension_of_forall_apply_eq [Algebra K M] [IsGalois K M] (k : ℕ) [NeZero k] (ζ : M) (hζ : IsPrimitiveRoot ζ k)
    (h : ∀ g : Gal(M/K), g ζ = ζ → g = 1) : IsCyclotomicExtension {k} K M := by
  have h1 : IntermediateField.adjoin K {ζ} = ⊤ := by
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K {ζ})]
    have : (IntermediateField.adjoin K {ζ}).fixingSubgroup = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      exact h g (hg ⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩)
    rw [this, IntermediateField.fixedField_bot]
  have h2 : Algebra.adjoin K {ζ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic ζ), h1]
    rfl
  rw [IsCyclotomicExtension.iff_adjoin_eq_top]
  refine ⟨fun n hn _ => ⟨ζ, by rw [Set.mem_singleton_iff.mp hn]; exact hζ⟩, ?_⟩
  rw [eq_top_iff, ← h2]
  apply Algebra.adjoin_mono
  rintro x rfl
  exact ⟨k, rfl, NeZero.ne k, hζ.pow_eq_one⟩

variable [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem isGalois_of_isCyclotomicExtension_tower [IsGalois K L] (k : ℕ) [NeZero k] [IsCyclotomicExtension {k} L M] : IsGalois K M := by
  obtain ⟨p, hp, hs⟩ := IsGalois.is_separable_splitting_field K L
  have h1 := IsCyclotomicExtension.isSplittingField_X_pow_sub_one k L M
  have h2 : Polynomial.IsSplittingField L M
      ((Polynomial.X ^ k - 1 : Polynomial K).map (algebraMap K L)) := by
    simpa using h1
  have h3 : (Polynomial.X ^ k - 1 : Polynomial K) ≠ 0 := by
    simpa using Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero (NeZero.ne k)) (1 : K)
  have h4 := Polynomial.IsSplittingField.mul (F := K) (K := L) M p _ hp.ne_zero h3
  have : Normal K M := Normal.of_isSplittingField (p * (Polynomial.X ^ k - 1))
  exact {}

theorem gal_ext_of_isCyclotomicExtension (k : ℕ) [NeZero k] [IsCyclotomicExtension {k} L M] (ζ : M) (hζ : IsPrimitiveRoot ζ k)
    (g h : Gal(M/K)) (h1 : ∀ x : L, g (algebraMap L M x) = h (algebraMap L M x)) (h2 : g ζ = h ζ) : g = h := by
  ext x
  have hx : x ∈ Algebra.adjoin L {ζ} := by
    rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact h2
  | algebraMap r => exact h1 r
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem exists_coprime_gal_apply_eq_pow (k : ℕ) [NeZero k] (ζ : M) (hζ : IsPrimitiveRoot ζ k) (g : Gal(M/K)) :
    ∃ s : ℕ, s.Coprime k ∧ g ζ = ζ ^ s := by
  have : IsPrimitiveRoot (g ζ) k := hζ.map_of_injective g.injective
  obtain ⟨i, -, hi, h⟩ := hζ.isPrimitiveRoot_iff.mp this
  exact ⟨i, hi, h.symm⟩

theorem isAbelianGalois_of_isCyclotomicExtension_tower [IsAbelianGalois K L] (k : ℕ) [NeZero k] [IsCyclotomicExtension {k} L M] :
    IsAbelianGalois K M := by
  have := isGalois_of_isCyclotomicExtension_tower (K := K) (L := L) (M := M) k
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot L M (Set.mem_singleton k) (NeZero.ne k)
  refine { is_comm := ⟨fun g h => ?_⟩ }
  apply gal_ext_of_isCyclotomicExtension (L := L) k ζ hζ
  · intro x
    simp only [← AlgEquiv.restrictNormal_commutes]
    congr 2
    change AlgEquiv.restrictNormalHom L (g * h) = AlgEquiv.restrictNormalHom L (h * g)
    rw [map_mul, map_mul, mul_comm]
  · obtain ⟨a, -, ha⟩ := exists_coprime_gal_apply_eq_pow k ζ hζ g
    obtain ⟨b, -, hb⟩ := exists_coprime_gal_apply_eq_pow k ζ hζ h
    simp only [AlgEquiv.mul_apply, ha, hb, map_pow, ← pow_mul, mul_comm]

theorem exists_restrictNormal_eq_and_apply_eq_pow [IsGalois K L] (k : ℕ) [NeZero k] [IsCyclotomicExtension {k} L M]
    (hk : IsCoprime (k : ℤ) (discr L)) (ζ : M) (hζ : IsPrimitiveRoot ζ k) (σ : Gal(L/K))
    (t : ℕ) (ht : t.Coprime k) : ∃ ρ : Gal(M/K), ρ.restrictNormal L = σ ∧ ρ ζ = ζ ^ t := by
  have := isGalois_of_isCyclotomicExtension_tower (K := K) (L := L) (M := M) k
  obtain ⟨σ', hσ'⟩ := AlgEquiv.restrictNormalHom_surjective M σ
  obtain ⟨s, hs, h⟩ := exists_coprime_gal_apply_eq_pow k ζ hζ σ'⁻¹
  obtain ⟨g, hg⟩ := exists_gal_apply_eq_pow_of_coprime_discr (K := L) (L := M) k hk ζ hζ (s * t) (Nat.Coprime.mul_left hs ht)
  refine ⟨σ' * g.restrictScalars K, ?_, ?_⟩
  · ext x
    apply (algebraMap L M).injective
    rw [AlgEquiv.restrictNormal_commutes, ← hσ']
    simp only [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes]
    exact (AlgEquiv.restrictNormal_commutes σ' L x).symm
  · simp only [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply]
    rw [hg, pow_mul, ← h, map_pow, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem isCyclotomicExtension_fixedField [IsGalois K M] (k : ℕ) [NeZero k] (ζ : M) (hζ : IsPrimitiveRoot ζ k)
    (H : Subgroup Gal(M/K)) (hH : ∀ g ∈ H, g ζ = ζ → g = 1) :
    IsCyclotomicExtension {k} (IntermediateField.fixedField H) M := by
  apply isCyclotomicExtension_of_forall_apply_eq k ζ hζ
  intro g hg
  have := hH _ (restrictScalars_mem_of_fixedField H g) hg
  ext x
  exact DFunLike.congr_fun this x

theorem gal_pow_apply_eq_pow_pow (g : Gal(M/K)) (ζ : M) (t : ℕ) (h : g ζ = ζ ^ t) (x : ℕ) :
    (g ^ x) ζ = ζ ^ (t ^ x) := by
  induction x with
  | zero => simp
  | succ x ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, h, ← pow_mul, pow_succ']

theorem eq_one_of_mem_zpowers_sup_of_apply_eq [IsAbelianGalois K L] [IsAbelianGalois K M] (k : ℕ) [NeZero k]
    [IsCyclotomicExtension {k} L M] (ζ : M) (hζ : IsPrimitiveRoot ζ k) (ρ Φ : Gal(M/K)) (t a : ℕ)
    (hρ : ρ ζ = ζ ^ t) (hΦ : Φ ζ = ζ ^ a)
    (h : ∀ x y x' y' : ℕ, t ^ x * a ^ y ≡ t ^ x' * a ^ y' [MOD k] →
      x ≡ x' [MOD Nat.card Gal(L/K)] ∧ y ≡ y' [MOD Nat.card Gal(L/K)]) :
    ∀ g ∈ Subgroup.zpowers ρ ⊔ Subgroup.zpowers Φ, g ζ = ζ → g = 1 := by
  intro g hg hfix
  obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Subgroup.mem_sup.mp hg
  obtain ⟨x, rfl⟩ := (mem_powers_iff_mem_zpowers.mpr ha1 : a1 ∈ Submonoid.powers ρ)
  obtain ⟨y, rfl⟩ := (mem_powers_iff_mem_zpowers.mpr ha2 : a2 ∈ Submonoid.powers Φ)
  have h1 : ζ ^ (t ^ x * a ^ y) = ζ ^ 1 := by
    rw [pow_one]
    conv_rhs => rw [← hfix]
    simp only [AlgEquiv.mul_apply]
    rw [gal_pow_apply_eq_pow_pow Φ ζ a hΦ, map_pow, gal_pow_apply_eq_pow_pow ρ ζ t hρ, ← pow_mul]
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨k, Nat.pos_of_ne_zero (NeZero.ne k), hζ.pow_eq_one⟩
  rw [hfin.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf] at h1
  obtain ⟨hx, hy⟩ := h x y 0 0 (by simpa using h1)
  apply gal_ext_of_isCyclotomicExtension (L := L) k ζ hζ _ _ _ hfix
  intro z
  have e : ∀ (g : Gal(M/K)) (x : ℕ), x ≡ 0 [MOD Nat.card Gal(L/K)] → ∀ z : L,
      (g ^ x) (algebraMap L M z) = algebraMap L M z := by
    intro g x hx z
    obtain ⟨c, rfl⟩ := (Nat.modEq_zero_iff_dvd.mp hx)
    rw [← AlgEquiv.restrictNormal_commutes]
    have : (g ^ (Nat.card Gal(L/K) * c)).restrictNormal L = 1 := by
      change AlgEquiv.restrictNormalHom L (g ^ (Nat.card Gal(L/K) * c)) = 1
      rw [map_pow, pow_mul, pow_card_eq_one', one_pow]
    rw [this]; rfl
  simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply]
  rw [e Φ y hy, e ρ x hx]

end ClassFieldTheory
