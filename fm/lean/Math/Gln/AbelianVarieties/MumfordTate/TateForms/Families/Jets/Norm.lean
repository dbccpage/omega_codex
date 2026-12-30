import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.LyingOver

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem exists_nat_mul_mem_towerRing (h : Std Φ K l) (X : Tow Φ K N) {f} (hf : f ∈ TowerJetSubring X) : ∃ m : ℕ, m ≠ 0 ∧ (m : BaseFunction Φ) * f ∈ X.S := by
  haveI := h.fin
  unfold TowerJetSubring at hf
  induction hf using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨r, rfl⟩
    · exact ⟨1, one_ne_zero, by rw [Nat.cast_one, one_mul]; exact hx⟩
    · have hQ : IsAlgebraic ℚ (r : ℂ) :=
        ((IsIntegral.of_finite ℚ r).map (IsScalarTower.toAlgHom ℚ K ℂ)).isAlgebraic
      have hZ : IsAlgebraic ℤ (r : ℂ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hQ
      refine ⟨Algebra.natDenominator (r : ℂ), hZ.natDenominator_ne_zero, ?_⟩
      have hi := Algebra.isIntegral_natDenominator_smul (r : ℂ)
      rw [nsmul_eq_mul] at hi
      have hc : ((Algebra.natDenominator (r : ℂ) : ℂ) * r) ∈ IntegersAwayFrom₂ K 1 :=
        mem_localizedIntegers_one_iff.2 ⟨mul_mem (natCast_mem K _) r.2, hi⟩
      have e : ((Algebra.natDenominator (r : ℂ) : ℕ) : BaseFunction Φ) * (fun _ => (r : ℂ)) =
          fun _ => (Algebra.natDenominator (r : ℂ) : ℂ) * r := by
        funext τ; simp
      rw [e]
      exact X.le (pol_le (Subring.subset_closure (.inl ⟨_, hc, rfl⟩)))
  | zero => exact ⟨1, one_ne_zero, by rw [mul_zero]; exact zero_mem _⟩
  | one => exact ⟨1, one_ne_zero, by rw [mul_one, Nat.cast_one]; exact one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha0, ha⟩ := hx
    obtain ⟨b, hb0, hb⟩ := hy
    refine ⟨a * b, mul_ne_zero ha0 hb0, ?_⟩
    have e : ((a * b : ℕ) : BaseFunction Φ) * (x + y) = (b : BaseFunction Φ) * ((a : BaseFunction Φ) * x) + (a : BaseFunction Φ) * ((b : BaseFunction Φ) * y) := by
      push_cast; ring
    rw [e]
    exact add_mem (mul_mem (natCast_mem _ _) ha) (mul_mem (natCast_mem _ _) hb)
  | neg x _ hx =>
    obtain ⟨a, ha0, ha⟩ := hx
    exact ⟨a, ha0, by rw [mul_neg]; exact neg_mem ha⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha0, ha⟩ := hx
    obtain ⟨b, hb0, hb⟩ := hy
    refine ⟨a * b, mul_ne_zero ha0 hb0, ?_⟩
    have e : ((a * b : ℕ) : BaseFunction Φ) * (x * y) = ((a : BaseFunction Φ) * x) * ((b : BaseFunction Φ) * y) := by
      push_cast; ring
    rw [e]
    exact mul_mem ha hb

def lujno_ι (K : IntermediateField ℚ ℂ) : IntegersAwayFrom₂ K 1 →+* K where
  toFun x := ⟨x.1, (mem_localizedIntegers_one_iff.1 x.2).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem bd_pol (h : Std Φ K l) : ∃ q : MvPolynomial (Fin n) K, ∀ τ : Φ.T, bd Φ τ = MvPolynomial.aeval (Φ.y τ) q := by
  have hb : bd Φ ∈ (pol Φ K).range := by rw [pol_range]; exact bd_mem_polynomialRing h
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 hb
  refine ⟨P.map (lujno_ι K), fun τ => ?_⟩
  rw [← hP, polynomialFunction_apply, MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map] <;> rfl

def polynomialToFunctionHom (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) : MvPolynomial (Fin n) K →+* BaseFunction Φ :=
  MvPolynomial.eval₂Hom ((cst Φ).comp (algebraMap K ℂ)) (yy Φ)

theorem polynomialToFunctionHom_apply (P : MvPolynomial (Fin n) K) (τ : Φ.T) :
    polynomialToFunctionHom Φ K P τ = MvPolynomial.aeval (Φ.y τ) P := by
  have e : (Pi.evalRingHom (fun _ : Φ.T => ℂ) τ).comp (polynomialToFunctionHom Φ K) =
      (MvPolynomial.aeval (Φ.y τ) : MvPolynomial (Fin n) K →ₐ[K] ℂ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [polynomialToFunctionHom, cst] <;> rfl
    · intro i; simp [polynomialToFunctionHom, yy]
  exact RingHom.congr_fun e P

theorem denominator_mem_range_polynomialToFunctionHom (h : Std Φ K l) : bd Φ ∈ (polynomialToFunctionHom Φ K).range := by
  obtain ⟨q, hq⟩ := bd_pol h
  exact ⟨q, funext fun τ => by rw [polynomialToFunctionHom_apply, hq]⟩

def localizedPolynomialSubring (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) : Subring (BaseFunction Φ) :=
  Subring.closure (Set.range (polynomialToFunctionHom Φ K) ∪ {(bd Φ)⁻¹})

theorem polynomialToFunctionHom_mem_localized (P : MvPolynomial (Fin n) K) : polynomialToFunctionHom Φ K P ∈ localizedPolynomialSubring Φ K :=
  Subring.subset_closure (.inl ⟨P, rfl⟩)

theorem inv_denominator_mem_localizedPolynomialSubring : (bd Φ)⁻¹ ∈ localizedPolynomialSubring Φ K := Subring.subset_closure (.inr rfl)

theorem polynomialToFunctionHom_C (c : K) : polynomialToFunctionHom Φ K (MvPolynomial.C c) = fun _ => (c : ℂ) := by
  funext τ; rw [polynomialToFunctionHom_apply, MvPolynomial.aeval_C] <;> rfl

theorem polynomialToFunctionHom_X (i : Fin n) : polynomialToFunctionHom Φ K (MvPolynomial.X i) = yy Φ i := by
  funext τ; rw [polynomialToFunctionHom_apply, MvPolynomial.aeval_X] <;> rfl

theorem exists_denominator_pow_mul_mem_range (h : Std Φ K l) {r : BaseFunction Φ} (hr : r ∈ localizedPolynomialSubring Φ K) : ∃ k : ℕ, bd Φ ^ k * r ∈ (polynomialToFunctionHom Φ K).range := by
  have hB := denominator_mem_range_polynomialToFunctionHom h
  unfold localizedPolynomialSubring at hr
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨P, rfl⟩ | hx
    · exact ⟨0, by rw [pow_zero, one_mul]; exact RingHom.mem_range_self _ P⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨1, ?_⟩
      have e : bd Φ ^ 1 * (bd Φ)⁻¹ = 1 := by
        funext τ; simp [bd_ne h.fam τ]
      rw [e]; exact one_mem _
  | zero => exact ⟨0, by rw [mul_zero]; exact zero_mem _⟩
  | one => exact ⟨0, by rw [pow_zero, one_mul]; exact one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have e : bd Φ ^ (a + b) * (x + y) = bd Φ ^ b * (bd Φ ^ a * x) + bd Φ ^ a * (bd Φ ^ b * y) := by ring
    rw [e]
    exact add_mem (mul_mem (pow_mem hB _) ha) (mul_mem (pow_mem hB _) hb)
  | neg x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, by rw [mul_neg]; exact neg_mem ha⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have e : bd Φ ^ (a + b) * (x * y) = (bd Φ ^ a * x) * (bd Φ ^ b * y) := by ring
    rw [e]
    exact mul_mem ha hb

theorem polynomialSubring_le_localizedPolynomialSubring : Pol Φ K ≤ localizedPolynomialSubring Φ K := by
  rw [Pol, Subring.closure_le]
  rintro f (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
  · have := polynomialToFunctionHom_mem_localized (Φ := Φ) (MvPolynomial.C (⟨c, (mem_localizedIntegers_one_iff.1 hc).1⟩ : K))
    rw [polynomialToFunctionHom_C] at this
    exact this
  · rw [← polynomialToFunctionHom_X]; exact polynomialToFunctionHom_mem_localized _

theorem localizedPolynomialSubring_le_jetRing (X : Tow Φ K N) : localizedPolynomialSubring Φ K ≤ TowerJetSubring X := by
  rw [localizedPolynomialSubring, Subring.closure_le]
  rintro f (⟨P, rfl⟩ | hf)
  · induction P using MvPolynomial.induction_on with
    | C a => rw [polynomialToFunctionHom_C]; exact Subring.subset_closure (.inr ⟨a, rfl⟩)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, polynomialToFunctionHom_X]
      exact mul_mem hp (Subring.subset_closure (.inl (X.y i).2))
  · rw [Set.mem_singleton_iff] at hf
    subst hf
    exact Subring.subset_closure (.inl (X.le (Subring.subset_closure (.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))

theorem isIntegral_of_subring_le₂ {F : Type} [CommRing F] {S T : Subring F} (hST : S ≤ T) {x : F} (hx : IsIntegral S x) :
    IsIntegral T x := by
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨p.map (Subring.inclusion hST), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact he

theorem isIntegral_localized_of_mem_jetRing (h : Std Φ K l) (X : Tow Φ K N) {f : BaseFunction Φ} (hf : f ∈ TowerJetSubring X) : IsIntegral (localizedPolynomialSubring Φ K) f := by
  have hS : TowerJetSubring X ≤ (integralClosure (localizedPolynomialSubring Φ K) (BaseFunction Φ)).toSubring := by
    rw [TowerJetSubring, Subring.closure_le]
    rintro x (hx | ⟨r, rfl⟩)
    · obtain ⟨s, hs⟩ := int_clear h (X.int x hx)
      have hs' := isIntegral_of_subring_le₂ polynomialSubring_le_localizedPolynomialSubring hs
      have e : x = (bd Φ)⁻¹ ^ s * (bd Φ ^ s * x) := by
        funext τ
        simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply]
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (bd_ne h.fam τ), one_pow, one_mul]
      have hi : IsIntegral (localizedPolynomialSubring Φ K) (bd Φ)⁻¹ := isIntegral_algebraMap (x := (⟨_, inv_denominator_mem_localizedPolynomialSubring⟩ : localizedPolynomialSubring Φ K))
      show x ∈ integralClosure _ _
      rw [mem_integralClosure_iff, e]
      exact (hi.pow s).mul hs'
    · show _ ∈ integralClosure _ _
      have := isIntegral_algebraMap (R := localizedPolynomialSubring Φ K) (A := BaseFunction Φ) (x := ⟨_, polynomialToFunctionHom_mem_localized (MvPolynomial.C r)⟩)
      rw [mem_integralClosure_iff]
      convert this using 1
      exact (polynomialToFunctionHom_C r).symm
  exact (mem_integralClosure_iff _ _).1 (hS hf)

theorem denominator_mem_localizedPolynomialSubring (h : Std Φ K l) : bd Φ ∈ localizedPolynomialSubring Φ K := by
  obtain ⟨qb, hqb⟩ := RingHom.mem_range.1 (denominator_mem_range_polynomialToFunctionHom h)
  rw [← hqb]; exact polynomialToFunctionHom_mem_localized qb

theorem exists_mul_eq_polynomial_of_localized (h : Std Φ K l) (X : Tow Φ K N) (z : Φ.T) (f₀ : X.S) {r : BaseFunction Φ} (hr : r ∈ localizedPolynomialSubring Φ K)
    (a : TowerJetSubring X) (ha : a.1 * f₀.1 = r) (hrz : r z ≠ 0) :
    ∃ q : MvPolynomial (Fin n) K, MvPolynomial.aeval (Φ.y z) q ≠ 0 ∧ ∃ f' : X.S, ∀ τ : Φ.T, (f₀.1 * f'.1) τ = MvPolynomial.aeval (Φ.y τ) q := by
  obtain ⟨k, hk⟩ := exists_denominator_pow_mul_mem_range h hr
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 hk
  have hmem : a.1 * bd Φ ^ k ∈ TowerJetSubring X := mul_mem a.2 (pow_mem (localizedPolynomialSubring_le_jetRing X (denominator_mem_localizedPolynomialSubring h)) k)
  obtain ⟨m, hm0, hm⟩ := exists_nat_mul_mem_towerRing h X hmem
  refine ⟨MvPolynomial.C (m : K) * P, ?_, ⟨_, hm⟩, fun τ => ?_⟩
  · rw [map_mul, MvPolynomial.aeval_C, ← polynomialToFunctionHom_apply, hP]
    simp only [Pi.mul_apply, Pi.pow_apply]
    exact mul_ne_zero (by simpa using hm0) (mul_ne_zero (pow_ne_zero _ (bd_ne h.fam z)) hrz)
  · rw [map_mul, MvPolynomial.aeval_C, ← polynomialToFunctionHom_apply, hP, ← ha]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, map_natCast]
    ring

theorem towerRing_le_jetRing (X : Tow Φ K N) : X.S ≤ TowerJetSubring X := fun _ hx => Subring.subset_closure (.inl hx)

theorem exists_liesOverAndFixes_map_eq_zero (h : Std Φ K l) (X : Tow Φ K N) (z : Φ.T) (f₀ : X.S)
    (hI : ∀ r ∈ localizedPolynomialSubring Φ K, ∀ a : TowerJetSubring X, a.1 * f₀.1 = r → r z = 0) : ∃ φ, LiesOverAndFixes X z φ ∧ φ f₀ = 0 := by
  obtain ⟨φ, h0, hφ⟩ := exists_ringHom_lying_over_subring (localizedPolynomialSubring Φ K) X.S (Pi.evalRingHom (fun _ => ℂ) z) f₀ (fun x hx => isIntegral_localized_of_mem_jetRing h X (Subring.subset_closure (.inl hx)))
    fun r hr a ha e => hI r hr ⟨a, (Subring.closure_le (t := TowerJetSubring X)).2 (Set.union_subset (localizedPolynomialSubring_le_jetRing X) fun x hx => Subring.subset_closure (.inl hx)) ha⟩ e
  refine ⟨φ, ⟨fun i => hφ _ (polynomialSubring_le_localizedPolynomialSubring (coordinate_mem_polynomialFunctions i)), fun f r hf hr => (hφ _ ?_).trans (congrFun hf z)⟩, h0⟩
  have := polynomialToFunctionHom_mem_localized (Φ := Φ) (MvPolynomial.C (⟨r, hr⟩ : K))
  rw [polynomialToFunctionHom_C] at this
  exact hf ▸ this

theorem exists_mul_eq_nonvanishing_polynomial (h : Std Φ K l) (X : Tow Φ K N) (z : Φ.T) (hz : Φ.fld z ≤ K) (f₀ : X.S) (H : ∀ φ, LiesOverAndFixes X z φ → φ f₀ ≠ 0) :
    ∃ q : MvPolynomial (Fin n) K, MvPolynomial.aeval (Φ.y z) q ≠ 0 ∧ ∃ f' : X.S, ∀ τ : Φ.T, (f₀.1 * f'.1) τ = MvPolynomial.aeval (Φ.y τ) q := by
  by_contra hno
  obtain ⟨φ, hJ, h0⟩ := exists_liesOverAndFixes_map_eq_zero h X z f₀ fun r hr a ha => by
    by_contra hrz
    exact hno (exists_mul_eq_polynomial_of_localized h X z f₀ hr a ha hrz)
  exact H φ hJ h0
end MumfordTateTateForms.LU
