import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.DeterminantCongruence
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.IteratedDifferences
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.UnramifiedCoefficients
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.FiniteLevel
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius MonoidAlgebra PadicSections.G.LengthDerivation PadicSections.G.AugmentationDecomposition PadicSections.G.TraceCharacterCongruence
namespace PadicSections.G.FrobeniusOnCommutators
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] {si : O ≃+* O} {G : Type} [Group G]
theorem den [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] (s : Set (PadicAlgCl l)) (hs : s.Finite) :
    ∃ b : ℕ, ∀ x ∈ s, (l : O) ^ b • x ∈ integralClosure O (PadicAlgCl l) := by
  have := IsLocalization.isAlgebraic ℚ_[l] (nonZeroDivisors ℤ_[l])
  have := Algebra.IsAlgebraic.trans ℤ_[l] ℚ_[l] (PadicAlgCl l)
  obtain ⟨y, hy, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ_[l] hs.toFinset
  refine ⟨y.valuation, fun x hx => ?_⟩
  have h1 := (h x (hs.mem_toFinset.2 hx)).smul ((PadicInt.unitCoeff hy)⁻¹ : ℤ_[l]ˣ).1
  have h2 : ((PadicInt.unitCoeff hy)⁻¹ : ℤ_[l]ˣ).1 * y = (l : ℤ_[l]) ^ y.valuation := by
    rw [Units.inv_mul_eq_iff_eq_mul]; exact PadicInt.unitCoeff_spec hy
  rw [smul_smul, h2, ← algebraMap_smul O, map_pow, map_natCast] at h1
  exact h1.tower_top
theorem dv (hU : IsUnramifiedWithFrobenius l O si) [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] (N : ℕ) : ∀ (a : O), ∀ x ∈ integralClosure O (PadicAlgCl l),
    algebraMap O _ a = (l : O) ^ N • x → (l : O) ^ N ∣ a := by
  have hi := UnramifiedCoefficients.inj hU
  have hm := hU.2.2.2.1
  induction N with
  | zero => simp
  | succ N ih =>
    intro a x hx h
    obtain ⟨a, rfl⟩ := ih a ((l : O) • x) (Subalgebra.smul_mem _ hx _) (by rw [h, smul_smul, pow_succ])
    rw [pow_succ]
    apply mul_dvd_mul_left
    have h0 : (l : PadicAlgCl l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, pow_succ, mul_assoc] at h
    have h1 := mul_left_cancel₀ (pow_ne_zero _ h0) h
    by_contra hn
    obtain ⟨b, c, hc, e⟩ := hm.exists_inv (mt Ideal.mem_span_singleton.1 hn)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hc
    have := (algebraMap_isIntegral_iff.2 (inferInstance : Algebra.IsIntegral O (integralClosure O (PadicAlgCl l)))).isLocalHom
      fun u v huv => hi (congrArg Subtype.val huv)
    refine hm.ne_top (Ideal.span_singleton_eq_top.2 (this.map_nonunit _ (IsUnit.of_mul_eq_one (b • ⟨x, hx⟩ + algebraMap _ _ c) (Subtype.ext ?_))))
    have e' := congrArg (algebraMap O (PadicAlgCl l)) e
    rw [map_add, map_mul, map_mul, h1, map_natCast, map_one] at e'
    show algebraMap O _ (l : O) * (b • x + algebraMap O _ c) = 1
    rw [← e', Algebra.smul_def, map_natCast]; ring
theorem stp {R : Type} [Ring R] [Algebra O R] (t : O) (y : R) (n : ℕ) : ∃ w, (1 + t • y) ^ n = 1 + (n * t) • y + (t * t) • w := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w, h⟩ := ih
    refine ⟨w + (n : O) • (y * y) + t • (w * y), ?_⟩
    rw [pow_succ, h]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, Nat.cast_succ]
    module
theorem uni (hU : IsUnramifiedWithFrobenius l O si) [Finite G] (P : Subgroup G) (hP : IsPGroup l P) : ∃ e, ∀ u : MonoidAlgebra O G, (∀ g ∈ u.coeff.support, g ∈ P) →
    (u.coeff.sum fun _ c => c) = 1 → ∀ i, ∃ y, u ^ l ^ (e + i) = 1 + (l : O) ^ (i + 1) • y := by
  have := hU.2.1
  let I : Ideal (MonoidAlgebra O G) :=
    { carrier := {t | ∃ y, t = (l : O) ^ 1 • y}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp⟩
      smul_mem' := by rintro a _ ⟨b, rfl⟩; exact ⟨a * b, by simp⟩ }
  have : I.IsTwoSided := ⟨by rintro _ b ⟨a, rfl⟩; exact ⟨a * b, by simp⟩⟩
  have hc : ∀ x : _ ⧸ I, l ^ 1 • x = 0 := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨x, by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]⟩
  let π := Ideal.Quotient.mkₐ O I
  let m : G →* (_ ⧸ I)ˣ := ((π : _ →* _).comp (of O G)).toHomUnits
  obtain ⟨n, hn⟩ := GroupRingUnitsFiniteLevel.nil (O := O) hP 1 hc (m.comp P.subtype)
  refine ⟨n + 1, fun u hu h1 i => ?_⟩
  induction i with
  | zero =>
    have h2 : π u - 1 ∈ AugmentationPower O (m.comp P.subtype) 1 := by
      have : π u - 1 = ∑ g ∈ u.coeff.support, u.coeff g • (π (single g 1) - 1) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, ← Finset.sum_smul, smul_single', mul_one]
        rw [show ∑ g ∈ u.coeff.support, u.coeff g = 1 from h1, one_smul, show ∑ g ∈ u.coeff.support, single g (u.coeff g) = u from sum_coeff_single u]
      rw [this]
      exact sum_mem fun g hg => Submodule.smul_mem _ _ (gen_mem (m.comp P.subtype) ⟨g, hu g hg⟩)
    have h3 := IteratedDifferences.pow_mem_augmentationPower h2 n
    rw [hn, Submodule.mem_bot] at h3
    have h4 := GroupRingUnitsFiniteLevel.unip (l := l) 1 n (by simpa using hc 1) _ h3
    rw [add_sub_cancel, ← map_pow, ← map_one π] at h4
    obtain ⟨y, hy⟩ := Ideal.Quotient.eq.1 h4
    exact ⟨y, eq_add_of_sub_eq' hy⟩
  | succ i ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨w, hw⟩ := stp ((l : O) ^ (i + 1)) y l
    exact ⟨y + (l : O) ^ i • w, by rw [← add_assoc, pow_succ l, pow_mul, hy, hw]; module⟩
theorem groupRingFrobenius_smul (N : ℕ) (c : O) (z : MonoidAlgebra O G) : MonoidAlgebraFrobeniusPower O si N (c • z) = si c • MonoidAlgebraFrobeniusPower O si N z := by
  induction z using induction_linear with
  | zero => simp [MonoidAlgebraFrobeniusPower]
  | add a b ha hb => rw [smul_add, groupRingFrobenius_add, groupRingFrobenius_add, ha, hb, smul_add]
  | single g a => simp [groupRingFrobenius_single]
theorem ph_mem_cm (N : ℕ) {z : MonoidAlgebra O G} (hz : z ∈ CommutatorSubmodule O (MonoidAlgebra O G)) : MonoidAlgebraFrobeniusPower O si N z ∈ CommutatorSubmodule O (MonoidAlgebra O G) := by
  let Φ : MonoidAlgebra O G →+ MonoidAlgebra O G := AddMonoidHom.mk' (MonoidAlgebraFrobeniusPower O si N) (groupRingFrobenius_add si N)
  show Φ z ∈ _
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [show Φ (c • a) = si c • Φ a from groupRingFrobenius_smul N c a]; exact Submodule.smul_mem _ _ ha
  | mem z hz =>
    obtain ⟨a, b, rfl⟩ := hz
    induction a using induction_linear with
    | zero => simp
    | add a a' ha ha' => rw [add_mul, mul_add, add_sub_add_comm, map_add]; exact add_mem ha ha'
    | single x c =>
      induction b using induction_linear with
      | zero => simp
      | add a a' ha ha' => rw [add_mul, mul_add, add_sub_add_comm, map_add]; exact add_mem ha ha'
      | single y d =>
        refine Submodule.subset_span ⟨single (x * (y * x) ^ N) (si (c * d)), single x⁻¹ 1, ?_⟩
        simp only [map_sub, single_mul_single, Φ, AddMonoidHom.mk'_apply, groupRingFrobenius_single, mul_comm d c, ← conj_pow]
        simp [mul_assoc]
end PadicSections.G.FrobeniusOnCommutators
