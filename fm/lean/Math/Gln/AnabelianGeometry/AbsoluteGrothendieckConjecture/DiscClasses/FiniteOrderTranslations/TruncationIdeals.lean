import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Stability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateDivision
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TorsionTranslation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.QuotientRule

namespace AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ} {r : Fin (m + 1) → ℝ}

def memTruncationIdeal (N : ℤ) (i : ℕ) (g : PS m CC) : Prop :=
  ∀ I : Fin (m + 1) →₀ ℕ, dg I < i → (I 0 : ℤ) < N → coeff I g = 0

theorem transverseDegree_add (I J : Fin (m + 1) →₀ ℕ) : dg (I + J) = dg I + dg J := by
  simp [dg, Finset.sum_add_distrib]

theorem transverseDegree_single_zero (k : ℕ) : dg (Finsupp.single (0 : Fin (m + 1)) k) = 0 := by
  simp [dg]

theorem memTruncationIdeal_mul_left {N : ℤ} {i : ℕ} {g : PS m CC} (u : PS m CC) (hg : memTruncationIdeal N i g) : memTruncationIdeal N i (u * g) := by
  classical
  intro I h1 h2
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have e : x.1 + x.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e1 := transverseDegree_add x.1 x.2
  have e2 : I 0 = x.1 0 + x.2 0 := by rw [← e]; rfl
  rw [e] at e1
  rw [hg x.2 (by omega) (by omega), mul_zero]

theorem memTruncationIdeal_add {N : ℤ} {i : ℕ} {f g : PS m CC} (hf : memTruncationIdeal N i f) (hg : memTruncationIdeal N i g) : memTruncationIdeal N i (f + g) :=
  fun I h1 h2 => by rw [map_add, hf I h1 h2, hg I h1 h2, add_zero]

theorem memTruncationIdeal_sum {N : ℤ} {i : ℕ} {ι : Type} (s : Finset ι) (F : ι → PS m CC) (hF : ∀ x ∈ s, memTruncationIdeal N i (F x)) :
    memTruncationIdeal N i (∑ x ∈ s, F x) :=
  fun I h1 h2 => by rw [map_sum]; exact Finset.sum_eq_zero fun x hx => hF x hx I h1 h2

theorem memTruncationIdeal_X_pow_mul_iff (k : ℕ) {N : ℤ} {i : ℕ} {g : PS m CC} : memTruncationIdeal (k + N) i (X 0 ^ k * g) ↔ memTruncationIdeal N i g := by
  constructor
  · intro hg I h1 h2
    have := hg (Finsupp.single 0 k + I) (by rw [transverseDegree_add, transverseDegree_single_zero]; omega) (by simp; omega)
    rwa [X_pow_eq, coeff_add_monomial_mul, one_mul] at this
  · intro hg I h1 h2
    rw [X_pow_eq, coeff_monomial_mul]
    split_ifs with hle
    · obtain ⟨J, rfl⟩ := exists_add_of_le hle
      rw [transverseDegree_add, transverseDegree_single_zero] at h1
      rw [add_tsub_cancel_left, hg J (by omega) (by simp at h2; omega), mul_zero]
    · rfl

theorem memTruncationIdeal_X_pow_mul (k i : ℕ) (g : PS m CC) : memTruncationIdeal k i (X 0 ^ k * g) := by
  have := (memTruncationIdeal_X_pow_mul_iff k (N := 0) (i := i) (g := g)).mpr fun I _ h2 => by omega
  simpa using this

theorem ord_iff_memTruncationIdeal {x : LeafSeriesFractionField m CC} {B : ℕ} {g : PS m CC} (e : x * sK m CC ^ B = ik g) (a : ℤ) (i : ℕ) :
    Ord x a i ↔ memTruncationIdeal (B + a) i g := by
  refine ⟨?_, fun hg => ⟨B, g, e, hg⟩⟩
  rintro ⟨B', g', e', hg'⟩
  have e1 : X 0 ^ B * g' = X 0 ^ B' * g := toFraction_injective₂ (by
    rw [map_mul, map_mul, map_pow, map_pow, ← fractionCoord_eq_algebraMap_X, ← e, ← e']; ring)
  have h1 := (memTruncationIdeal_X_pow_mul_iff B (N := B' + a) (i := i) (g := g')).mpr hg'
  rw [e1, show (B : ℤ) + (B' + a) = B' + (B + a) by ring] at h1
  exact (memTruncationIdeal_X_pow_mul_iff B').mp h1

open Classical in
def termsWithExponentsIn (S : (Fin (m + 1) →₀ ℕ) → Prop) (g : PS m CC) : PS m CC := fun I => if S I then coeff I g else 0

open Classical in
theorem coeff_termsWithExponentsIn (S : (Fin (m + 1) →₀ ℕ) → Prop) (g : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (termsWithExponentsIn S g) = if S I then coeff I g else 0 := rfl

theorem isRestricted_termsWithExponentsIn (S : (Fin (m + 1) →₀ ℕ) → Prop) {g : PS m CC} (hg : IsRestricted r g) :
    IsRestricted r (termsWithExponentsIn S g) := by
  rw [← isRestricted_abs_iff, IsRestricted] at *
  have h0 : ∀ t : Fin (m + 1) →₀ ℕ, 0 ≤ t.prod (|r| · ^ ·) := fun t => by
    rw [finsupp_prod_pow_eq_prod]; exact prod_pow_multiIndex_nonneg (fun i => abs_nonneg (r i)) t
  refine tendsto_const_nhds.squeeze hg (fun n => mul_nonneg (norm_nonneg _) (h0 n)) fun n => ?_
  refine mul_le_mul_of_nonneg_right ?_ (h0 n)
  rw [coeff_termsWithExponentsIn]; split_ifs <;> simp

theorem isRestricted_of_bounded_support {g : PS m CC} (N : ℕ) (i : ℕ) (hg : ∀ I, coeff I g ≠ 0 → dg I < i ∧ I 0 < N) :
    IsRestricted r g := by
  refine tendsto_nhds_of_eventually_eq ?_
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin (m + 1) => i + N)).subset fun I hI => ?_
  have h1 : coeff I g ≠ 0 := fun h0 => hI (by simp [h0])
  obtain ⟨h2, h3⟩ := hg I h1
  intro j
  refine Fin.cases (by simp; omega) (fun j => ?_) j
  have : I j.succ ≤ dg I := Finset.single_le_sum (f := fun j : Fin m => I j.succ) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
  simp; omega

def transverseDegreeTruncation (i : ℕ) (g : PS m CC) : PS m CC := termsWithExponentsIn (fun I => dg I < i) g

theorem memTruncationIdeal_sub_transverseDegreeTruncation (N : ℤ) (i : ℕ) (g : PS m CC) : memTruncationIdeal N i (g - transverseDegreeTruncation i g) := fun I h1 _ => by
  rw [map_sub, transverseDegreeTruncation, coeff_termsWithExponentsIn, if_pos h1, sub_self]

theorem transverseDegreeTruncation_congr {i : ℕ} {f g : PS m CC} (H : ∀ N, memTruncationIdeal N i (f - g)) : transverseDegreeTruncation i f = transverseDegreeTruncation i g := by
  ext I
  rw [transverseDegreeTruncation, transverseDegreeTruncation, coeff_termsWithExponentsIn, coeff_termsWithExponentsIn]
  split_ifs with h1
  · have := H (I 0 + 1) I h1 (by omega)
    rwa [map_sub, sub_eq_zero] at this
  · rfl

theorem transverseDegreeTruncation_sum (i : ℕ) {ι : Type} (s : Finset ι) (F : ι → PS m CC) :
    transverseDegreeTruncation i (∑ x ∈ s, F x) = ∑ x ∈ s, transverseDegreeTruncation i (F x) := by
  ext I
  simp only [transverseDegreeTruncation, coeff_termsWithExponentsIn, map_sum]
  split_ifs <;> simp

theorem transverseDegreeTruncation_mul (i : ℕ) {u : PS m CC} (hu : ∀ I, dg I ≠ 0 → coeff I u = 0) (g : PS m CC) :
    transverseDegreeTruncation i (u * g) = u * transverseDegreeTruncation i g := by
  classical
  ext I
  rw [transverseDegreeTruncation, coeff_termsWithExponentsIn]
  split_ifs with h1
  · have := memTruncationIdeal_mul_left u (memTruncationIdeal_sub_transverseDegreeTruncation (I 0 + 1) i g) I h1 (by omega)
    rwa [mul_sub, map_sub, sub_eq_zero] at this
  · rw [coeff_mul]
    refine (Finset.sum_eq_zero fun x hx => ?_).symm
    have e1 := transverseDegree_add x.1 x.2
    rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hx] at e1
    by_cases h2 : dg x.1 = 0
    · rw [transverseDegreeTruncation, coeff_termsWithExponentsIn, if_neg (by omega), mul_zero]
    · rw [hu _ h2, zero_mul]
end
end AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
