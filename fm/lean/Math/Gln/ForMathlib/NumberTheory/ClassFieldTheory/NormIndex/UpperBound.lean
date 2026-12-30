import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Density.Equidistribution
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormGroup

noncomputable section
namespace ClassFieldTheory
open NumberField Filter AlgebraicNumberTheory
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem relIndex_normGroup_le_finrank [IsGalois K L] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : (normGroup L m).relIndex (coprimeIdeals m) ≤ Module.finrank K L := by
  have hfin := (relIndex_normGroup_le_and_ne_zero (L := L) m m hm dvd_rfl).2
  let N : Subgroup (coprimeIdeals m) := (normGroup L m).subgroupOf (coprimeIdeals m)
  have : N.FiniteIndex := ⟨hfin⟩
  have : Finite (coprimeIdeals m ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨φ, key⟩ := exists_idealLift_eq (QuotientGroup.mk' N)
  have hP : rayIdeals m ≤ (idealLift φ).ker := fun d hd => by
    rw [MonoidHom.mem_ker, key d (rayIdeals_le_coprimeIdeals m hd), QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_sup_left (S := rayIdeals m) hd
  have honto : (coprimeIdeals m).map (idealLift φ) = ⊤ := eq_top_iff.mpr fun g _ => by
    obtain ⟨⟨d, hd⟩, rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨d, hd, key d hd⟩
  obtain ⟨C, hC⟩ := card_mul_re_primeSum_le_logPole_add m φ hm hP honto
  have hsplit : ∀ᶠ v : NonzeroPrime K in cofinite,
      (Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v (1 : Gal(L/K))) ↔ (¬ v.asIdeal ∣ m ∧ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v (1 : Gal(L/K))) :=
    (eventually_cofinite_not_asIdeal_dvd m hm).mono fun v hv => by simp [hv]
  obtain ⟨B, hB⟩ := BoundedNearOne.exists_abs_re_le (HasBoundedErrorDensity.congr _ _ _ hsplit hasBoundedErrorDensity_split)
  have hsub : ∀ v : NonzeroPrime K, (¬ v.asIdeal ∣ m ∧ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v (1 : Gal(L/K))) → InClass m φ 1 v :=
    fun v ⟨hv, hu, hf⟩ => ⟨hv, by
      rw [← idealLift_ofPrime φ, key _ (ofPrime_mem_coprimeIdeals m v hv), QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ofPrime_mem_normGroup_of_isFrobeniusAbove_one m v hv hu hf⟩
  have hpos : (0 : ℝ) < Module.finrank K L := by exact_mod_cast Module.finrank_pos
  have hle : (Nat.card (coprimeIdeals m ⧸ N) : ℝ) / Module.finrank K L - 1 ≤ 0 :=
    nonpos_of_mul_logPole_le (C := C + Nat.card (coprimeIdeals m ⧸ N) * B) (by
      filter_upwards [self_mem_nhdsWithin, hC, hB] with s hs h1 h2
      have h3 := re_primeSum_primeIndicator_mono _ _ hsub s hs
      rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h2
      have h4 : (Nat.card (coprimeIdeals m ⧸ N) : ℝ) * (1 / Module.finrank K L * logPole s - B)
          ≤ Nat.card (coprimeIdeals m ⧸ N) * (primeSum (primeIndicator (InClass m φ 1)) s).re :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have h5 : (Nat.card (coprimeIdeals m ⧸ N) : ℝ) * (1 / Module.finrank K L * logPole s - B)
          = (Nat.card (coprimeIdeals m ⧸ N) : ℝ) / Module.finrank K L * logPole s - Nat.card (coprimeIdeals m ⧸ N) * B := by ring
      linarith)
  rw [sub_nonpos, div_le_one hpos] at hle
  exact_mod_cast hle

end ClassFieldTheory
