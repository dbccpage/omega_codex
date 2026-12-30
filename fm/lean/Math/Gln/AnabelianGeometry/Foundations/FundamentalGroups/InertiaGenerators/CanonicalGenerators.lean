import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerators.CyclicClosure
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.Powers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.CanonicalGenerator

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalInertiaGenerators

open B FrattiniFrame CyclicSubgroupClosure

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem val_one_of {W : towerPlace k L A l S} {a : twT k L A l S} (h : W.1.valuation (a - 1) < 1) :
    W.1.valuation a = 1 :=
  valuation_eq_one_of_sub_lt_one₂ W.1 (map_one _) h

theorem near_mul {W : towerPlace k L A l S} {y : twT k L A l S} (hy : y ≠ 0) {x1 x2 : towerGaloisGroup₂ k L A l S}
    (h1s : x1 ∈ twStab W) (h1 : W.1.valuation (x1 y / y - 1) < 1)
    (h2 : W.1.valuation (x2 y / y - 1) < 1) : W.1.valuation ((x1 * x2) y / y - 1) < 1 := by
  have e1 : (x1 * x2) y / y = x1 (x2 y / y) * (x1 y / y) := by
    rw [AlgEquiv.mul_apply, map_div₀]
    field_simp
    rw [mul_div_cancel_right₀ _ (fun h0 => hy (x1.injective (h0.trans (map_zero x1).symm)))]
  have e2 : x1 (x2 y / y) - 1 = x1 (x2 y / y - 1) := by rw [map_sub, map_one]
  have h3 : W.1.valuation (x1 (x2 y / y) - 1) < 1 := by
    rw [e2]; exact (valuation_aut_lt_one_iff₂ W.1 ⊤ x1 (fun x _ => h1s x) (IntermediateField.mem_top)).2 h2
  rw [e1, show (1 : twT k L A l S) = 1 * 1 by rw [one_mul]]
  exact valuation_mul_sub_mul_units_lt_one W.1 (map_one _) (map_one _) h3 h1

theorem near_inv {W : towerPlace k L A l S} {y : twT k L A l S} (hy : y ≠ 0) {x : towerGaloisGroup₂ k L A l S}
    (hs : x ∈ twStab W) (h : W.1.valuation (x y / y - 1) < 1) :
    W.1.valuation (x⁻¹ y / y - 1) < 1 := by
  have ha := val_one_of h
  have hxy : x y ≠ 0 := fun h0 => hy (x.injective (h0.trans (map_zero x).symm))
  have e : x (x⁻¹ y / y - 1) = (1 - x y / y) / (x y / y) := by
    rw [map_sub, map_div₀, map_one, show x (x⁻¹ y) = y from by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]]
    field_simp
  have h2 : W.1.valuation (x (x⁻¹ y / y - 1)) < 1 := by
    rw [e, map_div₀, ha, div_one, Valuation.map_sub_swap]; exact h
  exact (valuation_aut_lt_one_iff₂ W.1 ⊤ x (fun z _ => hs z) (IntermediateField.mem_top)).1 h2

def oneUnitMovingSubgroup (W : towerPlace k L A l S) (y : twT k L A l S) (hy : y ≠ 0) : Subgroup (towerGaloisGroup₂ k L A l S) where
  carrier := {x | x ∈ twStab W ∧ W.1.valuation (x y / y - 1) < 1}
  one_mem' := ⟨(twStab W).one_mem, by simp [div_self hy]⟩
  mul_mem' := fun {a c} ha hc => ⟨(twStab W).mul_mem ha.1 hc.1, near_mul hy ha.1 ha.2 hc.2⟩
  inv_mem' := fun {a} ha => ⟨(twStab W).inv_mem ha.1, near_inv hy ha.1 ha.2⟩

theorem mul_ratio {y : twT k L A l S} (hy : y ≠ 0) (x1 x2 : towerGaloisGroup₂ k L A l S) :
    (x1 * x2) y / y = x1 (x2 y / y) * (x1 y / y) := by
  rw [AlgEquiv.mul_apply, map_div₀]
  field_simp
  rw [mul_div_cancel_right₀ _ (fun h0 => hy (x1.injective (h0.trans (map_zero x1).symm)))]

theorem preimage_open (hA : Algebra.IsAlgebraic L A) (y : twT k L A l S) (P : twT k L A l S → Prop) :
    IsOpen {x : towerGaloisGroup₂ k L A l S | P (x y)} := by
  have hyi : IsIntegral L y :=
    (IntermediateField.isIntegral_iff).2 ((hA.isAlgebraic (y : A)).isIntegral)
  let E : IntermediateField L (twT k L A l S) := IntermediateField.adjoin L {y}
  have : FiniteDimensional L E := IntermediateField.adjoin.finiteDimensional hyi
  have hyE : y ∈ E := IntermediateField.subset_adjoin L {y} (Set.mem_singleton y)
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨(fun g => x * g) '' (E.fixingSubgroup : Set (towerGaloisGroup₂ k L A l S)), ?_, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    have : h y = y := (IntermediateField.mem_fixingSubgroup_iff E h).1 hh y hyE
    show P ((x * h) y)
    rw [AlgEquiv.mul_apply, this]; exact hx
  · exact (Homeomorph.mulLeft x).isOpenMap _ (IntermediateField.fixingSubgroup_isOpen E)
  · exact ⟨1, E.fixingSubgroup.one_mem, mul_one x⟩

theorem isClosed_oneUnitMovingSubgroup (hA : Algebra.IsAlgebraic L A) (W : towerPlace k L A l S) {y : twT k L A l S}
    (hy : y ≠ 0) (hcl : IsClosed (twStab W : Set (towerGaloisGroup₂ k L A l S))) :
    IsClosed (oneUnitMovingSubgroup W y hy : Set (towerGaloisGroup₂ k L A l S)) := by
  have h2 : IsClosed {x : towerGaloisGroup₂ k L A l S | W.1.valuation (x y / y - 1) < 1} := by
    rw [← isOpen_compl_iff]
    exact preimage_open hA y (fun a => ¬ W.1.valuation (a / y - 1) < 1)
  exact hcl.inter h2

abbrev cst (ze : k) (m : ℤ) : twT k L A l S := algebraMap L (twT k L A l S) (algebraMap k L ze) ^ m

theorem cst_pow (ze : k) (m : ℤ) (j : ℕ) : (cst (l := l) (S := S) (A := A) ze m) ^ j = cst ze (m * j) := by
  unfold cst; rw [← zpow_natCast, ← zpow_mul]

theorem cst_one (ze : k) : cst (l := l) (S := S) (A := A) ze 1 = algebraMap L _ (algebraMap k L ze) := by
  unfold cst; rw [zpow_one]

variable (hA : Algebra.IsAlgebraic L A) {b : ℕ} {ze : k} (hze : IsPrimitiveRoot ze (l ^ b))
  (hl : 0 < l) {W : towerPlace k L A l S} {cw : towerGaloisGroup₂ k L A l S} (hcw : IsCanonicalGeneratorAtLevel l b ze W cw)
  (hst : twStab W = zc cw)
include hA hze hl hcw hst

theorem zeta_ne_zero₄ : ze ≠ 0 := hze.ne_zero (pow_ne_zero _ hl.ne')

theorem valuation_apply_div_sub_one_lt_one {x : towerGaloisGroup₂ k L A l S} (hx : x ∈ zc (cw ^ (l ^ b))) (V : HPlace k L)
    (hV : W.1.comap (algebraMap L _) = V.1) (t : L) (ht : IsUnif V t) (m : ℤ) (y : twT k L A l S)
    (hy0 : y ≠ 0) (hv : W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-m)) = 1) :
    W.1.valuation (x y / y - 1) < 1 := by
  have hz0 := zeta_ne_zero₄ hA hze hl hcw hst
  have h1 := hcw.2 V hV t ht m y hy0 hv
  have h2 := StabilizerPowerConstants.valuation_pow_smul_div_sub_pow_lt_one W cw hcw.1 hy0 (StabilizerPowerConstants.const_unit W hz0 m) (StabilizerPowerConstants.const_fix cw ze m) h1 (l ^ b)
  have hp : (algebraMap L (twT k L A l S) (algebraMap k L ze) ^ m) ^ (l ^ b) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← map_pow, ← map_pow,
      hze.pow_eq_one, map_one, map_one, one_zpow]
  rw [hp] at h2
  have hcl : IsClosed (twStab W : Set (towerGaloisGroup₂ k L A l S)) := by rw [hst]; exact isClosed_zc cw
  have hmem : cw ^ (l ^ b) ∈ oneUnitMovingSubgroup W y hy0 := ⟨(twStab W).pow_mem hcw.1 _, h2⟩
  exact (zc_le_of_isClosed_of_mem (isClosed_oneUnitMovingSubgroup hA W hy0 hcl) hmem hx).2

theorem mem_stabiliser_of_mem_cyclicClosure_pow {z : towerGaloisGroup₂ k L A l S} (hz : z ∈ zc (cw ^ (l ^ b))) : z ∈ twStab W := by
  rw [hst]; exact zc_le_of_isClosed_of_mem (isClosed_zc cw) (Subgroup.pow_mem _ (mem_cyclicClosure_self cw) _) hz

theorem canonicalGenerator_of_mem_coset {si : towerGaloisGroup₂ k L A l S} (h : ∃ z ∈ zc (cw ^ (l ^ b)), si = cw * z) :
    IsCanonicalGeneratorAtLevel l b ze W si := by
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨(twStab W).mul_mem hcw.1 (mem_stabiliser_of_mem_cyclicClosure_pow hA hze hl hcw hst hz), fun V hV t ht m y hy0 hv => ?_⟩
  have h1 := hcw.2 V hV t ht m y hy0 hv
  have h2 := valuation_apply_div_sub_one_lt_one hA hze hl hcw hst hz V hV t ht m y hy0 hv
  have e2 : cw (z y / y) - 1 = cw (z y / y - 1) := by rw [map_sub, map_one]
  have h3 : W.1.valuation (cw (z y / y) - 1) < 1 := by
    rw [e2]; exact (valuation_aut_lt_one_iff₂ W.1 ⊤ cw (fun x _ => hcw.1 x) (IntermediateField.mem_top)).2 h2
  rw [mul_ratio hy0, ← one_mul (algebraMap L (twT k L A l S) (algebraMap k L ze) ^ m)]
  exact valuation_mul_sub_mul_units_lt_one W.1 (map_one _) (StabilizerPowerConstants.const_unit W (zeta_ne_zero₄ hA hze hl hcw hst) m) h3 h1

variable {V : HPlace k L} (hV : W.1.comap (algebraMap L _) = V.1) {t : L} (ht : IsUnif V t)
  {y : twT k L A l S} (hy0 : y ≠ 0) (hy : W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-1 : ℤ)) = 1)
include hV ht hy0 hy

theorem ratio_pow (j : ℕ) {z : towerGaloisGroup₂ k L A l S} (hz : z ∈ zc (cw ^ (l ^ b))) :
    W.1.valuation ((cw ^ j * z) y / y - algebraMap L _ (algebraMap k L ze) ^ (j : ℤ)) < 1 := by
  have hz0 := zeta_ne_zero₄ hA hze hl hcw hst
  have h1 := hcw.2 V hV t ht 1 y hy0 hy
  have h2 := StabilizerPowerConstants.valuation_pow_smul_div_sub_pow_lt_one W cw hcw.1 hy0 (StabilizerPowerConstants.const_unit W hz0 1) (StabilizerPowerConstants.const_fix cw ze 1) h1 j
  have hp : (algebraMap L (twT k L A l S) (algebraMap k L ze) ^ (1 : ℤ)) ^ j =
      algebraMap L (twT k L A l S) (algebraMap k L ze) ^ (j : ℤ) := by rw [zpow_one, zpow_natCast]
  rw [hp] at h2
  have h3 := valuation_apply_div_sub_one_lt_one hA hze hl hcw hst hz V hV t ht 1 y hy0 hy
  have e2 : (cw ^ j) (z y / y) - 1 = (cw ^ j) (z y / y - 1) := by rw [map_sub, map_one]
  have hs : cw ^ j ∈ twStab W := (twStab W).pow_mem hcw.1 j
  have h4 : W.1.valuation ((cw ^ j) (z y / y) - 1) < 1 := by
    rw [e2]; exact (valuation_aut_lt_one_iff₂ W.1 ⊤ (cw ^ j) (fun x _ => hs x) (IntermediateField.mem_top)).2 h3
  rw [mul_ratio hy0, ← one_mul (algebraMap L (twT k L A l S) (algebraMap k L ze) ^ (j : ℤ))]
  exact valuation_mul_sub_mul_units_lt_one W.1 (map_one _) (StabilizerPowerConstants.const_unit W hz0 _) h4 h2

theorem ze_pow_eq_of_valuation_lt_one (j : ℕ) {z : towerGaloisGroup₂ k L A l S} (hz : z ∈ zc (cw ^ (l ^ b))) (c : k)
    (h : W.1.valuation ((cw ^ j * z) y / y - algebraMap L _ (algebraMap k L c)) < 1) : ze ^ j = c := by
  have h1 := ratio_pow hA hze hl hcw hst hV ht hy0 hy j hz
  rw [zpow_natCast, ← map_pow, ← map_pow] at h1
  have h2 := valuation_sub_lt_one_trans₃ W.1 (valuation_sub_lt_one_symm₃ W.1 h1) h
  rw [← RingHom.comp_apply, ← RingHom.comp_apply] at h2
  exact CanonicalGeneratorTransport₂.const_eq ((algebraMap L (twT k L A l S)).comp (algebraMap k L)) W.1 (fun c => W.2.2 c) _ _ h2

theorem pow_dvd {j : ℕ} (hj : cw ^ j ∈ zc (cw ^ (l ^ b))) : l ^ b ∣ j := by
  have h3 := valuation_apply_div_sub_one_lt_one hA hze hl hcw hst hj V hV t ht 1 y hy0 hy
  have e : (cw ^ j * 1) = cw ^ j := mul_one _
  have := ze_pow_eq_of_valuation_lt_one hA hze hl hcw hst hV ht hy0 hy j (Subgroup.one_mem _) 1 (by
    rw [e, map_one, map_one]; exact h3)
  exact hze.dvd_of_pow_eq_one j this

theorem mem_coset_of_canonicalGenerator {si : towerGaloisGroup₂ k L A l S} (h : IsCanonicalGeneratorAtLevel l b ze W si) : ∃ z ∈ zc (cw ^ (l ^ b)), si = cw * z := by
  have hN : 0 < l ^ b := pow_pos hl b
  have hsi : si ∈ zc cw := by rw [← hst]; exact h.1
  obtain ⟨j, hj, z, hz, rfl⟩ := cover hN cw hsi
  have h1 := h.2 V hV t ht 1 y hy0 hy
  rw [zpow_one] at h1
  have hj1 := ze_pow_eq_of_valuation_lt_one hA hze hl hcw hst hV ht hy0 hy j hz ze h1
  rcases Nat.lt_or_ge 1 (l ^ b) with hN1 | hN1
  · have : j = 1 := hze.pow_inj hj hN1 (by rw [hj1, pow_one])
    subst this
    exact ⟨z, hz, by rw [pow_one]⟩
  · have hN1' : l ^ b = 1 := le_antisymm hN1 hN
    refine ⟨cw⁻¹ * (cw ^ j * z), ?_, by group⟩
    rw [hN1', pow_one]
    exact (zc cw).mul_mem ((zc cw).inv_mem (mem_cyclicClosure_self cw))
      ((zc cw).mul_mem ((zc cw).pow_mem (mem_cyclicClosure_self cw) j) (by rw [hN1', pow_one] at hz; exact hz))

theorem canonicalGenerator_iff_mem_coset (si : towerGaloisGroup₂ k L A l S) : IsCanonicalGeneratorAtLevel l b ze W si ↔ ∃ z ∈ zc (cw ^ (l ^ b)), si = cw * z :=
  ⟨mem_coset_of_canonicalGenerator hA hze hl hcw hst hV ht hy0 hy, canonicalGenerator_of_mem_coset hA hze hl hcw hst⟩

end CanonicalInertiaGenerators
end G
end PadicSections

end
