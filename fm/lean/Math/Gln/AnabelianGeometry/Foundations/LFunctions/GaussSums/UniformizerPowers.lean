import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.CongruenceSubgroups

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem uniformizer_mem_place {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) : t ∈ v.1 :=
  (v.1.valuation_le_one_iff t).1 ht.1.le

def uniformizerInValuationRing {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) : v.1 := ⟨t, uniformizer_mem_place ht⟩

theorem mem_span_uniformizer_pow_iff {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) (n : ℕ) (a : v.1) :
    a ∈ Ideal.span {uniformizerInValuationRing ht ^ n} ↔ v.1.valuation (a : K) ≤ v.1.valuation t ^ n := by
  have ht0 : t ≠ 0 := fun h => B.Voc_unif_ne_zero v ht (by rw [h, map_zero])
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, rfl⟩
    have hb : v.1.valuation (b : K) ≤ 1 := (v.1.valuation_le_one_iff _).2 b.2
    have hc : ((uniformizerInValuationRing ht ^ n * b : v.1) : K) = t ^ n * (b : K) := by
      rfl
    rw [hc, map_mul, map_pow]
    exact mul_le_of_le_one_right' hb
  · intro h
    have hv0 : v.1.valuation t ^ n ≠ 0 := pow_ne_zero _ (B.Voc_unif_ne_zero v ht)
    have hb : (a : K) / t ^ n ∈ v.1 := by
      rw [← v.1.valuation_le_one_iff, map_div₀, map_pow]
      exact div_le_one_of_le₀ h zero_le
    refine ⟨⟨(a : K) / t ^ n, hb⟩, Subtype.ext ?_⟩
    have hc : ((uniformizerInValuationRing ht ^ n * ⟨(a : K) / t ^ n, hb⟩ : v.1) : K) = t ^ n * ((a : K) / t ^ n) := by
      rfl
    rw [hc]
    field_simp

theorem mem_maximalIdeal_iff_valuation_le_uniformizer {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) (a : v.1) :
    a ∈ IsLocalRing.maximalIdeal v.1 ↔ v.1.valuation (a : K) ≤ v.1.valuation t := by
  rw [ValuationSubring.valuation_lt_one_iff]
  exact ⟨fun h => ht.2 _ h, fun h => lt_of_le_of_lt h ht.1⟩

theorem span_uniformizer_pow_succ_le {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) (n : ℕ) :
    Ideal.span {uniformizerInValuationRing ht ^ (n + 1)} ≤ Ideal.span {uniformizerInValuationRing ht ^ n} := by
  rw [Ideal.span_singleton_le_span_singleton, pow_succ]; exact dvd_mul_right _ _

theorem mul_le_mul_iff_left_of_ne_zero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {c a b : Γ} (hc : c ≠ 0) :
    c * a ≤ c * b ↔ a ≤ b := by
  constructor
  · intro h
    have := mul_le_mul_right h c⁻¹
    rwa [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at this
  · intro h; exact mul_le_mul_right h c

def mulUniformizerPowHom {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) (n : ℕ) :
    v.1 →+ (Ideal.span {uniformizerInValuationRing ht ^ n}).toAddSubgroup where
  toFun b := ⟨uniformizerInValuationRing ht ^ n * b, Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

theorem relIndex_span_uniformizer_pow_succ {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) (n : ℕ) :
    (Ideal.span {uniformizerInValuationRing ht ^ (n + 1)}).toAddSubgroup.relIndex (Ideal.span {uniformizerInValuationRing ht ^ n}).toAddSubgroup =
      Nat.card (PlaceResidueField ka K v) := by
  set H := (Ideal.span {uniformizerInValuationRing ht ^ (n + 1)}).toAddSubgroup
  set Kn := (Ideal.span {uniformizerInValuationRing ht ^ n}).toAddSubgroup
  set φ : v.1 →+ Kn ⧸ H.addSubgroupOf Kn := (QuotientAddGroup.mk' _).comp (mulUniformizerPowHom ht n) with hφ
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨b, hb⟩ := (Ideal.mem_span_singleton' (x := (y : v.1))).1 y.2
    refine ⟨b, ?_⟩
    rw [hφ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
    congr 1
    ext
    simp [mulUniformizerPowHom, ← hb, mul_comm]
  have hv0 : v.1.valuation t ≠ 0 := B.Voc_unif_ne_zero v ht
  have hker : φ.ker = (IsLocalRing.maximalIdeal v.1).toAddSubgroup := by
    ext b
    rw [AddMonoidHom.mem_ker, hφ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change uniformizerInValuationRing ht ^ n * b ∈ Ideal.span {uniformizerInValuationRing ht ^ (n + 1)} ↔ b ∈ IsLocalRing.maximalIdeal v.1
    rw [mem_span_uniformizer_pow_iff, mem_maximalIdeal_iff_valuation_le_uniformizer ht]
    have hc : ((uniformizerInValuationRing ht ^ n * b : v.1) : K) = t ^ n * (b : K) := rfl
    rw [hc, map_mul, map_pow, pow_succ]
    exact mul_le_mul_iff_left_of_ne_zero (pow_ne_zero _ hv0)
  have e := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  rw [AddSubgroup.relIndex, AddSubgroup.index, ← Nat.card_congr e.toEquiv]
  change φ.ker.index = _
  rw [hker]
  rfl

theorem index_span_uniformizer_pow {v : B.HPlace ka K} {t : K} (ht : B.IsUnif v t) (n : ℕ) :
    (Ideal.span {uniformizerInValuationRing ht ^ n}).toAddSubgroup.index = Nat.card (PlaceResidueField ka K v) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← AddSubgroup.relIndex_mul_index (Submodule.toAddSubgroup_mono (span_uniformizer_pow_succ_le ht n)), ih, relIndex_span_uniformizer_pow_succ, pow_succ, mul_comm]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
