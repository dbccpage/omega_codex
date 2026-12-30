import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFieldAbelConverse

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

def subfieldIntegers₂ (K : Subfield CC) : Subring K where
  carrier := {c | ‖(c : CC)‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    show ‖(a : CC) * (b : CC)‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by show ‖((1 : K) : CC)‖ ≤ 1; simp
  add_mem' := by
    intro a b ha hb
    show ‖(a : CC) + (b : CC)‖ ≤ 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by show ‖((0 : K) : CC)‖ ≤ 1; simp
  neg_mem' := by
    intro a ha
    show ‖-(a : CC)‖ ≤ 1
    rw [norm_neg]; exact ha

theorem O_norm {K : Subfield CC} (a : subfieldIntegers₂ K) : ‖((a : K) : CC)‖ ≤ 1 := a.2

def subfieldMaxIdeal (K : Subfield CC) : Ideal (subfieldIntegers₂ K) where
  carrier := {c | ‖((c : K) : CC)‖ < 1}
  add_mem' := by
    intro a b ha hb
    show ‖((a : K) : CC) + ((b : K) : CC)‖ < 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by show ‖(((0 : subfieldIntegers₂ K) : K) : CC)‖ < 1; simp
  smul_mem' := by
    intro c a ha
    show ‖((c : K) : CC) * ((a : K) : CC)‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (O_norm c)).trans_lt ha

theorem mem_subfieldMaxIdeal {K : Subfield CC} (a : subfieldIntegers₂ K) : a ∈ subfieldMaxIdeal K ↔ ‖((a : K) : CC)‖ < 1 := Iff.rfl

instance instIsMaximalSubfieldMaxIdeal (K : Subfield CC) : (subfieldMaxIdeal K).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J a hle ha haJ => ?_⟩
  · rw [mem_subfieldMaxIdeal] at h; simp at h
  · rw [mem_subfieldMaxIdeal, not_lt] at ha
    have h1 : ‖((a : K) : CC)‖ = 1 := le_antisymm (O_norm a) ha
    have ha0 : ((a : K) : CC) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    have hinv : ‖(((a : K)⁻¹ : K) : CC)‖ ≤ 1 := by
      rw [Subfield.coe_inv, norm_inv, h1, inv_one]
    have e : (⟨(a : K)⁻¹, hinv⟩ : subfieldIntegers₂ K) * a = 1 := by
      apply Subtype.ext; apply Subtype.ext
      show ((a : K) : CC)⁻¹ * ((a : K) : CC) = 1
      exact inv_mul_cancel₀ ha0
    rw [← e]; exact J.mul_mem_left _ haJ

abbrev subfieldResidueField₂ (K : Subfield CC) := subfieldIntegers₂ K ⧸ subfieldMaxIdeal K

instance (K : Subfield CC) : Field (subfieldResidueField₂ K) := Ideal.Quotient.field _

theorem mk_subfieldMaxIdeal_eq_zero {K : Subfield CC} (a : subfieldIntegers₂ K) :
    Ideal.Quotient.mk (subfieldMaxIdeal K) a = 0 ↔ ‖((a : K) : CC)‖ < 1 := Ideal.Quotient.eq_zero_iff_mem

theorem perfectField_subfieldResidueField (p : ℕ) [hp : Fact p.Prime] (K : Subfield CC) [IsAlgClosed K]
    (hp1 : ‖(p : CC)‖ < 1) : PerfectField (subfieldResidueField₂ K) := by
  have hp0 : ((p : ℕ) : subfieldResidueField₂ K) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (subfieldMaxIdeal K)), mk_subfieldMaxIdeal_eq_zero]; simpa using hp1
  have : CharP (subfieldResidueField₂ K) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
  have : ExpChar (subfieldResidueField₂ K) p := ExpChar.prime hp.out
  have : PerfectRing (subfieldResidueField₂ K) p := PerfectRing.ofSurjective _ _ fun w => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) hp.out.pos
    have hb : ‖(β : CC)‖ ≤ 1 := by
      have : ‖(β : CC)‖ ^ p ≤ 1 := by
        rw [← norm_pow, ← SubmonoidClass.coe_pow, hβ]; exact O_norm a
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp this
    refine ⟨Ideal.Quotient.mk _ ⟨β, hb⟩, ?_⟩
    rw [frobenius_def, ← map_pow]
    congr 1
    apply Subtype.ext; show (β ^ p : K) = a; exact hβ
  exact PerfectRing.toPerfectField (subfieldResidueField₂ K) p

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
