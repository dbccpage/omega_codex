import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.DeformationType
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.TameGeneratorCongruence₂
variable {p : ℕ} [Fact p.Prime]

def IntegralResidueSubring (E : Cf p) (A : Type) [CommRing A] [IsLocalRing A] [Algebra E A] : Subring A where
  carrier := {a | ∃ e : E, ‖(e : Ql p)‖ ≤ 1 ∧ a - algebraMap E A e ∈ maximalIdeal A}
  zero_mem' := ⟨0, by simp, by simp⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨e, he, ha⟩ ⟨e', he', hb⟩
    refine ⟨e + e', ?_, ?_⟩
    · rw [IntermediateField.coe_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le he he')
    · have := add_mem ha hb
      convert this using 1
      rw [map_add]; ring
  mul_mem' := by
    rintro a b ⟨e, he, ha⟩ ⟨e', he', hb⟩
    refine ⟨e * e', ?_, ?_⟩
    · rw [IntermediateField.coe_mul, norm_mul]
      exact mul_le_one₀ he (norm_nonneg _) he'
    · have h : a * b - algebraMap E A (e * e') =
          (a - algebraMap E A e) * b + algebraMap E A e * (b - algebraMap E A e') := by
        rw [map_mul]; ring
      rw [h]
      exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)
  neg_mem' := by
    rintro a ⟨e, he, ha⟩
    refine ⟨-e, by rwa [IntermediateField.coe_neg, norm_neg], ?_⟩
    have := neg_mem ha
    convert this using 1
    rw [map_neg]; ring

def HasSmallResidue (E : Cf p) {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A] (a : A) : Prop :=
  ∃ e : E, ‖(e : Ql p)‖ < 1 ∧ a - algebraMap E A e ∈ maximalIdeal A

section
variable {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]

theorem mem_integralResidueSubring_of_small {a : A} (h : HasSmallResidue E a) : a ∈ IntegralResidueSubring E A := by
  obtain ⟨e, he, ha⟩ := h
  exact ⟨e, he.le, ha⟩

theorem small_neg₃ {a : A} (h : HasSmallResidue E a) : HasSmallResidue E (-a) := by
  obtain ⟨e, he, ha⟩ := h
  refine ⟨-e, by rwa [IntermediateField.coe_neg, norm_neg], ?_⟩
  have := neg_mem ha
  convert this using 1
  rw [map_neg]; ring

theorem isUnit_of_one {a : A} (e : E) (he : ‖(e : Ql p)‖ = 1) (ha : a - algebraMap E A e ∈ maximalIdeal A) :
    ∃ h : a ∈ IntegralResidueSubring E A, IsUnit (⟨a, h⟩ : IntegralResidueSubring E A) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  have hu : IsUnit (algebraMap E A e) := (IsUnit.mk0 _ he0).map _
  have hau : IsUnit a := by
    by_contra hn
    have h1 : a ∈ maximalIdeal A := (mem_maximalIdeal _).2 hn
    have h2 : algebraMap E A e ∈ maximalIdeal A := by
      have := sub_mem h1 ha
      simpa using this
    exact (mem_maximalIdeal _).1 h2 hu
  obtain ⟨u, rfl⟩ := hau
  have hr : (u : A) ∈ IntegralResidueSubring E A := ⟨e, he.le, ha⟩
  refine ⟨hr, ?_⟩
  have hi : ((u⁻¹ : Aˣ) : A) ∈ IntegralResidueSubring E A := by
    refine ⟨e⁻¹, ?_, ?_⟩
    · rw [IntermediateField.coe_inv, norm_inv, he, inv_one]
    · have h : ((u⁻¹ : Aˣ) : A) - algebraMap E A e⁻¹ =
          ((u⁻¹ : Aˣ) : A) * algebraMap E A e⁻¹ * -((u : A) - algebraMap E A e) := by
        have h1 : algebraMap E A e * algebraMap E A e⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ he0, map_one]
        have h2 : ((u⁻¹ : Aˣ) : A) * (u : A) = 1 := Units.inv_mul u
        linear_combination (-(((u⁻¹ : Aˣ) : A))) * h1 + (algebraMap E A e⁻¹) * h2
      rw [h]
      exact Ideal.mul_mem_left _ _ (neg_mem ha)
  refine ⟨⟨⟨u, hr⟩, ⟨_, hi⟩, Subtype.ext (Units.mul_inv u), Subtype.ext (Units.inv_mul u)⟩, rfl⟩

def Ism (E : Cf p) (A : Type) [CommRing A] [IsLocalRing A] [Algebra E A] : Ideal (IntegralResidueSubring E A) where
  carrier := {x | HasSmallResidue E (x : A)}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨e, he, ha⟩ ⟨e', he', hb⟩
    refine ⟨e + e', ?_, ?_⟩
    · rw [IntermediateField.coe_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt he he')
    · have := add_mem ha hb
      simp only [Subring.coe_add]
      convert this using 1
      rw [map_add]; ring
  smul_mem' := by
    rintro ⟨c, ec, hec, hc⟩ b ⟨e, he, hb⟩
    refine ⟨ec * e, ?_, ?_⟩
    · rw [IntermediateField.coe_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hec).trans_lt he
    · have h : c * (b : A) - algebraMap E A (ec * e) =
          (c - algebraMap E A ec) * b + algebraMap E A ec * ((b : A) - algebraMap E A e) := by
        rw [map_mul]; ring
      show c * (b : A) - _ ∈ _
      rw [h]
      exact add_mem (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_left _ _ hb)

theorem smallIdeal_le_jacobson : Ism E A ≤ (⊥ : Ideal (IntegralResidueSubring E A)).jacobson := by
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  obtain ⟨e, he, hxe⟩ := hx
  obtain ⟨e', he', hye⟩ := y.2
  have hn : ‖((e * e' + 1 : E) : Ql p)‖ = 1 := by
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_one]
    have h1 : ‖(e : Ql p) * e'‖ < ‖(1 : Ql p)‖ := by
      rw [norm_mul, norm_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) he').trans_lt he
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne, max_eq_right h1.le, norm_one]
  obtain ⟨h, hu⟩ := isUnit_of_one (a := ((x * y + 1 : IntegralResidueSubring E A) : A)) (e * e' + 1) hn (by
    have h : ((x * y + 1 : IntegralResidueSubring E A) : A) - algebraMap E A (e * e' + 1) =
        ((x : A) - algebraMap E A e) * y + algebraMap E A e * ((y : A) - algebraMap E A e') := by
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one, map_add, map_mul, map_one]; ring
    rw [h]
    exact add_mem (Ideal.mul_mem_right _ _ hxe) (Ideal.mul_mem_left _ _ hye))
  exact hu

end

section
variable {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]

theorem mem_span_of_nakayama (h2 : ‖(2 : Ql p)‖ = 1) {k : ℕ} (η : A) (w P Q : Matrix (Fin k) (Fin k) A)
    (hP : ∀ a b, HasSmallResidue E (P a b)) (hQ : ∀ a b, HasSmallResidue E (Q a b))
    (h : ∀ a b, (w + w - P * w - w * Q) a b ∈ Ideal.span {η}) : ∀ a b, w a b ∈ Ideal.span {η} := by
  let N' : Submodule (IntegralResidueSubring E A) A := Submodule.span (IntegralResidueSubring E A) (Set.range fun ab : Fin k × Fin k => w ab.1 ab.2)
  let N : Submodule (IntegralResidueSubring E A) A := (Ideal.span {η}).restrictScalars (IntegralResidueSubring E A)
  have hfg : N'.FG := Submodule.fg_span (Set.finite_range _)
  have hhalf : (algebraMap E A 2⁻¹) ∈ IntegralResidueSubring E A := by
    refine ⟨2⁻¹, ?_, by rw [sub_self]; exact zero_mem _⟩
    rw [IntermediateField.coe_inv, norm_inv]
    have : ((2 : E) : Ql p) = 2 := by norm_cast
    rw [this, h2, inv_one]
  have key : N' ≤ N ⊔ Ism E A • N' := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    have hz := h a b
    have e1 : w a b + w a b = (w + w - P * w - w * Q) a b + ∑ c, P a c * w c b + ∑ c, w a c * Q c b := by
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]; ring
    have hs1 : ∑ c, P a c * w c b ∈ Ism E A • N' := Submodule.sum_mem _ fun c _ => by
      have : P a c * w c b = (⟨P a c, mem_integralResidueSubring_of_small (hP a c)⟩ : IntegralResidueSubring E A) • w c b := rfl
      rw [this]
      exact Submodule.smul_mem_smul (hP a c) (Submodule.subset_span ⟨(c, b), rfl⟩)
    have hs2 : ∑ c, w a c * Q c b ∈ Ism E A • N' := Submodule.sum_mem _ fun c _ => by
      have : w a c * Q c b = (⟨Q c b, mem_integralResidueSubring_of_small (hQ c b)⟩ : IntegralResidueSubring E A) • w a c := mul_comm _ _
      rw [this]
      exact Submodule.smul_mem_smul (hQ c b) (Submodule.subset_span ⟨(a, c), rfl⟩)
    have h2m : w a b + w a b ∈ N ⊔ Ism E A • N' := by
      rw [e1]
      exact add_mem (add_mem (Submodule.mem_sup_left hz) (Submodule.mem_sup_right hs1))
        (Submodule.mem_sup_right hs2)
    have hw : w a b = (⟨_, hhalf⟩ : IntegralResidueSubring E A) • (w a b + w a b) := by
      show w a b = algebraMap E A 2⁻¹ * (w a b + w a b)
      have h1 : algebraMap E A 2⁻¹ * 2 = 1 := by
        rw [← map_ofNat (algebraMap E A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
      linear_combination (-(w a b)) * h1
    show w a b ∈ (N ⊔ Ism E A • N' : Submodule (IntegralResidueSubring E A) A)
    rw [hw]
    exact Submodule.smul_mem _ _ h2m
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot hfg smallIdeal_le_jacobson key
  intro a b
  exact hle (Submodule.subset_span ⟨(a, b), rfl⟩)

theorem small_map_of_mem_maximalIdeal (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* A)
    (hf : ∀ o : OE E, f (algebraMap (OE E) A₀.R o) = algebraMap E A ⟨o, o.2.1⟩)
    (hres : ∀ a : A, ∃ e : E, a - algebraMap E A e ∈ maximalIdeal A) {x : A₀.R}
    (hx : x ∈ maximalIdeal A₀.R) : HasSmallResidue E (f x) := by
  obtain ⟨e, he⟩ := hres (f x)
  refine ⟨e, ?_, he⟩
  by_contra hlt
  push Not at hlt
  have he0 : e ≠ 0 := by
    rintro rfl
    norm_num at hlt
  have hinv : ‖((e⁻¹ : E) : Ql p)‖ ≤ 1 := by
    rw [IntermediateField.coe_inv, norm_inv]
    exact inv_le_one_of_one_le₀ hlt
  have hmem : ((e⁻¹ : E) : Ql p) ∈ OE E := by
    refine Subring.mem_inf.2 ⟨(e⁻¹).2, ?_⟩
    show _ ∈ Ol p
    rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def]
    exact_mod_cast hinv
  let o : OE E := ⟨_, hmem⟩
  have hoe : (⟨o, o.2.1⟩ : E) = e⁻¹ := Subtype.ext rfl
  have hy : IsUnit (1 - x * algebraMap (OE E) A₀.R o) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (Ideal.mul_mem_right _ _ hx)
  have hfy := hy.map f
  rw [map_sub, map_one, map_mul, hf, hoe] at hfy
  have h1 : algebraMap E A e * algebraMap E A e⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ he0, map_one]
  have hm : 1 - f x * algebraMap E A e⁻¹ ∈ maximalIdeal A := by
    have : 1 - f x * algebraMap E A e⁻¹ = -((f x - algebraMap E A e) * algebraMap E A e⁻¹) := by
      linear_combination (-1 : A) * h1
    rw [this]
    exact neg_mem (Ideal.mul_mem_right _ _ he)
  exact (mem_maximalIdeal _).1 hm hfy

end

theorem two_norm (h7 : 7 ≤ p) : ‖(2 : Ql p)‖ = 1 := by
  rw [← map_ofNat (algebraMap ℚ_[p] (Ql p)) 2, PadicAlgCl.norm_extends]
  have h : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2
    ((Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).2 (by omega))
  exact_mod_cast h

end ArtinGaloisProofs.TameGeneratorCongruence₂
