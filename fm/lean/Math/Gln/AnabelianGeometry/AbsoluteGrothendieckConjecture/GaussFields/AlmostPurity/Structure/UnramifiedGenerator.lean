import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Structure.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Structure.Values
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Structure.InertiaSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Structure.ValuationRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.InertiaPGroup

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical

def positiveValueIdeal {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) : Ideal (nonnegValueSubring v) where
  carrier := {z | 0 < v (z : N)}
  add_mem' {a b} ha hb := lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add v _ _)
  zero_mem' := by
    show (0 : WithTop ℝ) < v ((0 : nonnegValueSubring v) : N)
    simp
  smul_mem' c {z} hz := by
    show (0 : WithTop ℝ) < v ((c * z : nonnegValueSubring v) : N)
    rw [Subring.coe_mul, AddValuation.map_mul]
    exact lt_of_lt_of_le hz (le_add_of_nonneg_left c.2)

theorem mem_positiveValueIdeal_iff {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (z : nonnegValueSubring v) :
    z ∈ positiveValueIdeal v ↔ 0 < v (z : N) := Iff.rfl

instance positiveValueIdeal_max {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) :
    (positiveValueIdeal v).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_positiveValueIdeal_iff]
    simp
  · intro J x _ hx hxJ
    rw [mem_positiveValueIdeal_iff] at hx
    have hx0 : v (x : N) = 0 := le_antisymm (not_lt.mp hx) x.2
    have hxne : (x : N) ≠ 0 := by
      intro h
      rw [h, AddValuation.map_zero] at hx0
      exact WithTop.top_ne_coe hx0
    let y : nonnegValueSubring v := ⟨(x : N)⁻¹, by rw [mem_nonnegValueSubring_iff, addValuation_inv_eq_zero_of_eq_zero v _ hx0]⟩
    have hxy : x * y = 1 := Subtype.ext (by simp [y, mul_inv_cancel₀ hxne])
    rw [← hxy]
    exact J.mul_mem_right y hxJ

abbrev addValuationResidueField {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) := nonnegValueSubring v ⧸ positiveValueIdeal v

noncomputable instance addValuationResidueField_field {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) :
    Field (addValuationResidueField v) := Ideal.Quotient.field _

def integersRestrictAut {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (K : Subfield N)
    (hσ : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) (σ : N ≃ₐ[K] N) : nonnegValueSubring v →+* nonnegValueSubring v :=
  (σ : N →+* N).restrict (nonnegValueSubring v) (nonnegValueSubring v) (fun z hz => by
    show 0 ≤ v (σ z)
    rw [hσ]
    exact hz)

theorem integersRestrictAut_coe {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (K : Subfield N)
    (hσ : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) (σ : N ≃ₐ[K] N) (z : nonnegValueSubring v) :
    (integersRestrictAut v K hσ σ z : N) = σ z := rfl

noncomputable def residueFieldInducedAut {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ))
    (K : Subfield N) (hσ : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) (σ : N ≃ₐ[K] N) :
    addValuationResidueField v →+* addValuationResidueField v :=
  Ideal.quotientMap (positiveValueIdeal v) (integersRestrictAut v K hσ σ) (fun z hz => by
    show (0 : WithTop ℝ) < v (σ z)
    rw [hσ]
    exact hz)

theorem residueFieldInducedAut_mk {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ))
    (K : Subfield N) (hσ : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) (σ : N ≃ₐ[K] N) (z : nonnegValueSubring v) :
    residueFieldInducedAut v K hσ σ (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (integersRestrictAut v K hσ σ z) :=
  Ideal.quotientMap_mk

noncomputable def residueFieldGaloisAction {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ))
    (K : Subfield N) (hσ : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) :
    MulSemiringAction (N ≃ₐ[K] N) (addValuationResidueField v) where
  smul σ a := residueFieldInducedAut v K hσ σ a
  one_smul a := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
    show residueFieldInducedAut v K hσ 1 (Ideal.Quotient.mk _ z) = _
    rw [residueFieldInducedAut_mk]
    congr 1
  mul_smul σ τ a := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
    show residueFieldInducedAut v K hσ (σ * τ) (Ideal.Quotient.mk _ z) =
      residueFieldInducedAut v K hσ σ (residueFieldInducedAut v K hσ τ (Ideal.Quotient.mk _ z))
    rw [residueFieldInducedAut_mk, residueFieldInducedAut_mk, residueFieldInducedAut_mk]
    congr 1
  smul_zero σ := map_zero (residueFieldInducedAut v K hσ σ)
  smul_add σ := map_add (residueFieldInducedAut v K hσ σ)
  smul_one σ := map_one (residueFieldInducedAut v K hσ σ)
  smul_mul σ := map_mul (residueFieldInducedAut v K hσ σ)

theorem inertia_pgroup {N : Type} [Field N] (p : ℕ) [hp : Fact p.Prime]
    (v : AddValuation N (WithTop ℝ)) (C K : Subfield N) [FiniteDimensional K N] [IsGalois K N]
    (hC : isRootClosedConstantSet p v (C : Set N)) (hCK : C ≤ K) (hσ : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z)
    (hK : ∀ x ∈ K, x ≠ 0 → ∃ c ∈ C, v c = v x) :
    IsPGroup p (valuationInertiaSubgroup K v hσ) := by
  have hvals := galoisValueGroupEq_thm N p v C K hC hσ hK
  have hp0 : 0 < v (p : N) := by
    rw [hC.2.2.2]
    exact_mod_cast one_pos
  have hCr : (C : Set N) ⊆ Set.range (algebraMap K N) := fun c hc => ⟨⟨c, hCK hc⟩, rfl⟩
  intro g
  obtain ⟨k, hk⟩ := inertiaIsPGroup_holds K N p v C hCr hvals hp0 g.1 (isOfFinOrder_of_finite _)
    (hσ g.1) g.2
  refine ⟨k, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, ← hk, pow_orderOf_eq_one]
  rfl

theorem exists_integral_fixed_by_inertia_separating {N : Type} [Field N] (v : AddValuation N (WithTop ℝ)) (K : Subfield N)
    [FiniteDimensional K N] [IsGalois K N] (hσ : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z)
    (p : ℕ) [hp : Fact p.Prime] (hp0 : 0 < v (p : N)) (r : ℕ)
    (hS : Nat.card (valuationInertiaSubgroup K v hσ) = p ^ r) :
    ∃ x : N, 0 ≤ v x ∧ (∀ σ ∈ valuationInertiaSubgroup K v hσ, σ x = x) ∧
      ∀ σ ∉ valuationInertiaSubgroup K v hσ, v (σ x - x) = 0 := by
  letI := residueFieldGaloisAction v K hσ
  set S := valuationInertiaSubgroup K v hσ with hSdef
  have hchar : CharP (addValuationResidueField v) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out]
    rw [show ((p : addValuationResidueField v)) = Ideal.Quotient.mk (positiveValueIdeal v) (p : nonnegValueSubring v) from
      (map_natCast _ p).symm, Ideal.Quotient.eq_zero_iff_mem, mem_positiveValueIdeal_iff]
    simpa using hp0
  have hres : ∀ (σ : N ≃ₐ[K] N) (w : nonnegValueSubring v),
      σ • (Ideal.Quotient.mk (positiveValueIdeal v) w) = Ideal.Quotient.mk (positiveValueIdeal v) (integersRestrictAut v K hσ σ w) :=
    fun σ w => residueFieldInducedAut_mk v K hσ σ w
  have hSact : ∀ τ ∈ S, ∀ a : addValuationResidueField v, τ • a = a := by
    intro τ hτ a
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hres, Ideal.Quotient.eq, mem_positiveValueIdeal_iff]
    exact hτ w.1 w.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element
    (FixedPoints.subfield (N ≃ₐ[K] N) (addValuationResidueField v)) (addValuationResidueField v)
  obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective α
  set xO : nonnegValueSubring v := ∏ τ : S, integersRestrictAut v K hσ (τ : N ≃ₐ[K] N) x₀ with hxO
  have hcard : Fintype.card S = p ^ r := by rw [← Nat.card_eq_fintype_card, hS]
  have hmkx : Ideal.Quotient.mk (positiveValueIdeal v) xO = α ^ (p ^ r) := by
    rw [hxO, map_prod]
    have : ∀ τ : S, Ideal.Quotient.mk (positiveValueIdeal v) (integersRestrictAut v K hσ (τ : N ≃ₐ[K] N) x₀) = α := by
      intro τ
      rw [← hres, hx₀]
      exact hSact τ τ.2 α
    simp only [this, Finset.prod_const, Finset.card_univ, hcard]
  have hmkσx : ∀ σ : N ≃ₐ[K] N,
      Ideal.Quotient.mk (positiveValueIdeal v) (integersRestrictAut v K hσ σ xO) = (σ • α) ^ (p ^ r) := by
    intro σ
    rw [hxO, map_prod, map_prod]
    have : ∀ τ : S, Ideal.Quotient.mk (positiveValueIdeal v)
        (integersRestrictAut v K hσ σ (integersRestrictAut v K hσ (τ : N ≃ₐ[K] N) x₀)) = σ • α := by
      intro τ
      rw [← hres, ← hres, hx₀, hSact τ τ.2 α]
    simp only [this, Finset.prod_const, Finset.card_univ, hcard]
  refine ⟨(xO : N), xO.2, ?_, ?_⟩
  · intro σ hσS
    have hcoe : (xO : N) = ∏ τ : S, (τ : N ≃ₐ[K] N) (x₀ : N) :=
      map_prod (nonnegValueSubring v).subtype (fun τ : S => integersRestrictAut v K hσ (τ : N ≃ₐ[K] N) x₀) Finset.univ
    rw [hcoe, map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨σ, hσS⟩ : S)) _ _ (fun τ => rfl)
  · intro σ hσS
    have hnn : 0 ≤ v (σ (xO : N) - (xO : N)) :=
      (nonnegValueSubring v).sub_mem (integersRestrictAut v K hσ σ xO).2 xO.2
    refine le_antisymm ?_ hnn
    by_contra hlt
    rw [not_le] at hlt
    have heq : Ideal.Quotient.mk (positiveValueIdeal v) (integersRestrictAut v K hσ σ xO) =
        Ideal.Quotient.mk (positiveValueIdeal v) xO := by
      rw [Ideal.Quotient.eq, mem_positiveValueIdeal_iff]
      exact hlt
    rw [hmkσx, hmkx] at heq
    have hfa : σ • α = α := by
      apply iterateFrobenius_inj (addValuationResidueField v) p r
      rw [iterateFrobenius_def, iterateFrobenius_def]
      exact heq
    have htop : IntermediateField.adjoin (FixedPoints.subfield (N ≃ₐ[K] N) (addValuationResidueField v)) {α} ≤
        FixedBy.intermediateField (FixedPoints.subfield (N ≃ₐ[K] N) (addValuationResidueField v)) (addValuationResidueField v) σ := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact hfa
    rw [hα] at htop
    apply hσS
    intro w hw
    have hw' : σ • (Ideal.Quotient.mk (positiveValueIdeal v) (⟨w, hw⟩ : nonnegValueSubring v)) =
        Ideal.Quotient.mk (positiveValueIdeal v) ⟨w, hw⟩ :=
      htop (IntermediateField.mem_top (x := Ideal.Quotient.mk (positiveValueIdeal v) (⟨w, hw⟩ : nonnegValueSubring v)))
    rw [hres, Ideal.Quotient.eq, mem_positiveValueIdeal_iff] at hw'
    exact hw'

theorem unramifiedGeneratorExists_thm : unramifiedGeneratorExists := by
  intro N _ p hp v C K _ _ hC hCK hσ hP
  set S := valuationInertiaSubgroup K v hσ with hSdef
  have hcl : Subgroup.closure {σ : N ≃ₐ[K] N | ∀ w, 0 ≤ v w → 0 < v (σ w - w)} = S :=
    Subgroup.closure_eq S
  have hfix : valuationInertiaFixedField K v = (IntermediateField.fixedField S).toSubfield := by
    unfold valuationInertiaFixedField
    rw [hcl]
  have hIp := inertia_pgroup p v C K hC hCK hσ hP.1
  obtain ⟨r, hr⟩ := hIp.exists_card_eq
  have hp0 : 0 < v (p : N) := by
    rw [hC.2.2.2]
    exact_mod_cast one_pos
  obtain ⟨x, hx0, hxS, hxn⟩ := exists_integral_fixed_by_inertia_separating v K hσ p hp0 r hr
  obtain ⟨F, hFm, hFc, hFx, hFd, hFz⟩ := unram_of_x v K hσ S x hx0 hxS hxn
  rw [hfix]
  refine ⟨F, x, ?_, hx0, hFm, hFc, hFx, hFd, fun z hz hz0 => hFz z hz hz0⟩
  show x ∈ IntermediateField.fixedField S
  rw [IntermediateField.mem_fixedField_iff]
  exact hxS

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
