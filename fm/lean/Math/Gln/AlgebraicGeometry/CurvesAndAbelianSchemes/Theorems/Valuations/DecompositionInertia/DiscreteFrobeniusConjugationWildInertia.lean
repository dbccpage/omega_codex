import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Ideal.Pointwise
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.MaximalIdealsIntegralClosure
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.LocalizationOfIntegralClosure
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.FreyCurve.Ramification
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.EllipticCurve.FrobeniusTrace
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.ValuationBoundOfInertia
section
namespace FermatProofs.S_ValuationSubring_normal_residueField_and_forall_algEquiv_exists_smul_eq_of_isGalois

set_option autoImplicit false

noncomputable section

attribute [local instance] Ideal.Quotient.field

namespace ResidueFieldNormality

open IsLocalRing ValuationSubring Pointwise

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

section galois
variable [FiniteDimensional E F] [IsGalois E F] (O : ValuationSubring E)

noncomputable scoped instance mulSemiringAction_gal_integralClosure : MulSemiringAction Gal(F/E) ↥(integralClosure (↥O) F) :=
  IsIntegralClosure.MulSemiringAction ↥O E F ↥(integralClosure (↥O) F)

omit [FiniteDimensional E F] in
theorem smul_coe (σ : Gal(F/E)) (b : integralClosure (↥O) F) :
    ((σ • b : integralClosure (↥O) F) : F) = σ (b : F) :=
  algebraMap_galRestrict_apply ↥O σ b

scoped instance smulCommClass_gal_integralClosure : SMulCommClass Gal(F/E) ↥O ↥(integralClosure (↥O) F) where
  smul_comm g a b := by
    have key : ∀ c : integralClosure (↥O) F, ((a • c : integralClosure (↥O) F) : F)
        = algebraMap E F (a : E) * (c : F) := fun c => by
      rw [Subalgebra.coe_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply ↥O E F]; rfl
    exact Subtype.ext <| by rw [smul_coe, key, key, smul_coe, map_mul, g.commutes]

scoped instance isFractionRing_integralClosure_valuationSubring : IsFractionRing ↥(integralClosure (↥O) F) F :=
  integralClosure.isFractionRing_of_finite_extension E F

scoped instance isInvariant_integralClosure_gal : Algebra.IsInvariant ↥O ↥(integralClosure (↥O) F) Gal(F/E) :=
  Algebra.isInvariant_of_isGalois ↥O E F ↥(integralClosure (↥O) F)

end galois

section center
variable (O : ValuationSubring E) (O' : ValuationSubring F)
  (hO : ∀ x : E, algebraMap E F x ∈ O' ↔ x ∈ O)

include hO in
theorem val_le_one (b : integralClosure (↥O) F) : O'.valuation (b : F) ≤ 1 := by
  obtain ⟨_, _, h⟩ :=
    (ValuationSubring.exists_isMaximal_valuation_lt_one_iff_and_exists_of_isMaximal_integralClosure
      (F := F) O).1 O' hO
  exact (h b).1

def integralClosureInclusion : integralClosure (↥O) F →+* ↥O' where
  toFun b := ⟨b.1, (O'.valuation_le_one_iff _).mp (val_le_one O O' hO b)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[scoped simp] theorem integralClosureInclusion'_coe (b : integralClosure (↥O) F) :
    ((integralClosureInclusion O O' hO b : ↥O') : F) = (b : F) := rfl

def centerQ : Ideal ↥(integralClosure (↥O) F) :=
  (IsLocalRing.maximalIdeal ↥O').comap (integralClosureInclusion O O' hO)

theorem mem_centerQ_iff (b : integralClosure (↥O) F) :
    b ∈ centerQ O O' hO ↔ O'.valuation (b : F) < 1 :=
  ValuationSubring.valuation_lt_one_iff O' _

scoped instance centerQ_isMaximal : (centerQ O O' hO).IsMaximal := by
  obtain ⟨M, hMmax, hM⟩ :=
    (ValuationSubring.exists_isMaximal_valuation_lt_one_iff_and_exists_of_isMaximal_integralClosure
      (F := F) O).1 O' hO
  have hQM : centerQ O O' hO = M := by
    ext b; rw [mem_centerQ_iff]; exact (hM b).2
  exact hQM ▸ hMmax

include hO in
theorem valO'_lt_one_iff (a : E) :
    O'.valuation (algebraMap E F a) < 1 ↔ O.valuation a < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ← map_inv₀, hO, FaithfulSMul.algebraMap_eq_zero_iff]

scoped instance centerQ_liesOver :
    (centerQ O O' hO).LiesOver (IsLocalRing.maximalIdeal ↥O) := by
  constructor
  ext a
  rw [Ideal.mem_under, mem_centerQ_iff]
  have hcoe : ((algebraMap ↥O (integralClosure (↥O) F) a : integralClosure (↥O) F) : F)
      = algebraMap E F (a : E) :=
    (IsScalarTower.algebraMap_apply ↥O E F a :)
  rw [hcoe, valO'_lt_one_iff O O' hO]
  exact ValuationSubring.valuation_lt_one_iff O a

def eToRes : ↥(integralClosure (↥O) F) →+* IsLocalRing.ResidueField ↥O' :=
  (IsLocalRing.residue ↥O').comp (integralClosureInclusion O O' hO)

theorem eToRes_apply (b : integralClosure (↥O) F) :
    eToRes O O' hO b = IsLocalRing.residue ↥O' (integralClosureInclusion O O' hO b) := rfl

theorem ker_eToRes : RingHom.ker (eToRes O O' hO) = centerQ O O' hO := by
  unfold eToRes centerQ
  rw [← RingHom.comap_ker, IsLocalRing.ker_residue]

def eLift : (↥(integralClosure (↥O) F) ⧸ centerQ O O' hO) →+* IsLocalRing.ResidueField ↥O' :=
  Ideal.Quotient.lift _ (eToRes O O' hO)
    (fun _ hb => RingHom.mem_ker.mp ((ker_eToRes O O' hO).symm ▸ hb))

@[scoped simp] theorem eLift_mk (b : integralClosure (↥O) F) :
    eLift O O' hO (Ideal.Quotient.mk _ b) = eToRes O O' hO b := rfl

theorem eLift_injective : Function.Injective (eLift O O' hO) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  unfold eLift
  rw [Ideal.ker_quotient_lift, ker_eToRes, Ideal.map_quotient_self]

theorem eLift_surjective [Algebra.IsAlgebraic E F] : Function.Surjective (eLift O O' hO) := by
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := ↥O') y
  obtain ⟨b, s, hs, hxsb⟩ :=
    ((ValuationSubring.mem_iff_exists_integralClosure_valuation_eq_one_mul_eq_of_isAlgebraic
      O O' hO).1 (x : F)).mp x.2
  have hsne : eToRes O O' hO s ≠ 0 := by
    rw [ne_eq, ← RingHom.mem_ker, ker_eToRes, mem_centerQ_iff]
    exact not_lt.mpr hs.ge

  have key : IsLocalRing.residue ↥O' x * eToRes O O' hO s = eToRes O O' hO b := by
    rw [eToRes_apply, eToRes_apply, ← map_mul]
    exact congrArg _ (Subtype.ext hxsb)

  have hsne' : Ideal.Quotient.mk (centerQ O O' hO) s ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, mem_centerQ_iff]; exact not_lt.mpr hs.ge
  obtain ⟨t', ht'⟩ := ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
    (centerQ_isMaximal O O' hO)).mul_inv_cancel hsne'
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t'
  refine ⟨Ideal.Quotient.mk _ (b * t), ?_⟩
  rw [eLift_mk, map_mul]

  have hst : eToRes O O' hO s * eToRes O O' hO t = 1 := by
    have h := congrArg (eLift O O' hO) ht'
    rwa [map_mul, map_one, eLift_mk, eLift_mk] at h
  rw [show eToRes O O' hO t = (eToRes O O' hO s)⁻¹ from
    (inv_eq_of_mul_eq_one_right hst).symm, ← key, mul_inv_cancel_right₀ hsne]

theorem eLift_bijective [Algebra.IsAlgebraic E F] : Function.Bijective (eLift O O' hO) :=
  ⟨eLift_injective O O' hO, eLift_surjective O O' hO⟩

section galois
variable [FiniteDimensional E F] [IsGalois E F]

include hO in
omit [FiniteDimensional E F] [IsGalois E F] in
theorem smul_O'_over (σ : Gal(F/E)) : ∀ x : E, algebraMap E F x ∈ σ • O' ↔ x ∈ O := by
  intro x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    show (σ⁻¹ : Gal(F/E)) • algebraMap E F x = algebraMap E F x from (σ⁻¹).commutes x]
  exact hO x

omit [FiniteDimensional E F] in
theorem val_smul_lt_one_iff (σ : Gal(F/E)) (b : integralClosure (↥O) F) :
    (σ • O').valuation (b : F) < 1 ↔ σ⁻¹ • b ∈ centerQ O O' hO := by
  rw [mem_centerQ_iff, smul_coe, ← ValuationSubring.mem_nonunits_iff,
    ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or]
  refine or_congr ?_ (not_congr ?_)
  · exact ⟨fun h => by rw [h, map_zero], fun h => σ⁻¹.injective (by rwa [map_zero])⟩
  · rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
      show (σ⁻¹ : Gal(F/E)) • ((↑b : F)⁻¹) = (σ⁻¹ : Gal(F/E)) ((↑b : F)⁻¹) from rfl,
      map_inv₀]

omit [FiniteDimensional E F] in
theorem stab_eq_decomp :
    MulAction.stabilizer Gal(F/E) (centerQ O O' hO) = O'.decompositionSubgroup E := by
  ext σ
  simp only [MulAction.mem_stabilizer_iff]
  show σ • centerQ O O' hO = centerQ O O' hO ↔ σ • O' = O'
  constructor
  · intro hσ
    refine (ValuationSubring.mem_iff_exists_integralClosure_valuation_eq_one_mul_eq_of_isAlgebraic
      O O' hO).2 (σ • O') (smul_O'_over O O' hO σ) ?_
    intro b
    rw [← mem_centerQ_iff O O' hO, val_smul_lt_one_iff O O' hO σ b]
    conv_lhs => rw [← hσ]
    exact Ideal.mem_pointwise_smul_iff_inv_smul_mem
  · intro hσ
    ext b
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← val_smul_lt_one_iff O O' hO σ b, hσ,
      mem_centerQ_iff]

omit [FiniteDimensional E F] in
theorem eLift_stabilizerHom (σ : MulAction.stabilizer Gal(F/E) (centerQ O O' hO))
    (y : ↥(integralClosure (↥O) F) ⧸ centerQ O O' hO) :
    eLift O O' hO (Ideal.Quotient.stabilizerHom (centerQ O O' hO)
        (IsLocalRing.maximalIdeal ↥O) Gal(F/E) σ y) =
      (⟨σ.1, (stab_eq_decomp O O' hO).le σ.2⟩ : O'.decompositionSubgroup E) •
        (eLift O O' hO y) := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.stabilizerHom_apply, eLift_mk, eLift_mk,
    eToRes_apply, eToRes_apply, ← IsLocalRing.ResidueField.residue_smul]
  congr 1
  apply Subtype.ext
  exact smul_coe O σ.1 b

variable [Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O')]
  (hcompat : ∀ a : O, algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O')
      (IsLocalRing.residue O a) = IsLocalRing.residue O' ⟨algebraMap E F a, (hO a).mpr a.2⟩)

scoped instance algResQuot :
    Algebra (IsLocalRing.ResidueField ↥O) (↥(integralClosure (↥O) F) ⧸ centerQ O O' hO) :=
  inferInstanceAs (Algebra (↥O ⧸ IsLocalRing.maximalIdeal ↥O) _)

scoped instance algQuotRes :
    Algebra (↥O ⧸ IsLocalRing.maximalIdeal ↥O) (IsLocalRing.ResidueField ↥O') :=
  inferInstanceAs (Algebra (IsLocalRing.ResidueField ↥O) _)

def eEquiv : (↥(integralClosure (↥O) F) ⧸ centerQ O O' hO) ≃ₐ[IsLocalRing.ResidueField ↥O]
    IsLocalRing.ResidueField ↥O' :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (eLift O O' hO) (eLift_bijective O O' hO))
    (by
      intro r
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
      rw [hcompat]
      exact congrArg _ (Subtype.ext (IsScalarTower.algebraMap_apply ↥O E F a).symm))

omit [FiniteDimensional E F] in
theorem eEquiv_apply (y) : eEquiv O O' hO hcompat y = eLift O O' hO y := rfl

end galois

end center

end ResidueFieldNormality
p2m_reactivate "FermatProofs.S_ValuationSubring_normal_residueField_and_forall_algEquiv_exists_smul_eq_of_isGalois.ResidueFieldNormality"

end
p2m_reactivate "FermatProofs.S_ValuationSubring_normal_residueField_and_forall_algEquiv_exists_smul_eq_of_isGalois.ResidueFieldNormality"

attribute [local instance] Ideal.Quotient.field in
open ResidueFieldNormality IsLocalRing Pointwise in
theorem solution
    {E F : Type*} [Field E] [Field F] [Algebra E F]
    [FiniteDimensional E F]
    [IsGalois E F]
    (O : ValuationSubring E)
    (O' : ValuationSubring F)
    (hO : ∀ x : E, algebraMap E F x ∈ O' ↔ x ∈ O)
    [Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O')]
    (hcompat : ∀ a : O, algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O')
        (IsLocalRing.residue O a) = IsLocalRing.residue O' ⟨algebraMap E F a, (hO a).mpr a.2⟩) :
    (∀ (σ : O'.decompositionSubgroup E) (a : IsLocalRing.ResidueField O),
        σ • algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O') a =
          algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O') a) ∧
    Normal (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O') ∧
    ∀ τ : IsLocalRing.ResidueField O' ≃ₐ[IsLocalRing.ResidueField O] IsLocalRing.ResidueField O',
      ∃ σ : O'.decompositionSubgroup E, ∀ x : IsLocalRing.ResidueField O', σ • x = τ x := by
  refine ⟨?part1, ?part2, ?part3⟩
  case part1 =>
    intro σ a
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
    rw [hcompat, ← IsLocalRing.ResidueField.residue_smul]
    exact congrArg _ (Subtype.ext ((σ : Gal(F/E)).commutes a))
  case part2 =>
    have hnormal : Normal (IsLocalRing.ResidueField ↥O)
        (↥(integralClosure (↥O) F) ⧸ centerQ O O' hO) :=
      Ideal.Quotient.normal (A := ↥O) (B := ↥(integralClosure (↥O) F))
        Gal(F/E) (IsLocalRing.maximalIdeal ↥O) (centerQ O O' hO)
    exact hnormal.of_algEquiv (eEquiv O O' hO hcompat)
  case part3 =>
    intro τ
    let e := eEquiv O O' hO hcompat

    let τ' : (↥(integralClosure (↥O) F) ⧸ centerQ O O' hO) ≃ₐ[IsLocalRing.ResidueField ↥O] _ :=
      e.trans (τ.trans e.symm)
    obtain ⟨σ, hσ⟩ :=
      Ideal.Quotient.stabilizerHom_surjective Gal(F/E) (IsLocalRing.maximalIdeal ↥O)
        (centerQ O O' hO) τ'
    refine ⟨⟨σ.1, (stab_eq_decomp O O' hO).le σ.2⟩, ?_⟩
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    have heq : e y = eLift O O' hO y := rfl
    rw [heq, ← eLift_stabilizerHom O O' hO σ y, hσ]
    show e (e.symm (τ (e y))) = τ (e y)
    exact e.apply_symm_apply _
end S_ValuationSubring_normal_residueField_and_forall_algEquiv_exists_smul_eq_of_isGalois
end FermatProofs
end
section

theorem ValuationSubring.normal_residueField_and_forall_algEquiv_exists_smul_eq_of_isGalois
    {E F : Type*} [Field E] [Field F] [Algebra E F]
    [FiniteDimensional E F]
    [IsGalois E F]
    (O : ValuationSubring E)
    (O' : ValuationSubring F)
    (hO : ∀ x : E, algebraMap E F x ∈ O' ↔ x ∈ O)
    [Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O')]
    (hcompat : ∀ a : O, algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O')
        (IsLocalRing.residue O a) = IsLocalRing.residue O' ⟨algebraMap E F a, (hO a).mpr a.2⟩) :
    (∀ (σ : O'.decompositionSubgroup E) (a : IsLocalRing.ResidueField O),
        σ • algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O') a =
          algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O') a) ∧
    Normal (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O') ∧
    ∀ τ : IsLocalRing.ResidueField O' ≃ₐ[IsLocalRing.ResidueField O] IsLocalRing.ResidueField O',
      ∃ σ : O'.decompositionSubgroup E, ∀ x : IsLocalRing.ResidueField O', σ • x = τ x := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_normal_residueField_and_forall_algEquiv_exists_smul_eq_of_isGalois.solution
end
section
namespace FermatProofs.S_ValuationSubring_sum_finrank_residueField_le_finrank_of_forall_mem_iff

namespace ResidueDegreeSumBound

open IsLocalRing

section valuationSubring

variable {F : Type*} [Field F]

theorem one_lt_valuation_of_not_mem (O : ValuationSubring F) {z : F} (hz : z ∉ O) :
    1 < O.valuation z := by
  rw [← not_le, O.valuation_le_one_iff]; exact hz

theorem ne_zero_of_not_mem (O : ValuationSubring F) {z : F} (hz : z ∉ O) : z ≠ 0 := by
  rintro rfl; exact hz (zero_mem O)

theorem residue_mk_eq_zero_iff (O : ValuationSubring F) {x : F} (hx : x ∈ O) :
    residue O ⟨x, hx⟩ = 0 ↔ O.valuation x < 1 := by
  rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem residue_mk_eq_residue_mk_iff (O : ValuationSubring F) {x y : F} (hx : x ∈ O)
    (hy : y ∈ O) : residue O ⟨x, hx⟩ = residue O ⟨y, hy⟩ ↔ O.valuation (x - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub]
  exact residue_mk_eq_zero_iff O (sub_mem hx hy)

theorem valuation_eq_one_of_residue_ne_zero (O : ValuationSubring F) {x : F} (hx : x ∈ O)
    (h : residue O ⟨x, hx⟩ ≠ 0) : O.valuation x = 1 := by
  rcases O.valuation_lt_one_or_eq_one ⟨x, hx⟩ with h1 | h1
  · exact absurd ((residue_mk_eq_zero_iff O hx).mpr h1) h
  · exact h1

theorem inv_mem_of_one_le (O : ValuationSubring F) {u : F} (hu : 1 ≤ O.valuation u) :
    u⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, map_inv₀]
  exact inv_le_one_of_one_le₀ hu

theorem inv_sub_one (O : ValuationSubring F) {u : F} (h1 : O.valuation (u - 1) < 1) :
    O.valuation u = 1 ∧ u⁻¹ ∈ O ∧ O.valuation (u⁻¹ - 1) < 1 := by
  have hu : O.valuation u = 1 := by
    have : u = 1 + (u - 1) := by ring
    rw [this]
    exact Valuation.map_one_add_of_lt _ h1
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu
    exact zero_ne_one hu
  refine ⟨hu, inv_mem_of_one_le O hu.ge, ?_⟩
  have : u⁻¹ - 1 = -(u⁻¹ * (u - 1)) := by
    rw [mul_sub, inv_mul_cancel₀ hu0, mul_one]; ring
  rw [this, Valuation.map_neg, map_mul, map_inv₀, hu, inv_one, one_mul]
  exact h1

theorem prod_sub_one (O : ValuationSubring F) {ι : Type*} (s : Finset ι) (f : ι → F)
    (hf : ∀ l ∈ s, f l ∈ O ∧ O.valuation (f l - 1) < 1) :
    (∏ l ∈ s, f l) ∈ O ∧ O.valuation (∏ l ∈ s, f l - 1) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [one_mem], by simp⟩
  | @insert a s ha ih =>
    obtain ⟨hmem, hv⟩ := ih fun l hl => hf l (Finset.mem_insert_of_mem hl)
    obtain ⟨hamem, hav⟩ := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha]
    refine ⟨mul_mem hamem hmem, ?_⟩
    have : f a * ∏ l ∈ s, f l - 1 = f a * (∏ l ∈ s, f l - 1) + (f a - 1) := by ring
    rw [this]
    apply Valuation.map_add_lt _ _ hav
    rw [map_mul]
    calc O.valuation (f a) * O.valuation (∏ l ∈ s, f l - 1)
        ≤ 1 * O.valuation (∏ l ∈ s, f l - 1) := by
          gcongr; exact (O.valuation_le_one_iff _).mpr hamem
      _ < 1 := by rwa [one_mul]

theorem geom_mem (O : ValuationSubring F) {z : F} (hz : z ∈ O) (m : ℕ) :
    (∑ k ∈ Finset.range m, z ^ k) ∈ O :=
  sum_mem fun k _ => pow_mem hz k

theorem residue_geom (O : ValuationSubring F) {z : F} (hz : z ∈ O) (m : ℕ) :
    residue O ⟨∑ k ∈ Finset.range m, z ^ k, geom_mem O hz m⟩ =
      ∑ k ∈ Finset.range m, (residue O ⟨z, hz⟩) ^ k := by
  have : (⟨∑ k ∈ Finset.range m, z ^ k, geom_mem O hz m⟩ : O) =
      ∑ k ∈ Finset.range m, (⟨z, hz⟩ : O) ^ k := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [SubmonoidClass.coe_pow]
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_pow _ _ _

theorem valuation_geom_sub_one_lt (O : ValuationSubring F) {z : F} (hz : z ∈ O)
    (hv : O.valuation z < 1) {m : ℕ} (hm : 1 ≤ m) :
    O.valuation ((∑ k ∈ Finset.range m, z ^ k) - 1) < 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have : (∑ k ∈ Finset.range (n + 1), z ^ k) - 1 = z * ∑ k ∈ Finset.range n, z ^ k := by
    rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => pow_succ' z k
  rw [this, map_mul]
  calc O.valuation z * O.valuation (∑ k ∈ Finset.range n, z ^ k) ≤ O.valuation z * 1 := by
        gcongr; exact (O.valuation_le_one_iff _).mpr (geom_mem O hz n)
    _ < 1 := by rwa [mul_one]

theorem valuation_le_valuation_geom (O : ValuationSubring F) {z : F} (hz : z ∉ O) {m : ℕ}
    (hm : 2 ≤ m) :
    (∑ k ∈ Finset.range m, z ^ k) ≠ 0 ∧
      O.valuation z ≤ O.valuation (∑ k ∈ Finset.range m, z ^ k) := by
  have h1 : 1 < O.valuation z := one_lt_valuation_of_not_mem O hz
  have hz0 : O.valuation z ≠ 0 := ne_zero_of_lt h1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hlt : O.valuation (∑ k ∈ Finset.range (n + 1), z ^ k) < O.valuation (z ^ (n + 1)) := by
    apply Valuation.map_sum_lt
    · rw [map_pow]; exact pow_ne_zero _ hz0
    · intro k hk
      rw [map_pow, map_pow]
      exact pow_lt_pow_right₀ h1 (Finset.mem_range.mp hk)
  have heq : O.valuation (∑ k ∈ Finset.range (n + 2), z ^ k) = O.valuation (z ^ (n + 1)) := by
    rw [Finset.sum_range_succ]
    exact Valuation.map_add_eq_of_lt_right _ hlt
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, map_zero, map_pow] at heq
    exact pow_ne_zero _ hz0 heq.symm
  · rw [heq, map_pow, pow_succ']
    calc O.valuation z = O.valuation z * 1 := (mul_one _).symm
      _ ≤ O.valuation z * O.valuation z ^ n := by gcongr; exact one_le_pow₀ h1.le

theorem geom_sum_ne_zero_of_not_dvd {K : Type*} [Field K] (a : K) [Decidable (a = 1)] {m : ℕ}
    (h : ¬ ((if a = 1 then ringChar K else orderOf a) ∣ m)) :
    (∑ k ∈ Finset.range m, a ^ k) ≠ 0 := by
  intro hs
  apply h
  split_ifs with ha
  · subst ha
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
    exact (ringChar.spec K m).mp hs
  · have hgeom := geom_sum_mul a m
    rw [hs, zero_mul, eq_comm, sub_eq_zero] at hgeom
    exact orderOf_dvd_of_pow_eq_one hgeom

theorem badMod_ne_one {K : Type*} [Field K] (a : K) [Decidable (a = 1)] :
    (if a = 1 then ringChar K else orderOf a) ≠ 1 := by
  split_ifs with ha
  · intro h1
    have h := ringChar.Nat.cast_ringChar (R := K)
    rw [h1, Nat.cast_one] at h
    exact one_ne_zero h
  · rwa [Ne, orderOf_eq_one_iff]

theorem exists_geom_sum_ne_zero {ι : Type*} [Fintype ι] (κ : ι → Type*) [∀ i, Field (κ i)]
    (a : ∀ i, κ i) : ∃ m : ℕ, 2 ≤ m ∧ ∀ i, (∑ k ∈ Finset.range m, a i ^ k) ≠ 0 := by
  classical
  let d : ι → ℕ := fun i => if a i = 1 then ringChar (κ i) else orderOf (a i)
  let M : ℕ := ∏ i, if d i = 0 then 1 else d i
  have hM : 0 < M := Finset.prod_pos fun i _ => by
    split_ifs with h <;> omega
  refine ⟨M + 1, by omega, fun i => geom_sum_ne_zero_of_not_dvd (a i) ?_⟩
  show ¬ d i ∣ M + 1
  intro hdvd
  by_cases h0 : d i = 0
  · rw [h0, zero_dvd_iff] at hdvd
    omega
  · have hdM : d i ∣ M := by
      have h : (if d i = 0 then 1 else d i) ∣ M :=
        Finset.dvd_prod_of_mem (fun i => if d i = 0 then 1 else d i) (Finset.mem_univ i)
      rwa [if_neg h0] at h
    have h1 : d i ∣ 1 := (Nat.dvd_add_right hdM).mp hdvd
    exact badMod_ne_one (a i) (Nat.dvd_one.mp h1)

theorem exists_mem_lt_one_not_mem (O₁ O₂ : ValuationSubring F) (h₁₂ : ¬ O₁ ≤ O₂)
    (h₂₁ : ¬ O₂ ≤ O₁) : ∃ t ∈ O₁, O₁.valuation t < 1 ∧ t ∉ O₂ := by
  by_contra H
  push Not at H
  obtain ⟨x, hx₁, hx₂⟩ := SetLike.not_le_iff_exists.mp h₁₂
  apply h₂₁
  intro w hw₂
  by_contra hw₁
  have hw0 : w ≠ 0 := ne_zero_of_not_mem O₁ hw₁
  have hwinv : w⁻¹ ∈ O₁ := (O₁.mem_or_inv_mem w).resolve_left hw₁
  have hvw : O₁.valuation w⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (one_lt_valuation_of_not_mem O₁ hw₁)
  have hlt : O₁.valuation (x * w⁻¹) < 1 := by
    rw [map_mul]
    calc O₁.valuation x * O₁.valuation w⁻¹ ≤ 1 * O₁.valuation w⁻¹ := by
          gcongr; exact (O₁.valuation_le_one_iff x).mpr hx₁
      _ < 1 := by rwa [one_mul]
  have ht : x * w⁻¹ ∈ O₂ := H _ (mul_mem hx₁ hwinv) hlt
  apply hx₂
  have : x = x * w⁻¹ * w := by rw [inv_mul_cancel_right₀ hw0]
  rw [this]
  exact mul_mem ht hw₂

theorem exists_lift {ι : Type*} [Fintype ι] (O' : ι → ValuationSubring F)
    (hinc : ∀ i l, i ≠ l → ¬ O' i ≤ O' l) (j : ι) {y : F} (hy : y ∈ O' j) :
    ∃ r : F, (∀ i, r ∈ O' i) ∧ (O' j).valuation (r - y) < 1 ∧
      ∀ i, i ≠ j → (O' i).valuation r < 1 := by
  classical

  have hA : ∀ l, ∃ t : F, l ≠ j → (t ∈ O' j ∧ (O' j).valuation t < 1 ∧ t ∉ O' l) := by
    intro l
    by_cases hl : l = j
    · exact ⟨0, fun h => (h hl).elim⟩
    · obtain ⟨t, ht, hv, hn⟩ :=
        exists_mem_lt_one_not_mem (O' j) (O' l) (hinc j l (Ne.symm hl)) (hinc l j hl)
      exact ⟨t, fun _ => ⟨ht, hv, hn⟩⟩
  choose t ht using hA

  let a : ∀ q : ι × ι, ResidueField (O' q.2) := fun q =>
    if h : t q.1 * y ∈ O' q.2 then residue (O' q.2) ⟨t q.1 * y, h⟩ else 0
  obtain ⟨m, hm2, hgood⟩ := exists_geom_sum_ne_zero (fun q : ι × ι => ResidueField (O' q.2)) a
  let u : ι → F := fun l => ∑ k ∈ Finset.range m, (t l * y) ^ k

  have hF1 : ∀ l i, t l * y ∈ O' i → u l ∈ O' i ∧ (O' i).valuation (u l) = 1 := by
    intro l i hz
    refine ⟨geom_mem _ hz m, valuation_eq_one_of_residue_ne_zero _ (geom_mem _ hz m) ?_⟩
    rw [residue_geom _ hz m]
    have := hgood (l, i)
    simp only [a, dif_pos hz] at this
    exact this

  have hF2 : ∀ l i, t l * y ∉ O' i → u l ≠ 0 ∧ (O' i).valuation (t l * y) ≤
      (O' i).valuation (u l) := fun l i hz => valuation_le_valuation_geom _ hz hm2

  have hF3 : ∀ l i, (u l)⁻¹ ∈ O' i := by
    intro l i
    by_cases hz : t l * y ∈ O' i
    · exact inv_mem_of_one_le _ (hF1 l i hz).2.ge
    · exact inv_mem_of_one_le _
        ((one_lt_valuation_of_not_mem _ hz).le.trans (hF2 l i hz).2)

  have hF4 : ∀ l, l ≠ j → (O' j).valuation ((u l)⁻¹ - 1) < 1 := by
    intro l hl
    obtain ⟨htj, hvt, -⟩ := ht l hl
    have hz : t l * y ∈ O' j := mul_mem htj hy
    have hvz : (O' j).valuation (t l * y) < 1 := by
      rw [map_mul]
      calc (O' j).valuation (t l) * (O' j).valuation y ≤ (O' j).valuation (t l) * 1 := by
            gcongr; exact ((O' j).valuation_le_one_iff y).mpr hy
        _ < 1 := by rwa [mul_one]
    exact (inv_sub_one _ (valuation_geom_sub_one_lt _ hz hvz (by omega : 1 ≤ m))).2.2

  have hkey : ∀ i, i ≠ j → (O' i).valuation (y * (u i)⁻¹) < 1 := by
    intro i hij
    obtain ⟨-, -, hti⟩ := ht i hij
    have h1t : 1 < (O' i).valuation (t i) := one_lt_valuation_of_not_mem _ hti
    by_contra hge
    rw [not_lt] at hge
    have hlt : 1 < (O' i).valuation (t i) * (O' i).valuation (y * (u i)⁻¹) :=
      one_lt_mul_of_lt_of_le' h1t hge
    rw [← map_mul, ← mul_assoc] at hlt
    by_cases hz : t i * y ∈ O' i
    · obtain ⟨-, hvu⟩ := hF1 i i hz
      have : (O' i).valuation (t i * y * (u i)⁻¹) ≤ 1 := by
        rw [map_mul, map_inv₀, hvu, inv_one, mul_one]
        exact ((O' i).valuation_le_one_iff _).mpr hz
      exact absurd hlt (not_lt.mpr this)
    · obtain ⟨hu0, hzu⟩ := hF2 i i hz
      have hvu0 : (O' i).valuation (u i) ≠ 0 := (map_ne_zero _).mpr hu0
      have : (O' i).valuation (t i * y * (u i)⁻¹) ≤ 1 := by
        rw [map_mul, map_inv₀]
        calc (O' i).valuation (t i * y) * ((O' i).valuation (u i))⁻¹
            ≤ (O' i).valuation (u i) * ((O' i).valuation (u i))⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ hvu0
      exact absurd hlt (not_lt.mpr this)

  have hR3 : ∀ i, i ≠ j →
      (O' i).valuation (y * ∏ l ∈ Finset.univ.erase j, (u l)⁻¹) < 1 := by
    intro i hij
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ hi, ← mul_assoc]
    have hrest : ∏ l ∈ (Finset.univ.erase j).erase i, (O' i).valuation (u l)⁻¹ ≤ 1 :=
      Finset.prod_le_one' fun l _ => ((O' i).valuation_le_one_iff _).mpr (hF3 l i)
    calc (O' i).valuation y * (O' i).valuation (u i)⁻¹ *
          ∏ l ∈ (Finset.univ.erase j).erase i, (O' i).valuation (u l)⁻¹
        ≤ (O' i).valuation y * (O' i).valuation (u i)⁻¹ * 1 := by gcongr
      _ = (O' i).valuation (y * (u i)⁻¹) := by rw [mul_one, map_mul]
      _ < 1 := hkey i hij
  refine ⟨y * ∏ l ∈ Finset.univ.erase j, (u l)⁻¹, ?_, ?_, hR3⟩
  · intro i
    by_cases hij : i = j
    · subst hij
      exact mul_mem hy (prod_mem fun l _ => hF3 l i)
    · exact ((O' i).valuation_le_one_iff _).mp (hR3 i hij).le
  · have hP := prod_sub_one (O' j) (Finset.univ.erase j) (fun l => (u l)⁻¹)
      fun l hl => ⟨hF3 l j, hF4 l (Finset.ne_of_mem_erase hl)⟩
    have : y * ∏ l ∈ Finset.univ.erase j, (u l)⁻¹ - y =
        y * (∏ l ∈ Finset.univ.erase j, (u l)⁻¹ - 1) := by ring
    rw [this, map_mul]
    calc (O' j).valuation y * (O' j).valuation (∏ l ∈ Finset.univ.erase j, (u l)⁻¹ - 1)
        ≤ 1 * (O' j).valuation (∏ l ∈ Finset.univ.erase j, (u l)⁻¹ - 1) := by
          gcongr; exact ((O' j).valuation_le_one_iff y).mpr hy
      _ < 1 := by rw [one_mul]; exact hP.2

end valuationSubring

section algebraic

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

theorem eq_of_le_of_over [Algebra.IsAlgebraic E F] (O : ValuationSubring E)
    {O₁ O₂ : ValuationSubring F} (hle : O₁ ≤ O₂)
    (h₁ : ∀ x : E, algebraMap E F x ∈ O₁ ↔ x ∈ O)
    (h₂ : ∀ x : E, algebraMap E F x ∈ O₂ ↔ x ∈ O) : O₁ = O₂ := by
  classical
  refine le_antisymm hle ?_
  intro x hx₂
  by_contra hx₁
  have hx0 : x ≠ 0 := ne_zero_of_not_mem O₁ hx₁
  have hy₁ : x⁻¹ ∈ O₁ := (O₁.mem_or_inv_mem x).resolve_left hx₁
  have hvy : O₁.valuation x⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (one_lt_valuation_of_not_mem O₁ hx₁)
  have hy0 : x⁻¹ ≠ 0 := inv_ne_zero hx0

  obtain ⟨p, hp0, hpy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := E) x⁻¹
  set v := O₁.valuation with hvdef
  let τ : ℕ → F := fun k => algebraMap E F (p.coeff k) * x⁻¹ ^ k
  have hsum : ∑ k ∈ Finset.range (p.natDegree + 1), τ k = 0 := by
    simp only [τ]
    rw [Polynomial.aeval_eq_sum_range] at hpy
    simpa only [Algebra.smul_def] using hpy
  set T := (Finset.range (p.natDegree + 1)).filter fun k => p.coeff k ≠ 0 with hTdef
  have hmemT : ∀ k, k ∈ T → p.coeff k ≠ 0 := fun k hk => (Finset.mem_filter.mp hk).2
  have hT : ∑ k ∈ T, τ k = 0 := by
    rw [hTdef, Finset.sum_filter_of_ne]
    · exact hsum
    · intro k _ hk h0
      apply hk
      simp only [τ, h0, map_zero, zero_mul]
  have hτ0 : ∀ k ∈ T, τ k ≠ 0 := fun k hk =>
    mul_ne_zero ((map_ne_zero _).mpr (hmemT k hk)) (pow_ne_zero _ hy0)
  have hTne : T.Nonempty := ⟨p.natDegree, Finset.mem_filter.mpr ⟨Finset.self_mem_range_succ _,
    by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0⟩⟩
  obtain ⟨k₀, hk₀, hmax⟩ := T.exists_max_image (fun k => v (τ k)) hTne

  have hk₁ : ∃ k₁ ∈ T, k₁ ≠ k₀ ∧ v (τ k₁) = v (τ k₀) := by
    by_contra H
    push Not at H
    have hlt : ∀ k ∈ T.erase k₀, v (τ k) < v (τ k₀) := fun k hk =>
      lt_of_le_of_ne (hmax k (Finset.mem_of_mem_erase hk))
        (H k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
    have hne : v (τ k₀) ≠ 0 := (map_ne_zero v).mpr (hτ0 k₀ hk₀)
    have h1 : v (∑ k ∈ T.erase k₀, τ k) < v (τ k₀) := Valuation.map_sum_lt v hne hlt
    have h2 : v (∑ k ∈ T, τ k) = v (τ k₀) := by
      rw [← Finset.add_sum_erase T τ hk₀]
      exact Valuation.map_add_eq_of_lt_left _ h1
    rw [hT, map_zero] at h2
    exact hne h2.symm
  obtain ⟨k₁, hk₁T, hne, heqv⟩ := hk₁

  have key : ∀ a b : ℕ, a ∈ T → b ∈ T → a < b → v (τ a) = v (τ b) → False := by
    intro a b ha hb hab hv
    have hca : p.coeff a ≠ 0 := hmemT a ha
    have hcb : p.coeff b ≠ 0 := hmemT b hb
    have hc0 : p.coeff a / p.coeff b ≠ 0 := div_ne_zero hca hcb
    have hya : v (x⁻¹ ^ a) ≠ 0 := (map_ne_zero v).mpr (pow_ne_zero _ hy0)
    have hcb' : v (algebraMap E F (p.coeff b)) ≠ 0 :=
      (map_ne_zero v).mpr ((map_ne_zero _).mpr hcb)

    have hvc : v (algebraMap E F (p.coeff a / p.coeff b)) = v (x⁻¹ ^ (b - a)) := by
      have hpow : x⁻¹ ^ b = x⁻¹ ^ a * x⁻¹ ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_cancel' hab.le]
      have hv' : v (algebraMap E F (p.coeff a)) * v (x⁻¹ ^ a) =
          v (algebraMap E F (p.coeff b)) * (v (x⁻¹ ^ a) * v (x⁻¹ ^ (b - a))) := by
        have := hv
        simp only [τ, map_mul, hpow] at this
        exact this
      have h' : v (algebraMap E F (p.coeff a)) =
          v (x⁻¹ ^ (b - a)) * v (algebraMap E F (p.coeff b)) := by
        apply mul_right_cancel₀ hya
        rw [hv']; ac_rfl
      rw [map_div₀, map_div₀, div_eq_iff hcb', h']
    have hvc1 : v (algebraMap E F (p.coeff a / p.coeff b)) < 1 := by
      rw [hvc, map_pow]
      exact pow_lt_one₀ zero_le' hvy (Nat.sub_ne_zero_of_lt hab)

    have hcinv : (p.coeff a / p.coeff b)⁻¹ ∉ O := by
      intro hmem
      have h1' : algebraMap E F (p.coeff a / p.coeff b)⁻¹ ∈ O₁ := (h₁ _).mpr hmem
      rw [map_inv₀, ← O₁.valuation_le_one_iff, map_inv₀] at h1'
      have hc'0 : v (algebraMap E F (p.coeff a / p.coeff b)) ≠ 0 :=
        (map_ne_zero v).mpr ((map_ne_zero _).mpr hc0)
      exact not_lt.mpr h1' ((one_lt_inv₀ (zero_lt_iff.mpr hc'0)).mpr hvc1)

    obtain ⟨u, hu⟩ := (O₁.valuation_eq_iff _ _).mp hvc
    have hmem₂ : algebraMap E F (p.coeff a / p.coeff b)⁻¹ ∈ O₂ := by
      rw [map_inv₀, ← hu, mul_inv, ← inv_pow, inv_inv]
      refine mul_mem ?_ (pow_mem hx₂ _)
      have hmul : ((u : O₁) : F) * (((u⁻¹ : O₁ˣ) : O₁) : F) = 1 := by
        rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
      rw [inv_eq_of_mul_eq_one_right hmul]
      exact hle ((u⁻¹ : O₁ˣ) : O₁).2
    exact hcinv ((h₂ _).mp hmem₂)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key k₁ k₀ hk₁T hk₀ h heqv
  · exact key k₀ k₁ hk₀ hk₁T h heqv.symm

end algebraic

section linearAlgebra

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

theorem finite_and_finrank_le [FiniteDimensional E F] (O : ValuationSubring E)
    {V : Type*} [AddCommGroup V] [Module (ResidueField O) V] (S : Set F) (ψ : F → V)
    (hψ : ∀ (s : Finset V) (c : V → O) (y : V → F), (∀ v ∈ s, y v ∈ S) →
      ψ (∑ v ∈ s, algebraMap E F (c v) * y v) = ∑ v ∈ s, residue O (c v) • ψ (y v))
    (hsurj : ∀ w : V, ∃ x ∈ S, ψ x = w) :
    Module.Finite (ResidueField O) V ∧
      Module.finrank (ResidueField O) V ≤ Module.finrank E F := by
  classical
  choose y hyS hyψ using hsurj
  have hrank : Module.rank (ResidueField O) V ≤ Module.finrank E F := by
    apply rank_le
    intro s hs

    have hli : LinearIndependent E (fun i : s => y i) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      beta_reduce at hg
      by_contra hne
      push Not at hne
      obtain ⟨i₁, hi₁⟩ := hne
      obtain ⟨i₀, -, hmax⟩ :=
        Finset.univ.exists_max_image (fun i : s => O.valuation (g i)) ⟨i₁, Finset.mem_univ _⟩
      have hg0 : g i₀ ≠ 0 := by
        intro h0
        have h := hmax i₁ (Finset.mem_univ _)
        rw [h0, map_zero, le_zero_iff, map_eq_zero] at h
        exact hi₁ h
      have hv0 : O.valuation (g i₀) ≠ 0 := (map_ne_zero _).mpr hg0
      have hmem : ∀ i, (g i₀)⁻¹ * g i ∈ O := by
        intro i
        rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
        calc (O.valuation (g i₀))⁻¹ * O.valuation (g i)
            ≤ (O.valuation (g i₀))⁻¹ * O.valuation (g i₀) := by
              gcongr; exact hmax i (Finset.mem_univ _)
          _ = 1 := inv_mul_cancel₀ hv0
      let c : V → O := fun v => if h : v ∈ s then ⟨(g i₀)⁻¹ * g ⟨v, h⟩, hmem ⟨v, h⟩⟩ else 0
      have hc : ∀ i : s, c i = ⟨(g i₀)⁻¹ * g i, hmem i⟩ := fun i => by
        simp only [c, dif_pos i.2, Subtype.coe_eta]
      have hsum : ∑ v ∈ s, algebraMap E F (c v) * y v = 0 := by
        rw [← Finset.sum_coe_sort]
        have : ∀ i : s, algebraMap E F (c i) * y i = algebraMap E F (g i₀)⁻¹ * (g i • y i) := by
          intro i
          rw [hc i, Algebra.smul_def, map_mul, mul_assoc]
        simp_rw [this]
        rw [← Finset.mul_sum, hg, mul_zero]
      have h0 : ψ 0 = 0 := by
        have := hψ ∅ c y (by simp)
        simpa using this
      have hrel : ∑ v ∈ s, residue O (c v) • ψ (y v) = 0 := by
        rw [← hψ s c y fun v _ => hyS v, hsum, h0]
      have hrel' : ∑ i : s, residue O (c i) • (i : V) = 0 := by
        rw [← Finset.sum_coe_sort] at hrel
        simpa only [hyψ] using hrel
      have h1 : residue O (c i₀) = 0 :=
        Fintype.linearIndependent_iff.mp hs (fun i => residue O (c i)) hrel' i₀
      rw [hc i₀] at h1
      have hone : (⟨(g i₀)⁻¹ * g i₀, hmem i₀⟩ : O) = 1 := Subtype.ext (inv_mul_cancel₀ hg0)
      rw [hone, map_one] at h1
      exact one_ne_zero h1
    have := hli.fintype_card_le_finrank
    simpa using this
  have hfin : Module.Finite (ResidueField O) V := by
    rw [← Module.rank_lt_aleph0_iff]
    exact lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0)
  exact ⟨hfin, Module.finrank_le_of_rank_le hrank⟩

end linearAlgebra

theorem result {E F : Type*} [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]
    (O : ValuationSubring E) {ι : Type*} [Fintype ι] (O' : ι → ValuationSubring F)
    (hinj : Function.Injective O')
    (hO : ∀ (j : ι) (x : E), algebraMap E F x ∈ O' j ↔ x ∈ O)
    [∀ j, Algebra (ResidueField O) (ResidueField (O' j))]
    (hcompat : ∀ (j : ι) (a : O), algebraMap (ResidueField O) (ResidueField (O' j))
        (residue O a) = residue (O' j) ⟨algebraMap E F a, (hO j a).mpr a.2⟩) :
    (∀ j, FiniteDimensional (ResidueField O) (ResidueField (O' j))) ∧
      ∑ j, Module.finrank (ResidueField O) (ResidueField (O' j)) ≤ Module.finrank E F := by
  classical

  have hinc : ∀ i l, i ≠ l → ¬ O' i ≤ O' l := fun i l hil hle =>
    hil (hinj (eq_of_le_of_over O hle (hO i) (hO l)))

  let ψ : F → ∀ j, ResidueField (O' j) := fun x j =>
    if h : x ∈ O' j then residue (O' j) ⟨x, h⟩ else 0
  have hψ_mem : ∀ (x : F) (j : ι) (h : x ∈ O' j), ψ x j = residue (O' j) ⟨x, h⟩ :=
    fun x j h => dif_pos h
  let S : Set F := {x | ∀ j, x ∈ O' j}
  have hS : ∀ x, x ∈ S ↔ ∀ j, x ∈ O' j := fun x => Iff.rfl

  have hψ : ∀ (s : Finset (∀ j, ResidueField (O' j))) (c : (∀ j, ResidueField (O' j)) → O)
      (y : (∀ j, ResidueField (O' j)) → F), (∀ v ∈ s, y v ∈ S) →
      ψ (∑ v ∈ s, algebraMap E F (c v) * y v) = ∑ v ∈ s, residue O (c v) • ψ (y v) := by
    intro s c y hyS
    funext j
    have hmem : ∀ v ∈ s, algebraMap E F (c v) * y v ∈ O' j := fun v hv =>
      mul_mem ((hO j _).mpr (c v).2) ((hS _).mp (hyS v hv) j)
    have hsum_mem : (∑ v ∈ s, algebraMap E F (c v) * y v) ∈ O' j := sum_mem hmem
    rw [hψ_mem _ j hsum_mem, Finset.sum_apply]
    have heq : (⟨∑ v ∈ s, algebraMap E F (c v) * y v, hsum_mem⟩ : O' j) =
        ∑ v ∈ s.attach, (⟨algebraMap E F (c v), (hO j _).mpr (c v).2⟩ : O' j) *
          ⟨y v, (hS _).mp (hyS v v.2) j⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [MulMemClass.coe_mul]
      exact (Finset.sum_attach s fun v => algebraMap E F (c v) * y v).symm
    rw [heq, map_sum, ← Finset.sum_attach s fun v => (residue O (c v) • ψ (y v)) j]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, Pi.smul_apply, hψ_mem _ j ((hS _).mp (hyS v v.2) j), Algebra.smul_def,
      hcompat j (c v)]

  have hsurj : ∀ w : ∀ j, ResidueField (O' j), ∃ x ∈ S, ψ x = w := by
    intro w
    have hr : ∀ j, ∃ r : F, (∀ i, r ∈ O' i) ∧ ψ r j = w j ∧ ∀ i, i ≠ j → ψ r i = 0 := by
      intro j
      obtain ⟨yj, hyj⟩ := residue_surjective (w j)
      obtain ⟨r, hrmem, hrj, hri⟩ := exists_lift O' hinc j yj.2
      refine ⟨r, hrmem, ?_, ?_⟩
      · rw [hψ_mem r j (hrmem j), ← hyj]
        exact (residue_mk_eq_residue_mk_iff (O' j) (hrmem j) yj.2).mpr hrj
      · intro i hij
        rw [hψ_mem r i (hrmem i)]
        exact (residue_mk_eq_zero_iff (O' i) (hrmem i)).mpr (hri i hij)
    choose r hrmem hrj hri using hr
    refine ⟨∑ j, r j, (hS _).mpr fun i => sum_mem fun j _ => hrmem j i, ?_⟩
    funext i
    have hmem : (∑ j, r j) ∈ O' i := sum_mem fun j _ => hrmem j i
    rw [hψ_mem _ i hmem]
    have heq : (⟨∑ j, r j, hmem⟩ : O' i) = ∑ j, (⟨r j, hrmem j i⟩ : O' i) :=
      Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum])
    rw [heq, map_sum, Finset.sum_eq_single i]
    · rw [← hψ_mem (r i) i (hrmem i i)]; exact hrj i
    · intro j _ hji
      rw [← hψ_mem (r j) i (hrmem j i)]; exact hri j i (Ne.symm hji)
    · intro h; exact (h (Finset.mem_univ i)).elim
  obtain ⟨hfin, hle⟩ := finite_and_finrank_le O S ψ hψ hsurj
  haveI := hfin
  have hfinj : ∀ j, FiniteDimensional (ResidueField O) (ResidueField (O' j)) := fun j =>
    Module.Finite.of_surjective
      (LinearMap.proj (R := ResidueField O) (φ := fun j => ResidueField (O' j)) j)
      (LinearMap.proj_surjective j)
  refine ⟨hfinj, ?_⟩
  haveI : ∀ j, Module.Finite (ResidueField O) (ResidueField (O' j)) := hfinj
  rw [← Module.finrank_pi_fintype (ResidueField O) (M := fun j => ResidueField (O' j))]
  exact hle

end ResidueDegreeSumBound

theorem solution
    {E F : Type*} [Field E] [Field F] [Algebra E F]
    [FiniteDimensional E F]
    (O : ValuationSubring E)
    {ι : Type*} [Fintype ι]
    (O' : ι → ValuationSubring F)
    (hinj : Function.Injective O')
    (hO : ∀ (j : ι) (x : E), algebraMap E F x ∈ O' j ↔ x ∈ O)
    [∀ j, Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (O' j))]
    (hcompat : ∀ (j : ι) (a : O), algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (O' j))
        (IsLocalRing.residue O a) = IsLocalRing.residue (O' j) ⟨algebraMap E F a, (hO j a).mpr a.2⟩) :
    (∀ j, FiniteDimensional (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (O' j))) ∧
      ∑ j, Module.finrank (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (O' j)) ≤ Module.finrank E F :=
  ResidueDegreeSumBound.result O O' hinj hO hcompat
end S_ValuationSubring_sum_finrank_residueField_le_finrank_of_forall_mem_iff
end FermatProofs
end
section

theorem ValuationSubring.sum_finrank_residueField_le_finrank_of_forall_mem_iff
    {E F : Type*} [Field E] [Field F] [Algebra E F]
    [FiniteDimensional E F]
    (O : ValuationSubring E)
    {ι : Type*} [Fintype ι]
    (O' : ι → ValuationSubring F)
    (hinj : Function.Injective O')
    (hO : ∀ (j : ι) (x : E), algebraMap E F x ∈ O' j ↔ x ∈ O)
    [∀ j, Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (O' j))]
    (hcompat : ∀ (j : ι) (a : O), algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (O' j))
        (IsLocalRing.residue O a) = IsLocalRing.residue (O' j) ⟨algebraMap E F a, (hO j a).mpr a.2⟩) :
    (∀ j, FiniteDimensional (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (O' j))) ∧
      ∑ j, Module.finrank (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (O' j)) ≤ Module.finrank E F := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_sum_finrank_residueField_le_finrank_of_forall_mem_iff.solution
end
section
namespace FermatProofs.S_ValuationSubring_exists_isFrobeniusAt_pow_of_isDiscreteValuationRing

set_option autoImplicit false

open scoped Pointwise
open IsLocalRing

namespace FrobeniusPowerDVR

section ResAlg

variable {E : Type*} {M : Type*} [Field E] [Field M] [Algebra E M]

def inclHom (O : ValuationSubring E) (W : ValuationSubring M)
    (h : ∀ x : E, algebraMap E M x ∈ W ↔ x ∈ O) : O →+* W where
  toFun x := ⟨algebraMap E M x, (h x).mpr x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[scoped simp] theorem coe_inclHom (O : ValuationSubring E) (W : ValuationSubring M)
    (h : ∀ x : E, algebraMap E M x ∈ W ↔ x ∈ O) (x : O) :
    ((inclHom O W h x : W) : M) = algebraMap E M x := rfl

scoped instance isLocalHom_inclHom (O : ValuationSubring E) (W : ValuationSubring M)
    (h : ∀ x : E, algebraMap E M x ∈ W ↔ x ∈ O) : IsLocalHom (inclHom O W h) := by
  constructor
  intro x hx
  have hx0 : (x : E) ≠ 0 := by
    rintro h0
    apply hx.ne_zero
    exact Subtype.ext (by simp [h0])
  have hinv : (algebraMap E M x)⁻¹ ∈ W := by
    have h1 : W.valuation (algebraMap E M x) = 1 := (W.valuation_eq_one_iff _).mp hx
    rw [← W.valuation_le_one_iff, map_inv₀, h1, inv_one]
  have hxinvO : (x : E)⁻¹ ∈ O := by
    rw [← h, map_inv₀]
    exact hinv
  exact isUnit_iff_exists_inv.mpr ⟨⟨(x : E)⁻¹, hxinvO⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

@[reducible] noncomputable def resAlg (O : ValuationSubring E) (W : ValuationSubring M)
    (h : ∀ x : E, algebraMap E M x ∈ W ↔ x ∈ O) :
    Algebra (ResidueField O) (ResidueField W) :=
  (ResidueField.map (inclHom O W h)).toAlgebra

theorem resAlg_algebraMap_residue (O : ValuationSubring E) (W : ValuationSubring M)
    (h : ∀ x : E, algebraMap E M x ∈ W ↔ x ∈ O) (a : O) :
    letI := resAlg O W h
    algebraMap (ResidueField O) (ResidueField W) (residue O a) =
      residue W ⟨algebraMap E M a, (h a).mpr a.2⟩ := rfl

theorem residueField_map_surjective (O : ValuationSubring E) (W : ValuationSubring M)
    (h : ∀ x : E, algebraMap E M x ∈ W ↔ x ∈ O)
    (hsurj : ∀ w : W, ∃ a : O, w - inclHom O W h a ∈ maximalIdeal W) :
    Function.Surjective (ResidueField.map (inclHom O W h)) := by
  intro y
  obtain ⟨w, rfl⟩ := residue_surjective y
  obtain ⟨a, ha⟩ := hsurj w
  refine ⟨residue O a, ?_⟩
  rw [ResidueField.map_residue]
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have := Submodule.neg_mem _ ha
  rwa [neg_sub] at this

end ResAlg

section Basic

variable {K N : Type*} [Field K] [Field N] [Algebra K N]

theorem mem_nonunits_iff_eq_zero_or_inv_notMem (W : ValuationSubring N) (x : N) :
    x ∈ W.nonunits ↔ x = 0 ∨ x⁻¹ ∉ W := by
  by_cases hx : x = 0
  · subst hx
    simp only [true_or, iff_true]
    rw [ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one
  · rw [ValuationSubring.mem_nonunits_iff, ← W.valuation_le_one_iff, map_inv₀]
    have h0 : 0 < W.valuation x := (Valuation.pos_iff _).mpr hx
    rw [inv_le_one₀ h0, not_le]
    simp [hx]

theorem coe_smul_mem (W : ValuationSubring N) (σ : W.decompositionSubgroup K) (w : W) :
    ((σ • w : W) : N) = (σ : N ≃ₐ[K] N) w := rfl

theorem smul_residue (W : ValuationSubring N) (σ : W.decompositionSubgroup K) (w : W) :
    σ • residue W w = residue W (σ • w) := rfl

theorem smul_residue_eq_pow_iff (W : ValuationSubring N) (σ : W.decompositionSubgroup K) (w : W)
    (q : ℕ) :
    σ • residue W w = residue W w ^ q ↔ (σ : N ≃ₐ[K] N) w - (w : N) ^ q ∈ W.nonunits := by
  rw [smul_residue, ← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ← ValuationSubring.coe_mem_nonunits_iff]
  rfl

theorem mem_smul_iff (W : ValuationSubring N) (σ : N ≃ₐ[K] N) (x : N) :
    x ∈ σ • W ↔ σ.symm x ∈ W :=
  ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem

theorem smul_eq_of_forall_mem_iff (W : ValuationSubring N) (σ : N ≃ₐ[K] N)
    (h : ∀ x : N, x ∈ W ↔ σ x ∈ W) : σ • W = W := by
  ext x
  rw [mem_smul_iff, h (σ.symm x), AlgEquiv.apply_symm_apply]

end Basic

section FrobAut

theorem exists_algEquiv_apply_eq_pow_natCard (k κ : Type*) [Field k] [Finite k] [Field κ]
    [Algebra k κ] [Algebra.IsAlgebraic k κ] :
    ∃ τ : κ ≃ₐ[k] κ, ∀ x : κ, τ x = x ^ Nat.card k := by
  classical
  letI : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' k
  haveI := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  haveI : PerfectField κ := Algebra.IsAlgebraic.perfectField (K := k)
  have hq : Nat.card k = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  let e : κ ≃+* κ := iterateFrobeniusEquiv κ p n
  have he : ∀ x : κ, e x = x ^ Nat.card k := fun x => by
    rw [hq]; exact iterateFrobeniusEquiv_def κ p n x
  refine ⟨AlgEquiv.ofRingEquiv (f := e) (fun a => ?_), fun x => he x⟩
  rw [he, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

end FrobAut

section Infinite

variable {E L : Type*} [Field E] [Field L] [Algebra E L]
variable (O : ValuationSubring E) (W : ValuationSubring L)

def good (q : ℕ) (M : IntermediateField E L) : Set (L ≃ₐ[E] L) :=
  {σ | ∀ x : L, x ∈ M → (x ∈ W ↔ σ x ∈ W) ∧ (x ∈ W → σ x - x ^ q ∈ W.nonunits)}

variable {W}

theorem good_antitone (q : ℕ) {M M' : IntermediateField E L} (hMM' : M ≤ M') :
    good W q M' ⊆ good W q M := fun _ hσ x hx => hσ x (hMM' hx)

theorem mul_mem_good_iff (q : ℕ) (M : IntermediateField E L) (σ τ : L ≃ₐ[E] L)
    (hτ : τ ∈ M.fixingSubgroup) : σ * τ ∈ good W q M ↔ σ ∈ good W q M := by
  have hτx : ∀ x : L, x ∈ M → τ x = x := fun x hx => hτ ⟨x, hx⟩
  constructor
  · intro h x hx
    have := h x hx
    rwa [AlgEquiv.mul_apply, hτx x hx] at this
  · intro h x hx
    rw [AlgEquiv.mul_apply, hτx x hx]
    exact h x hx

theorem isOpen_of_mul_mem_iff (M : IntermediateField E L) [FiniteDimensional E M]
    (S : Set (L ≃ₐ[E] L))
    (hS : ∀ σ τ : L ≃ₐ[E] L, τ ∈ M.fixingSubgroup → (σ * τ ∈ S ↔ σ ∈ S)) : IsOpen S := by
  rw [isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨σ • (M.fixingSubgroup : Set (L ≃ₐ[E] L)), ?_,
    (IntermediateField.fixingSubgroup_isOpen M).leftCoset σ, ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (hS σ τ hτ).mpr hσ
  · exact ⟨1, M.fixingSubgroup.one_mem, mul_one σ⟩

theorem isClosed_good (q : ℕ) (M : IntermediateField E L) [FiniteDimensional E M] :
    IsClosed (good W q M) := by
  rw [← isOpen_compl_iff]
  refine isOpen_of_mul_mem_iff M _ fun σ τ hτ => ?_
  simp only [Set.mem_compl_iff]
  exact not_congr (mul_mem_good_iff q M σ τ hτ)

variable (W)

theorem good_nonempty [Normal E L] [Finite (ResidueField O)]
    (hW : ∀ x : E, algebraMap E L x ∈ W ↔ x ∈ O)
    (M : IntermediateField E L) [FiniteDimensional E M] [IsGalois E M] :
    (good W (Nat.card (ResidueField O)) M).Nonempty := by
  classical
  set WM : ValuationSubring M := W.comap (algebraMap M L) with hWMdef
  have hWM : ∀ x : E, algebraMap E M x ∈ WM ↔ x ∈ O := fun x => by
    rw [hWMdef, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hW x
  letI := resAlg O WM hWM
  obtain ⟨-, hnormal, hlift⟩ :=
    ValuationSubring.normal_residueField_and_forall_algEquiv_exists_smul_eq_of_isGalois
      (E := E) (F := M) O WM hWM (fun a => resAlg_algebraMap_residue O WM hWM a)
  haveI := hnormal
  obtain ⟨τ, hτ⟩ := exists_algEquiv_apply_eq_pow_natCard (ResidueField O) (ResidueField WM)
  obtain ⟨σM, hσM⟩ := hlift τ
  set g : M ≃ₐ[E] M := (σM : M ≃ₐ[E] M) with hgdef
  have hgWM : g • WM = WM := σM.2
  refine ⟨g.liftNormal L, fun x hx => ?_⟩
  have hxL : x = algebraMap M L ⟨x, hx⟩ := rfl
  have hσx : g.liftNormal L x = algebraMap M L (g ⟨x, hx⟩) := by
    conv_lhs => rw [hxL]
    exact g.liftNormal_commutes L ⟨x, hx⟩
  constructor
  · rw [hσx]
    have h1 : x ∈ W ↔ (⟨x, hx⟩ : M) ∈ WM := by
      rw [hWMdef, ValuationSubring.mem_comap]; exact Iff.rfl
    have h2 : algebraMap M L (g ⟨x, hx⟩) ∈ W ↔ g ⟨x, hx⟩ ∈ WM := by
      rw [hWMdef, ValuationSubring.mem_comap]
    rw [h1, h2]
    conv_rhs => rw [← hgWM]
    exact ValuationSubring.smul_mem_pointwise_smul_iff.symm
  · intro hxW
    have hxWM : (⟨x, hx⟩ : M) ∈ WM := hxW
    have key := (smul_residue_eq_pow_iff WM σM ⟨⟨x, hx⟩, hxWM⟩ (Nat.card (ResidueField O))).mp
      (by rw [hσM, hτ])

    rw [mem_nonunits_iff_eq_zero_or_inv_notMem] at key ⊢
    rw [hσx]
    change (algebraMap M L (g ⟨x, hx⟩ - ⟨x, hx⟩ ^ Nat.card (ResidueField O)) = 0) ∨
      (algebraMap M L (g ⟨x, hx⟩ - ⟨x, hx⟩ ^ Nat.card (ResidueField O)))⁻¹ ∉ W
    rcases key with h0 | hinv
    · left
      have : (σM : M ≃ₐ[E] M) ⟨x, hx⟩ - (⟨x, hx⟩ : M) ^ Nat.card (ResidueField O) = 0 := h0
      rw [← hgdef] at this
      rw [this, map_zero]
    · right
      rw [← map_inv₀]
      exact hinv

theorem exists_mem_decompositionSubgroup_forall_smul_eq_pow [IsGalois E L]
    [Finite (ResidueField O)] (hW : ∀ x : E, algebraMap E L x ∈ W ↔ x ∈ O) :
    ∃ (σ : L ≃ₐ[E] L) (hσ : σ ∈ W.decompositionSubgroup E),
      ∀ x : ResidueField W,
        (⟨σ, hσ⟩ : W.decompositionSubgroup E) • x = x ^ Nat.card (ResidueField O) := by
  classical
  set q := Nat.card (ResidueField O) with hqdef

  have hne : (⋂ M : FiniteGaloisIntermediateField E L, good W q M.toIntermediateField).Nonempty := by
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    · intro M₁ M₂
      exact ⟨M₁ ⊔ M₂, good_antitone q (le_sup_left : M₁ ≤ M₁ ⊔ M₂),
        good_antitone q (le_sup_right : M₂ ≤ M₁ ⊔ M₂)⟩
    · intro M
      exact good_nonempty O W hW M.toIntermediateField
    · intro M
      exact (isClosed_good q M.toIntermediateField).isCompact
    · intro M
      exact isClosed_good q M.toIntermediateField
  obtain ⟨σ, hσ⟩ := hne
  rw [Set.mem_iInter] at hσ
  have hall : ∀ x : L, (x ∈ W ↔ σ x ∈ W) ∧ (x ∈ W → σ x - x ^ q ∈ W.nonunits) := by
    intro x
    exact hσ (FiniteGaloisIntermediateField.adjoin E {x}) x
      (FiniteGaloisIntermediateField.subset_adjoin E {x} (Set.mem_singleton x))
  have hσW : σ • W = W := smul_eq_of_forall_mem_iff W σ fun x => (hall x).1
  refine ⟨σ, hσW, fun x => ?_⟩
  obtain ⟨w, rfl⟩ := residue_surjective x
  rw [smul_residue_eq_pow_iff]
  exact (hall w).2 w.2

end Infinite

section Perfect

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

theorem mem_nonunits_comap_iff {F' : Type*} [Field F'] (A : ValuationSubring Ω) (f : F' →+* Ω)
    (x : F') : x ∈ (A.comap f).nonunits ↔ f x ∈ A.nonunits := by
  rw [mem_nonunits_iff_eq_zero_or_inv_notMem, mem_nonunits_iff_eq_zero_or_inv_notMem,
    map_eq_zero_iff f f.injective, ValuationSubring.mem_comap, map_inv₀]

theorem exists_pow_sub_mem_maximalIdeal (O : ValuationSubring F) [Finite (ResidueField O)]
    (p : ℕ) [ExpChar F p] (n : ℕ) (z : O) :
    ∃ s : O, s ^ p ^ n - z ∈ maximalIdeal O := by
  haveI : ExpChar O p := RingHom.expChar (O.subtype) Subtype.coe_injective p

  let f : ResidueField O → ResidueField O := fun t => t ^ p ^ n
  have hf : Function.Injective f := by
    intro t t' htt'
    obtain ⟨s, rfl⟩ := residue_surjective t
    obtain ⟨s', rfl⟩ := residue_surjective t'
    change residue O s ^ p ^ n = residue O s' ^ p ^ n at htt'
    rw [← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub, ← sub_pow_expChar_pow,
      IsLocalRing.residue_eq_zero_iff] at htt'
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance _ htt'
  obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.mp hf) (residue O z)
  obtain ⟨s, rfl⟩ := residue_surjective t
  refine ⟨s, ?_⟩
  change residue O s ^ p ^ n = residue O z at ht
  rwa [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at ht

variable (A : ValuationSubring Ω)

abbrev traceOn (F : Type*) [Field F] [Algebra F Ω] (A : ValuationSubring Ω) : ValuationSubring F :=
  A.comap (algebraMap F Ω)

theorem lies_over_perfectClosure (x : F) :
    algebraMap F (perfectClosure F Ω) x ∈ traceOn (perfectClosure F Ω) A ↔ x ∈ traceOn F A := by
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]

theorem exists_sub_inclHom_mem_maximalIdeal_perfectClosure [Finite (ResidueField (traceOn F A))]
    (w : traceOn (perfectClosure F Ω) A) :
    ∃ a : traceOn F A,
      w - inclHom (traceOn F A) (traceOn (perfectClosure F Ω) A) (lies_over_perfectClosure A) a ∈
        maximalIdeal (traceOn (perfectClosure F Ω) A) := by
  set p := ringExpChar F with hpdef
  haveI : ExpChar Ω p := expChar_of_injective_ringHom (algebraMap F Ω).injective p
  haveI : ExpChar (perfectClosure F Ω) p :=
    RingHom.expChar (algebraMap (perfectClosure F Ω) Ω)
      (algebraMap (perfectClosure F Ω) Ω).injective p
  haveI : ExpChar (traceOn (perfectClosure F Ω) A) p :=
    RingHom.expChar ((traceOn (perfectClosure F Ω) A).subtype) Subtype.coe_injective p

  obtain ⟨n, z, hz⟩ := (mem_perfectClosure_iff.mp (w : perfectClosure F Ω).2)

  have hzO : z ∈ traceOn F A := by
    rw [ValuationSubring.mem_comap, hz]
    exact pow_mem (ValuationSubring.mem_comap.mp w.2) _
  obtain ⟨s, hs⟩ := exists_pow_sub_mem_maximalIdeal (traceOn F A) p n ⟨z, hzO⟩
  refine ⟨s, ?_⟩
  set ι := inclHom (traceOn F A) (traceOn (perfectClosure F Ω) A) (lies_over_perfectClosure A)
    with hιdef
  have hwz : w ^ p ^ n = ι ⟨z, hzO⟩ := by
    apply Subtype.ext
    apply (algebraMap (perfectClosure F Ω) Ω).injective
    change algebraMap _ Ω ((w : perfectClosure F Ω) ^ p ^ n) =
      algebraMap _ Ω (algebraMap F (perfectClosure F Ω) z)
    rw [map_pow, ← IsScalarTower.algebraMap_apply, hz]
    rfl
  have hpow : (w - ι s) ^ p ^ n ∈ maximalIdeal (traceOn (perfectClosure F Ω) A) := by
    rw [sub_pow_expChar_pow, hwz, ← map_pow, ← map_sub, ← neg_sub, map_neg]
    refine Submodule.neg_mem _ ?_

    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact (IsLocalRing.mem_maximalIdeal _).mp hs
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance _ hpow

theorem finite_residueField_traceOn_perfectClosure [Finite (ResidueField (traceOn F A))] :
    Finite (ResidueField (traceOn (perfectClosure F Ω) A)) :=
  Finite.of_surjective _
    (residueField_map_surjective (traceOn F A) (traceOn (perfectClosure F Ω) A)
      (lies_over_perfectClosure A) (exists_sub_inclHom_mem_maximalIdeal_perfectClosure A))

end Perfect

section DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {Ω : Type*} [Field Ω] [Algebra K Ω]

theorem eq_top_of_forall_algebraMap_mem [Algebra.IsAlgebraic K Ω] (A : ValuationSubring Ω)
    (hKA : ∀ y : K, algebraMap K Ω y ∈ A) : A = ⊤ := by
  refine top_unique fun z _ => ?_
  let φ : K →+* ↥A :=
    { toFun := fun y => ⟨algebraMap K Ω y, hKA y⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  have hzK : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  have hzA : IsIntegral ↥A z := by
    obtain ⟨f, hf, hfz⟩ := hzK
    refine ⟨f.map φ, hf.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap ↥A Ω).comp φ = algebraMap K Ω := RingHom.ext fun _ => rfl
    rw [this]
    exact hfz
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ↥A) (K := Ω)).mp hzA
  rw [← hy]
  exact y.2

theorem exists_algebraMap_eq_of_mem [Algebra.IsAlgebraic K Ω] (A : ValuationSubring Ω)
    (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) (hAtop : A ≠ ⊤)
    (y : K) (hy : algebraMap K Ω y ∈ A) : ∃ r : R, algebraMap R K r = y := by
  classical
  by_contra hne
  push Not at hne
  apply hAtop
  apply eq_top_of_forall_algebraMap_mem (K := K) A
  rcases ValuationRing.isInteger_or_isInteger R y with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact absurd hr (hne r)

  have hy0 : y ≠ 0 := fun h => hne 0 (by rw [h, map_zero])
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, inv_eq_zero] at hr
    exact hy0 hr
  have hrmax : r ∈ maximalIdeal R := by
    by_contra hru
    have hu : IsUnit r := IsLocalRing.notMem_maximalIdeal.mp hru
    apply hne ↑(hu.unit⁻¹)
    have h1 : algebraMap R K ↑(hu.unit⁻¹) * algebraMap R K r = 1 := by
      rw [← map_mul, Units.inv_mul_eq_one.mpr hu.unit_spec, map_one]
    rw [hr] at h1
    calc algebraMap R K ↑(hu.unit⁻¹) = algebraMap R K ↑(hu.unit⁻¹) * y⁻¹ * y := by
          rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one]
      _ = y := by rw [h1, one_mul]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, hru⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hπ
  have hn : n ≠ 0 := by
    rintro rfl
    rw [pow_zero, mul_one] at hru
    exact (IsLocalRing.mem_maximalIdeal _).mp hrmax (hru ▸ u.isUnit)
  set ι : R →+* Ω := (algebraMap K Ω).comp (algebraMap R K) with hιdef
  have hι : ∀ r : R, ι r ∈ A := fun r => hA r
  have hιinj : Function.Injective ι :=
    (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)

  have hπninv : (ι π ^ n)⁻¹ ∈ A := by
    have h1 : ι π ^ n = ι (↑u⁻¹ : R) * (algebraMap K Ω y)⁻¹ := by
      rw [← map_pow, ← map_inv₀, ← hr]
      change ι (π ^ n) = ι (↑u⁻¹ : R) * ι r
      rw [← map_mul, hru, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h1, mul_inv, inv_inv]
    refine mul_mem ?_ hy
    have h2 : (ι (↑u⁻¹ : R))⁻¹ = ι (u : R) := by
      have : ι (↑u⁻¹ : R) * ι (u : R) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
      exact (eq_inv_of_mul_eq_one_right this).symm
    rw [h2]
    exact hι u
  have hπinv : (ι π)⁻¹ ∈ A := by
    rw [← A.valuation_le_one_iff] at hπninv ⊢
    rw [← inv_pow, map_pow] at hπninv
    exact (pow_le_one_iff hn).mp hπninv

  intro w
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) w
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨m, v, hbv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπ
  rw [map_div₀]
  change ι a / ι b ∈ A
  rw [div_eq_mul_inv]
  refine mul_mem (hι a) ?_
  rw [hbv, map_mul, map_pow, mul_inv, ← inv_pow]
  refine mul_mem ?_ (pow_mem hπinv m)
  have h2 : (ι (v : R))⁻¹ = ι (↑v⁻¹ : R) := by
    have : ι (v : R) * ι (↑v⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    exact (eq_inv_of_mul_eq_one_right this).symm
  rw [h2]
  exact hι _

def baseHom (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) :
    R →+* traceOn K A where
  toFun r := ⟨algebraMap R K r, ValuationSubring.mem_comap.mpr (hA r)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem baseHom_surjective [Algebra.IsAlgebraic K Ω] (A : ValuationSubring Ω)
    (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) (hAtop : A ≠ ⊤) :
    Function.Surjective (baseHom A hA) := by
  intro w
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_mem A hA hAtop (w : K) (ValuationSubring.mem_comap.mp w.2)
  exact ⟨r, Subtype.ext hr⟩

theorem isLocalHom_baseHom [Algebra.IsAlgebraic K Ω] (A : ValuationSubring Ω)
    (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) (hAtop : A ≠ ⊤) :
    IsLocalHom (baseHom A hA) := by
  constructor
  intro r hr
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hr
  obtain ⟨s, rfl⟩ := baseHom_surjective A hA hAtop w
  rw [← map_mul] at hw
  have h1 : algebraMap R K (r * s) = 1 := congrArg Subtype.val hw
  rw [← map_one (algebraMap R K)] at h1
  exact IsUnit.of_mul_eq_one s (IsFractionRing.injective R K h1)

theorem finite_residueField_traceOn_base [Algebra.IsAlgebraic K Ω] [Finite (ResidueField R)]
    (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A)
    (hAtop : A ≠ ⊤) : Finite (ResidueField (traceOn K A)) := by
  haveI := isLocalHom_baseHom A hA hAtop
  refine Finite.of_surjective (ResidueField.map (baseHom A hA)) fun y => ?_
  obtain ⟨w, rfl⟩ := residue_surjective y
  obtain ⟨r, rfl⟩ := baseHom_surjective A hA hAtop w
  exact ⟨residue R r, rfl⟩

theorem finite_residueField_traceOn_intermediateField [Algebra.IsAlgebraic K Ω]
    [Finite (ResidueField R)]
    (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A)
    (hAtop : A ≠ ⊤) (F : IntermediateField K Ω) [FiniteDimensional K F] :
    Finite (ResidueField (traceOn F A)) := by
  haveI := finite_residueField_traceOn_base A hA hAtop
  have hOF : ∀ x : K, algebraMap K F x ∈ traceOn F A ↔ x ∈ traceOn K A := fun x => by
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  letI := resAlg (traceOn K A) (traceOn F A) hOF
  haveI : FiniteDimensional (ResidueField (traceOn K A)) (ResidueField (traceOn F A)) :=
    (ValuationSubring.sum_finrank_residueField_le_finrank_of_forall_mem_iff (E := K) (F := F)
      (traceOn K A) (ι := Unit) (fun _ => traceOn F A) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ x => hOF x) (fun _ a => resAlg_algebraMap_residue (traceOn K A) (traceOn F A) hOF a)).1
      ()
  exact Module.finite_of_finite (ResidueField (traceOn K A))

theorem natCast_mem_nonunits [Algebra.IsAlgebraic K Ω] (A : ValuationSubring Ω)
    (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) (hAtop : A ≠ ⊤)
    (p : ℕ) (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) : (p : Ω) ∈ A.nonunits := by
  rw [mem_nonunits_iff_eq_zero_or_inv_notMem]
  by_cases hp0 : (p : Ω) = 0
  · exact Or.inl hp0
  right
  intro hinv
  have hpK : (p : Ω) = algebraMap K Ω (p : K) := by simp
  rw [hpK, ← map_inv₀] at hinv
  obtain ⟨s, hs⟩ := exists_algebraMap_eq_of_mem A hA hAtop _ hinv
  have hpK0 : (p : K) ≠ 0 := by
    intro h; apply hp0; rw [hpK, h, map_zero]
  have h1 : algebraMap R K ((p : R) * s) = algebraMap R K 1 := by
    rw [map_mul, hs, map_natCast, mul_inv_cancel₀ hpK0, map_one]
  have h2 : (p : R) * s = 1 := IsFractionRing.injective R K h1
  exact (IsLocalRing.mem_maximalIdeal _).mp hp (IsUnit.of_mul_eq_one s h2)

theorem charP_residueField_traceOn [Algebra.IsAlgebraic K Ω] (A : ValuationSubring Ω)
    (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) (hAtop : A ≠ ⊤)
    (p : ℕ) [Fact p.Prime] (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (F' : Type*) [Field F'] [Algebra F' Ω] : CharP (ResidueField (traceOn F' A)) p := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out]
  change ((p : ℕ) : ResidueField (traceOn F' A)) = 0
  rw [← map_natCast (residue (traceOn F' A)) p, IsLocalRing.residue_eq_zero_iff,
    ← ValuationSubring.coe_mem_nonunits_iff]
  change ((p : traceOn F' A) : F') ∈ (A.comap (algebraMap F' Ω)).nonunits
  rw [mem_nonunits_comap_iff]
  simpa using natCast_mem_nonunits A hA hAtop p hp

end DVR

end FrobeniusPowerDVR
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_isFrobeniusAt_pow_of_isDiscreteValuationRing.FrobeniusPowerDVR"

open FrobeniusPowerDVR IsLocalRing in
theorem solution
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (p : ℕ) [Fact p.Prime] (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) (hAtop : A ≠ ⊤)
    (F : IntermediateField K Ω) [FiniteDimensional K ↥F] :
    ∃ (d : ℕ) (φ : Ω ≃ₐ[K] Ω), 0 < d ∧ (∀ z ∈ F, φ z = z) ∧ A.IsFrobeniusAt φ (p ^ d) := by
  classical
  haveI : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K

  set F' : IntermediateField F Ω := perfectClosure F Ω with hF'def
  haveI : Algebra.IsAlgebraic F' Ω := Algebra.IsAlgebraic.tower_top (K := F) F'
  haveI : Algebra.IsSeparable F' Ω := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Normal F' Ω := inferInstance
  haveI : IsGalois F' Ω := ⟨⟩

  set O : ValuationSubring F' := traceOn F' A with hOdef
  haveI : Finite (ResidueField (traceOn F A)) :=
    finite_residueField_traceOn_intermediateField A hA hAtop F
  haveI : Finite (ResidueField O) := finite_residueField_traceOn_perfectClosure A
  haveI : CharP (ResidueField O) p := charP_residueField_traceOn A hA hAtop p hp F'
  letI : Fintype (ResidueField O) := Fintype.ofFinite _
  obtain ⟨d, -, hcard⟩ := FiniteField.card (ResidueField O) p
  have hq : Nat.card (ResidueField O) = p ^ (d : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]

  have hW : ∀ x : F', algebraMap F' Ω x ∈ A ↔ x ∈ O := fun x => ValuationSubring.mem_comap.symm
  obtain ⟨σ, hσ, hfrob⟩ := exists_mem_decompositionSubgroup_forall_smul_eq_pow O A hW

  have hfixF' : ∀ x : Ω, x ∈ F' → σ x = x := fun x hx => σ.commutes ⟨x, hx⟩
  have hfixF : ∀ z : Ω, z ∈ F → σ z = z := fun z hz =>
    hfixF' z (show ((⟨z, hz⟩ : F) : Ω) ∈ F' from IntermediateField.algebraMap_mem F' ⟨z, hz⟩)
  have hfixK : ∀ k : K, σ (algebraMap K Ω k) = algebraMap K Ω k := fun k =>
    hfixF _ (F.algebraMap_mem k)
  let φ : Ω ≃ₐ[K] Ω := AlgEquiv.ofRingEquiv (f := (σ : Ω ≃+* Ω)) hfixK
  have hφσ : ∀ x : Ω, φ x = σ x := fun _ => rfl
  have hφsymm : ∀ x : Ω, φ.symm x = σ.symm x := fun x =>
    φ.injective (by rw [AlgEquiv.apply_symm_apply, hφσ, AlgEquiv.apply_symm_apply])
  have hσA : σ • A = A := hσ
  have hφA : φ • A = A := by
    ext x
    rw [mem_smul_iff, hφsymm, ← mem_smul_iff, hσA]
  refine ⟨d, φ, d.pos, hfixF, hφA, fun x => ?_⟩
  obtain ⟨w, rfl⟩ := residue_surjective x
  rw [← hq, smul_residue_eq_pow_iff]
  have := (smul_residue_eq_pow_iff A ⟨σ, hσ⟩ w (Nat.card (ResidueField O))).mp (hfrob (residue A w))
  exact this
end S_ValuationSubring_exists_isFrobeniusAt_pow_of_isDiscreteValuationRing
end FermatProofs
end
section

set_option autoImplicit false

theorem ValuationSubring.exists_isFrobeniusAt_pow_of_isDiscreteValuationRing
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (p : ℕ) [Fact p.Prime] (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) (hAtop : A ≠ ⊤)
    (F : IntermediateField K Ω) [FiniteDimensional K ↥F] :
    ∃ (d : ℕ) (φ : Ω ≃ₐ[K] Ω), 0 < d ∧ (∀ z ∈ F, φ z = z) ∧ A.IsFrobeniusAt φ (p ^ d) := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_exists_isFrobeniusAt_pow_of_isDiscreteValuationRing.solution
end
section
namespace FermatProofs.S_ValuationSubring_residue_eq_residue_iff_valuation_sub_lt_one

set_option autoImplicit false

theorem solution {K : Type*} [Field K] (A : ValuationSubring K) {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    IsLocalRing.residue A ⟨a, ha⟩ = IsLocalRing.residue A ⟨b, hb⟩ ↔ A.valuation (a - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]
  rfl
end S_ValuationSubring_residue_eq_residue_iff_valuation_sub_lt_one
end FermatProofs
end
section

theorem ValuationSubring.residue_eq_residue_iff_valuation_sub_lt_one {K : Type*} [Field K]
    (A : ValuationSubring K) {a b : K} (ha : a ∈ A) (hb : b ∈ A) :
    IsLocalRing.residue A ⟨a, ha⟩ = IsLocalRing.residue A ⟨b, hb⟩ ↔ A.valuation (a - b) < 1 := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_residue_eq_residue_iff_valuation_sub_lt_one.solution
end
section
namespace FermatProofs.S_ValuationSubring_conj_mem_inertiaSubgroupIn_of_mem_inertiaSubgroupIn_smul

open scoped Pointwise

namespace DepthRegularRingsAndInertia

theorem mem_inertiaSubgroupIn_of_valuation_sub_lt_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) {σ : L ≃ₐ[K] L} (hσA : σ • A = A)
    (h : ∀ a ∈ A, A.valuation (σ a - a) < 1) :
    σ ∈ A.inertiaSubgroupIn K := by
  let d : A.decompositionSubgroup K := ⟨σ, hσA⟩
  refine ⟨d, ?_, rfl⟩
  change (MulSemiringAction.toRingAut (A.decompositionSubgroup K) (IsLocalRing.ResidueField A)) d = 1
  ext x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  change d • IsLocalRing.residue A a = IsLocalRing.residue A a
  rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  exact h a a.2

end DepthRegularRingsAndInertia

theorem solution {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (g : L ≃ₐ[K] L) {σ : L ≃ₐ[K] L} (hσ : σ ∈ (g • A).inertiaSubgroupIn K) :
    g⁻¹ * σ * g ∈ A.inertiaSubgroupIn K := by

  have hσD : σ • (g • A) = g • A := by
    obtain ⟨d, -, rfl⟩ := hσ
    exact d.2
  refine DepthRegularRingsAndInertia.mem_inertiaSubgroupIn_of_valuation_sub_lt_one A ?_ ?_
  · rw [mul_smul, mul_smul, hσD, inv_smul_smul]
  · intro a ha

    have hga : g a ∈ g • A := ValuationSubring.smul_mem_pointwise_smul g a A ha
    have hlt := (ValuationSubring.valuation_sub_lt_one_of_mem_inertiaSubgroupIn (g • A) hσ hga).2

    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hlt ⊢
    have hcalc : (g⁻¹ * σ * g) a - a = g⁻¹ (σ (g a) - g a) := by
      rw [map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      congr 1
      exact (g.symm_apply_apply a).symm
    rw [hcalc]
    rcases hlt with h0 | hinv
    · left
      rw [h0, map_zero]
    · right
      rw [← map_inv₀]
      intro hmem
      apply hinv
      have := ValuationSubring.smul_mem_pointwise_smul g _ A hmem
      rwa [AlgEquiv.smul_def, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
end S_ValuationSubring_conj_mem_inertiaSubgroupIn_of_mem_inertiaSubgroupIn_smul
end FermatProofs
end
section

open scoped Pointwise
theorem ValuationSubring.conj_mem_inertiaSubgroupIn_of_mem_inertiaSubgroupIn_smul {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (g : L ≃ₐ[K] L) {σ : L ≃ₐ[K] L} (hσ : σ ∈ (g • A).inertiaSubgroupIn K) :
    g⁻¹ * σ * g ∈ A.inertiaSubgroupIn K := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_conj_mem_inertiaSubgroupIn_of_mem_inertiaSubgroupIn_smul.solution
end
section
namespace FermatProofs.S_ValuationSubring_IsFrobeniusAt_conj_mul_pow_inv_mem_inertiaSubgroupIn_and_wild

set_option autoImplicit false

open scoped Pointwise

namespace TameFrobeniusRelation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem mem_decompositionSubgroup_of_mem_inertiaSubgroupIn (P : ValuationSubring L) {τ : L ≃ₐ[K] L}
    (hτ : τ ∈ P.inertiaSubgroupIn K) : τ ∈ P.decompositionSubgroup K := by
  obtain ⟨d, -, rfl⟩ := Subgroup.mem_map.mp hτ
  exact d.2

theorem apply_mem_iff (P : ValuationSubring L) {ρ : L ≃ₐ[K] L} (hρ : ρ ∈ P.decompositionSubgroup K)
    (x : L) : ρ x ∈ P ↔ x ∈ P := by
  have hP : ρ • P = P := MulAction.mem_stabilizer_iff.mp hρ
  have h := (ValuationSubring.smul_mem_pointwise_smul_iff (g := ρ) (S := P) (x := x))
  rw [hP] at h
  exact h

theorem apply_mem (P : ValuationSubring L) {ρ : L ≃ₐ[K] L} (hρ : ρ ∈ P.decompositionSubgroup K)
    {x : L} (hx : x ∈ P) : ρ x ∈ P :=
  (apply_mem_iff P hρ x).mpr hx

theorem valuation_map_le_iff (P : ValuationSubring L) {ρ : L ≃ₐ[K] L}
    (hρ : ρ ∈ P.decompositionSubgroup K) (a b : L) :
    P.valuation (ρ a) ≤ P.valuation (ρ b) ↔ P.valuation a ≤ P.valuation b := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, map_eq_zero]
  · have hρb : ρ b ≠ 0 := by simpa using hb
    have h0 : (0 : P.ValueGroup) < P.valuation b := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb)
    have h0' : (0 : P.ValueGroup) < P.valuation (ρ b) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hρb)
    rw [← div_le_one₀ h0', ← div_le_one₀ h0, ← map_div₀ P.valuation, ← map_div₀ P.valuation, ← map_div₀ ρ,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, apply_mem_iff P hρ]

theorem valuation_map_lt_iff (P : ValuationSubring L) {ρ : L ≃ₐ[K] L}
    (hρ : ρ ∈ P.decompositionSubgroup K) (a b : L) :
    P.valuation (ρ a) < P.valuation (ρ b) ↔ P.valuation a < P.valuation b := by
  rw [lt_iff_not_ge, lt_iff_not_ge, valuation_map_le_iff P hρ]

theorem exists_pos_pow_apply_eq [Algebra.IsAlgebraic K L] (ρ : L ≃ₐ[K] L) (z : L) :
    ∃ n : ℕ, 0 < n ∧ (ρ ^ n) z = z := by
  classical
  have hint : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  have hf : minpoly K z ≠ 0 := minpoly.ne_zero hint
  have hroot : ∀ n : ℕ, (ρ ^ n) z ∈ (minpoly K z).rootSet L := by
    intro n
    rw [Polynomial.mem_rootSet]
    refine ⟨hf, ?_⟩
    change (Polynomial.aeval (((ρ ^ n : L ≃ₐ[K] L) : L →ₐ[K] L) z)) (minpoly K z) = 0
    rw [Polynomial.aeval_algHom_apply ((ρ ^ n : L ≃ₐ[K] L) : L →ₐ[K] L) z, minpoly.aeval, map_zero]
  haveI : Finite ((minpoly K z).rootSet L) := (Polynomial.rootSet_finite (minpoly K z) L).to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨(ρ ^ n) z, hroot n⟩ : (minpoly K z).rootSet L))
  simp only [Subtype.mk.injEq] at heq
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
  apply (ρ ^ i).injective
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
  exact heq.symm

theorem valuation_map_eq [Algebra.IsAlgebraic K L] (P : ValuationSubring L) {ρ : L ≃ₐ[K] L}
    (hρ : ρ ∈ P.decompositionSubgroup K) (z : L) : P.valuation (ρ z) = P.valuation z := by
  obtain ⟨n, hn, hfix⟩ := exists_pos_pow_apply_eq ρ z
  have step : ∀ k : ℕ,
      (P.valuation ((ρ ^ (k + 1)) z) < P.valuation ((ρ ^ k) z) ↔ P.valuation (ρ z) < P.valuation z) ∧
      (P.valuation ((ρ ^ k) z) < P.valuation ((ρ ^ (k + 1)) z) ↔ P.valuation z < P.valuation (ρ z)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have e1 : (ρ ^ (k + 1 + 1)) z = ρ ((ρ ^ (k + 1)) z) := by rw [pow_succ', AlgEquiv.mul_apply]
        have e2 : (ρ ^ (k + 1)) z = ρ ((ρ ^ k) z) := by rw [pow_succ', AlgEquiv.mul_apply]
        constructor
        · rw [e1, e2, valuation_map_lt_iff P hρ, ← e2]
          exact ih.1
        · rw [e1, e2, valuation_map_lt_iff P hρ, ← e2]
          exact ih.2
  rcases lt_trichotomy (P.valuation (ρ z)) (P.valuation z) with hlt | heq | hgt
  · exfalso
    have hanti : StrictAnti fun k : ℕ => P.valuation ((ρ ^ k) z) :=
      strictAnti_nat_of_succ_lt fun k => (step k).1.mpr hlt
    have h := hanti hn
    simp [hfix] at h
  · exact heq
  · exfalso
    have hmono : StrictMono fun k : ℕ => P.valuation ((ρ ^ k) z) :=
      strictMono_nat_of_lt_succ fun k => (step k).2.mpr hgt
    have h := hmono hn
    simp [hfix] at h

theorem valuation_cocycle [Algebra.IsAlgebraic K L] (P : ValuationSubring L) {ρ : L ≃ₐ[K] L}
    (hρ : ρ ∈ P.decompositionSubgroup K) {z : L} (hz : z ≠ 0) : P.valuation (ρ z * z⁻¹) = 1 := by
  rw [map_mul, map_inv₀, valuation_map_eq P hρ z, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hz)]

theorem cocycle_mem [Algebra.IsAlgebraic K L] (P : ValuationSubring L) {ρ : L ≃ₐ[K] L}
    (hρ : ρ ∈ P.decompositionSubgroup K) {z : L} (hz : z ≠ 0) : ρ z * z⁻¹ ∈ P :=
  (P.valuation_le_one_iff _).mp (valuation_cocycle P hρ hz).le

noncomputable def res (P : ValuationSubring L) (x : L) (hx : x ∈ P) : IsLocalRing.ResidueField P :=
  IsLocalRing.residue P ⟨x, hx⟩

theorem res_mul (P : ValuationSubring L) {x y : L} (hx : x ∈ P) (hy : y ∈ P) (hxy : x * y ∈ P) :
    res P (x * y) hxy = res P x hx * res P y hy := by
  unfold res
  rw [← map_mul]
  rfl

theorem res_one (P : ValuationSubring L) (h : (1 : L) ∈ P) : res P 1 h = 1 := by
  unfold res
  have : (⟨1, h⟩ : P) = 1 := rfl
  rw [this, map_one]

theorem res_eq_res_iff (P : ValuationSubring L) {x y : L} (hx : x ∈ P) (hy : y ∈ P) :
    res P x hx = res P y hy ↔ P.valuation (x - y) < 1 :=
  ValuationSubring.residue_eq_residue_iff_valuation_sub_lt_one P hx hy

theorem res_eq_one_iff (P : ValuationSubring L) {x : L} (hx : x ∈ P) :
    res P x hx = 1 ↔ P.valuation (x - 1) < 1 := by
  rw [← res_one P P.one_mem, res_eq_res_iff]

theorem res_inertia (P : ValuationSubring L) {τ : L ≃ₐ[K] L} (hτ : τ ∈ P.inertiaSubgroupIn K)
    {a : L} (ha : a ∈ P) (hτa : τ a ∈ P) : res P (τ a) hτa = res P a ha := by
  rw [res_eq_res_iff]
  exact (ValuationSubring.valuation_sub_lt_one_of_mem_inertiaSubgroupIn P hτ ha).2

theorem res_frobenius (P : ValuationSubring L) {φ : L ≃ₐ[K] L} {q : ℕ} (hφ : P.IsFrobeniusAt φ q)
    {a : L} (ha : a ∈ P) (hφa : φ a ∈ P) : res P (φ a) hφa = (res P a ha) ^ q := by
  have h := hφ.smul_residue_eq (IsLocalRing.residue P ⟨a, ha⟩)
  rw [← IsLocalRing.ResidueField.residue_smul] at h
  have e : ((⟨φ, hφ.mem_decompositionSubgroup⟩ : P.decompositionSubgroup K) • (⟨a, ha⟩ : P) : P) =
      ⟨φ a, hφa⟩ := Subtype.ext rfl
  rw [e] at h
  exact h

section Theta

variable [Algebra.IsAlgebraic K L] (P : ValuationSubring L)

theorem res_cocycle_unit_eq_one {τ : L ≃ₐ[K] L} (hτ : τ ∈ P.inertiaSubgroupIn K) {u : L}
    (hu : P.valuation u = 1) :
    res P (τ u * u⁻¹) (cocycle_mem P (mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hτ)
      ((Valuation.ne_zero_iff _).mp (by rw [hu]; exact one_ne_zero))) = 1 := by
  have hτD := mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hτ
  have huP : u ∈ P := (P.valuation_le_one_iff _).mp hu.le
  have huinv : u⁻¹ ∈ P := (P.valuation_le_one_iff _).mp (by rw [map_inv₀, hu, inv_one])
  have hτu : τ u ∈ P := apply_mem P hτD huP
  rw [res_mul P hτu huinv, res_inertia P hτ huP hτu, ← res_mul P huP huinv]
  · have hu0 : u ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [hu]; exact one_ne_zero)
    have : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    simp only [this]
    exact res_one P _
  · rw [mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mp (by rw [hu]; exact one_ne_zero))]
    exact P.one_mem

theorem res_cocycle_eq_of_valuation_eq {τ : L ≃ₐ[K] L} (hτ : τ ∈ P.inertiaSubgroupIn K)
    {z z' : L} (hz : z ≠ 0) (hz' : z' ≠ 0) (h : P.valuation z = P.valuation z') :
    res P (τ z * z⁻¹) (cocycle_mem P (mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hτ) hz) =
      res P (τ z' * z'⁻¹) (cocycle_mem P (mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hτ) hz') := by
  have hτD := mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hτ

  have hu : P.valuation (z' * z⁻¹) = 1 := by
    rw [map_mul, map_inv₀, ← h, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hz)]
  have hu0 : z' * z⁻¹ ≠ 0 := mul_ne_zero hz' (inv_ne_zero hz)
  have hτz : τ z ≠ 0 := by simpa using hz
  have key : τ z' * z'⁻¹ = (τ (z' * z⁻¹) * (z' * z⁻¹)⁻¹) * (τ z * z⁻¹) := by
    rw [map_mul, map_inv₀]
    field_simp
  have h1 := res_cocycle_unit_eq_one P hτ hu
  have hmem1 : τ (z' * z⁻¹) * (z' * z⁻¹)⁻¹ ∈ P := cocycle_mem P hτD hu0
  have hmem2 : τ z * z⁻¹ ∈ P := cocycle_mem P hτD hz
  have hmem3 : (τ (z' * z⁻¹) * (z' * z⁻¹)⁻¹) * (τ z * z⁻¹) ∈ P := mul_mem hmem1 hmem2
  have e : res P (τ z' * z'⁻¹) (cocycle_mem P hτD hz') = res P _ hmem3 := by
    unfold res
    congr 1
    exact Subtype.ext key
  rw [e, res_mul P hmem1 hmem2, h1, one_mul]

theorem res_cocycle_mul {τ ρ : L ≃ₐ[K] L} (hτ : τ ∈ P.inertiaSubgroupIn K)
    (hρ : ρ ∈ P.decompositionSubgroup K) {z : L} (hz : z ≠ 0)
    (hτρ : τ * ρ ∈ P.decompositionSubgroup K) :
    res P ((τ * ρ) z * z⁻¹) (cocycle_mem P hτρ hz) =
      res P (τ z * z⁻¹) (cocycle_mem P (mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hτ) hz) *
        res P (ρ z * z⁻¹) (cocycle_mem P hρ hz) := by
  have hτD := mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hτ
  have hρz : ρ z ≠ 0 := by simpa using hz
  have key : (τ * ρ) z * z⁻¹ = (τ (ρ z) * (ρ z)⁻¹) * (ρ z * z⁻¹) := by
    rw [AlgEquiv.mul_apply]
    field_simp
  have hmem1 : τ (ρ z) * (ρ z)⁻¹ ∈ P := cocycle_mem P hτD hρz
  have hmem2 : ρ z * z⁻¹ ∈ P := cocycle_mem P hρ hz
  have e : res P ((τ * ρ) z * z⁻¹) (cocycle_mem P hτρ hz) = res P _ (mul_mem hmem1 hmem2) := by
    unfold res
    congr 1
    exact Subtype.ext key
  rw [e, res_mul P hmem1 hmem2,
    res_cocycle_eq_of_valuation_eq P hτ hρz hz (valuation_map_eq P hρ z)]

theorem res_cocycle_pow {τ : L ≃ₐ[K] L} (hτ : τ ∈ P.inertiaSubgroupIn K) {z : L} (hz : z ≠ 0) (n : ℕ) :
    res P ((τ ^ n) z * z⁻¹)
        (cocycle_mem P (mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P (pow_mem hτ n)) hz) =
      (res P (τ z * z⁻¹) (cocycle_mem P (mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hτ) hz)) ^ n := by
  induction n with
  | zero =>
      have e : res P ((τ ^ 0) z * z⁻¹)
          (cocycle_mem P (mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P (pow_mem hτ 0)) hz) =
          res P 1 P.one_mem := by
        unfold res
        congr 1
        exact Subtype.ext (by simp [mul_inv_cancel₀ hz])
      rw [e, res_one, pow_zero]
  | succ n ih =>
      have hD := mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P (pow_mem hτ (n + 1))
      have hDn := mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P (pow_mem hτ n)
      have hτD := mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hτ
      have e : res P ((τ ^ (n + 1)) z * z⁻¹) (cocycle_mem P hD hz) =
          res P ((τ * τ ^ n) z * z⁻¹) (cocycle_mem P (mul_mem hτD hDn) hz) := by
        unfold res
        congr 1
        exact Subtype.ext (show ((τ ^ (n + 1)) z * z⁻¹ : L) = (τ * τ ^ n) z * z⁻¹ by rw [pow_succ'])
      rw [e, res_cocycle_mul P hτ hDn hz (mul_mem hτD hDn), ih, pow_succ']

theorem res_cocycle_inv_mul {ρ : L ≃ₐ[K] L} (hρ : ρ ∈ P.inertiaSubgroupIn K) {z : L} (hz : z ≠ 0) :
    res P (ρ⁻¹ z * z⁻¹)
        (cocycle_mem P (mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P (inv_mem hρ)) hz) *
      res P (ρ z * z⁻¹) (cocycle_mem P (mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hρ) hz) = 1 := by
  have hρD := mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hρ
  have h1D : ρ⁻¹ * ρ ∈ P.decompositionSubgroup K := by rw [inv_mul_cancel]; exact one_mem _
  rw [← res_cocycle_mul P (inv_mem hρ) hρD hz h1D]
  have e : res P ((ρ⁻¹ * ρ) z * z⁻¹) (cocycle_mem P h1D hz) = res P 1 P.one_mem := by
    unfold res
    congr 1
    exact Subtype.ext (by simp [mul_inv_cancel₀ hz])
  rw [e, res_one]

end Theta

theorem conj_mul_pow_inv_mem_inertiaSubgroupIn (P : ValuationSubring L) {φ τ : L ≃ₐ[K] L}
    (hφ : φ ∈ P.decompositionSubgroup K) (hτ : τ ∈ P.inertiaSubgroupIn K) (q : ℕ) :
    φ * τ * φ⁻¹ * (τ ^ q)⁻¹ ∈ P.inertiaSubgroupIn K := by
  have hP : φ⁻¹ • P = P := MulAction.mem_stabilizer_iff.mp (inv_mem hφ)
  have hτ' : τ ∈ (φ⁻¹ • P).inertiaSubgroupIn K := by rw [hP]; exact hτ
  have hconj := ValuationSubring.conj_mem_inertiaSubgroupIn_of_mem_inertiaSubgroupIn_smul P φ⁻¹ hτ'
  rw [inv_inv] at hconj
  exact mul_mem hconj (inv_mem (pow_mem hτ q))

end TameFrobeniusRelation

open TameFrobeniusRelation in
theorem solution
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {q : ℕ} {P : ValuationSubring L}
    {φ : L ≃ₐ[K] L} (hφ : P.IsFrobeniusAt φ q) {τ : L ≃ₐ[K] L} (hτ : τ ∈ P.inertiaSubgroupIn K) :
    φ * τ * φ⁻¹ * (τ ^ q)⁻¹ ∈ P.inertiaSubgroupIn K ∧
      ∀ z : L, z ≠ 0 → (φ * τ * φ⁻¹ * (τ ^ q)⁻¹) z * z⁻¹ - 1 ∈ P.nonunits := by
  have hφD : φ ∈ P.decompositionSubgroup K := hφ.mem_decompositionSubgroup
  have hτD : τ ∈ P.decompositionSubgroup K := mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hτ
  have hwI := conj_mul_pow_inv_mem_inertiaSubgroupIn P hφD hτ q
  refine ⟨hwI, fun z hz => ?_⟩
  have hwD : φ * τ * φ⁻¹ * (τ ^ q)⁻¹ ∈ P.decompositionSubgroup K :=
    mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hwI

  rw [ValuationSubring.mem_nonunits_iff, ← res_eq_one_iff P (cocycle_mem P hwD hz)]

  have hτqI : τ ^ q ∈ P.inertiaSubgroupIn K := pow_mem hτ q
  have hτqiI : (τ ^ q)⁻¹ ∈ P.inertiaSubgroupIn K := inv_mem hτqI
  have hτqiD := mem_decompositionSubgroup_of_mem_inertiaSubgroupIn P hτqiI
  have hφiD : φ⁻¹ ∈ P.decompositionSubgroup K := inv_mem hφD
  have hz₁ : (τ ^ q)⁻¹ z ≠ 0 := by simpa using hz
  set y : L := φ⁻¹ ((τ ^ q)⁻¹ z) with hydef
  have hy : y ≠ 0 := by simpa [hydef] using hz₁
  have hφy : φ y = (τ ^ q)⁻¹ z := by simp [hydef]

  have hmemτy : τ y * y⁻¹ ∈ P := cocycle_mem P hτD hy
  have hmemφ : φ (τ y * y⁻¹) ∈ P := apply_mem P hφD hmemτy
  have hmem2 : (τ ^ q)⁻¹ z * z⁻¹ ∈ P := cocycle_mem P hτqiD hz
  have key : (φ * τ * φ⁻¹ * (τ ^ q)⁻¹) z * z⁻¹ = φ (τ y * y⁻¹) * ((τ ^ q)⁻¹ z * z⁻¹) := by
    have e1 : (φ * τ * φ⁻¹ * (τ ^ q)⁻¹) z = φ (τ y) := by
      simp only [AlgEquiv.mul_apply, hydef]
    rw [e1, map_mul, map_inv₀, hφy]
    field_simp
  have e : res P ((φ * τ * φ⁻¹ * (τ ^ q)⁻¹) z * z⁻¹) (cocycle_mem P hwD hz) =
      res P _ (mul_mem hmemφ hmem2) := by
    unfold res
    congr 1
    exact Subtype.ext key
  rw [e, res_mul P hmemφ hmem2, res_frobenius P hφ hmemτy hmemφ]

  have hval : P.valuation y = P.valuation z := by
    rw [hydef, valuation_map_eq P hφiD, valuation_map_eq P hτqiD]
  rw [res_cocycle_eq_of_valuation_eq P hτ hy hz hval, ← res_cocycle_pow P hτ hz q, mul_comm]
  exact res_cocycle_inv_mul P hτqI hz
end S_ValuationSubring_IsFrobeniusAt_conj_mul_pow_inv_mem_inertiaSubgroupIn_and_wild
end FermatProofs
end
section

set_option autoImplicit false

theorem ValuationSubring.IsFrobeniusAt.conj_mul_pow_inv_mem_inertiaSubgroupIn_and_wild
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {q : ℕ} {P : ValuationSubring L}
    {φ : L ≃ₐ[K] L} (hφ : P.IsFrobeniusAt φ q) {τ : L ≃ₐ[K] L} (hτ : τ ∈ P.inertiaSubgroupIn K) :
    φ * τ * φ⁻¹ * (τ ^ q)⁻¹ ∈ P.inertiaSubgroupIn K ∧
      ∀ z : L, z ≠ 0 → (φ * τ * φ⁻¹ * (τ ^ q)⁻¹) z * z⁻¹ - 1 ∈ P.nonunits := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_IsFrobeniusAt_conj_mul_pow_inv_mem_inertiaSubgroupIn_and_wild.solution
end
section
namespace FermatProofs.S_ValuationSubring_apply_eq_self_of_pow_apply_eq_self_of_wild

universe u v
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GaloisRep
namespace WildInertiaFixedPoint

section Wild
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)

theorem valuation_lt_iff_div_mem_nonunits (x y : L) (hy : y ≠ 0) :
    A.valuation x < A.valuation y ↔ x / y ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, map_div₀, div_lt_one₀]
  exact (zero_lt_iff.mpr ((map_ne_zero A.valuation).mpr hy))

def IsWildAt (σ : L ≃ₐ[K] L) : Prop := ∀ z : L, z ≠ 0 → A.valuation (σ z - z) < A.valuation z

theorem isWildAt_of_forall_mem_nonunits {σ : L ≃ₐ[K] L} (h : ∀ z : L, z ≠ 0 → σ z * z⁻¹ - 1 ∈ A.nonunits) :
    IsWildAt A σ := by
  intro z hz
  rw [valuation_lt_iff_div_mem_nonunits A _ _ hz, sub_div, div_self hz, div_eq_mul_inv]
  exact h z hz

theorem IsWildAt.valuation_apply {σ : L ≃ₐ[K] L} (hw : IsWildAt A σ) (w : L) : A.valuation (σ w) = A.valuation w := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  have h := Valuation.map_add_eq_of_lt_right A.valuation (hw w hw0)
  rwa [sub_add_cancel] at h

theorem IsWildAt.pow {σ : L ≃ₐ[K] L} (hw : IsWildAt A σ) (n : ℕ) : IsWildAt A (σ ^ n) := by
  induction n with
  | zero => intro z hz; simp [(map_ne_zero A.valuation).mpr hz, zero_lt_iff]
  | succ n ih =>
    intro z hz
    have hsplit : (σ ^ (n + 1)) z - z = σ ((σ ^ n) z - z) + (σ z - z) := by
      rw [pow_succ', AlgEquiv.mul_apply, map_sub]; ring
    rw [hsplit]
    refine Valuation.map_add_lt _ ?_ (hw z hz)
    rw [IsWildAt.valuation_apply A hw]
    exact ih z hz

theorem valuation_natCast_eq_one_of_coprime {q m : ℕ} (hq : A.valuation (q : L) < 1) (hm : Nat.Coprime m q) :
    A.valuation (m : L) = 1 := by
  have hle : A.valuation (m : L) ≤ 1 := by rw [ValuationSubring.valuation_le_one_iff]; exact natCast_mem A m
  by_contra hne
  have hlt : A.valuation (m : L) < 1 := lt_of_le_of_ne hle hne
  have hg : (Int.gcd m q : ℤ) = 1 := by exact_mod_cast hm
  have hb := Int.gcd_eq_gcd_ab m q
  rw [hg] at hb
  have h1 : (1 : L) = (m : L) * (Int.gcdA m q : L) + (q : L) * (Int.gcdB m q : L) := by
    exact_mod_cast congrArg (Int.cast : ℤ → L) hb
  have : A.valuation (1 : L) < 1 := by
    rw [h1]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact mul_lt_one_of_lt_of_le hlt (by rw [ValuationSubring.valuation_le_one_iff]; exact intCast_mem A _)
    · rw [map_mul]; exact mul_lt_one_of_lt_of_le hq (by rw [ValuationSubring.valuation_le_one_iff]; exact intCast_mem A _)
  rw [map_one] at this
  exact lt_irrefl _ this

theorem IsWildAt.apply_eq_of_pow_apply_eq {σ : L ≃ₐ[K] L} (hw : IsWildAt A σ) {q m : ℕ} (hq : A.valuation (q : L) < 1)
    (hm : Nat.Coprime m q) (y : L) (hy : (σ ^ m) y = y) : σ y = y := by
  by_contra hne
  set w := σ y - y with hwdef
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hne

  have htel : (Finset.range m).sum (fun i => (σ ^ i) w) = 0 := by
    have h := Finset.sum_range_sub (fun i => (σ ^ i) y) m
    simp only [pow_zero, AlgEquiv.one_apply] at h
    rw [hy, sub_self] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwdef, map_sub, ← AlgEquiv.mul_apply, ← pow_succ]

  have hdec : (Finset.range m).sum (fun i => (σ ^ i) w)
      = (m : L) * w + (Finset.range m).sum (fun i => (σ ^ i) w - w) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hS : A.valuation ((Finset.range m).sum (fun i => (σ ^ i) w - w)) < A.valuation ((m : L) * w) := by
    rw [map_mul, valuation_natCast_eq_one_of_coprime A hq hm, one_mul]
    exact Valuation.map_sum_lt _ ((map_ne_zero _).mpr hw0) (fun i _ => (IsWildAt.pow A hw i) w hw0)
  have hval : A.valuation ((Finset.range m).sum (fun i => (σ ^ i) w)) = A.valuation ((m : L) * w) := by
    rw [hdec, add_comm]
    exact Valuation.map_add_eq_of_lt_right _ hS
  rw [htel, map_zero, map_mul, valuation_natCast_eq_one_of_coprime A hq hm, one_mul, eq_comm, map_eq_zero] at hval
  exact hw0 hval

end Wild

end GaloisRep.WildInertiaFixedPoint

open GaloisRep.WildInertiaFixedPoint in
theorem solution {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] (A : ValuationSubring L) {q : ℕ} (hA : ((q : ℕ) : L) ∈ A.nonunits) {σ : L ≃ₐ[K] L}
    (hwild : ∀ z : L, z ≠ 0 → σ z * z⁻¹ - 1 ∈ A.nonunits) {m : ℕ} (hm : m.Coprime q) {y : L}
    (h : (σ ^ m) y = y) : σ y = y :=
  IsWildAt.apply_eq_of_pow_apply_eq A (isWildAt_of_forall_mem_nonunits A hwild)
    ((ValuationSubring.mem_nonunits_iff A).mp hA) hm y h
end S_ValuationSubring_apply_eq_self_of_pow_apply_eq_self_of_wild
end FermatProofs
end
section

universe u v
theorem ValuationSubring.apply_eq_self_of_pow_apply_eq_self_of_wild {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] (A : ValuationSubring L) {q : ℕ} (hA : ((q : ℕ) : L) ∈ A.nonunits) {σ : L ≃ₐ[K] L}
    (hwild : ∀ z : L, z ≠ 0 → σ z * z⁻¹ - 1 ∈ A.nonunits) {m : ℕ} (hm : m.Coprime q) {y : L}
    (h : (σ ^ m) y = y) : σ y = y := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_apply_eq_self_of_pow_apply_eq_self_of_wild.solution
end
section
namespace FermatProofs.S_ValuationSubring_exists_forall_pow_prime_pow_apply_eq_of_wild_of_normal

set_option autoImplicit false

namespace WildInertiaOrder

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem wild_mul (P : ValuationSubring L) {σ τ : L ≃ₐ[K] L}
    (hσ : ∀ z : L, z ≠ 0 → σ z * z⁻¹ - 1 ∈ P.nonunits)
    (hτ : ∀ z : L, z ≠ 0 → τ z * z⁻¹ - 1 ∈ P.nonunits) :
    ∀ z : L, z ≠ 0 → (σ * τ) z * z⁻¹ - 1 ∈ P.nonunits := by
  intro z hz
  have hτz : τ z ≠ 0 := by simpa using (τ.injective.ne hz)
  have h1 := hσ (τ z) hτz
  have h2 := hτ z hz

  have key : (σ * τ) z * z⁻¹ - 1 =
      (σ (τ z) * (τ z)⁻¹ - 1) * (τ z * z⁻¹ - 1) + (σ (τ z) * (τ z)⁻¹ - 1) + (τ z * z⁻¹ - 1) := by
    rw [AlgEquiv.mul_apply]
    field_simp
    ring
  rw [key]
  exact add_mem (add_mem (mul_mem h1 h2) h1) h2

theorem wild_pow (P : ValuationSubring L) {σ : L ≃ₐ[K] L}
    (hσ : ∀ z : L, z ≠ 0 → σ z * z⁻¹ - 1 ∈ P.nonunits) (n : ℕ) :
    ∀ z : L, z ≠ 0 → (σ ^ n) z * z⁻¹ - 1 ∈ P.nonunits := by
  induction n with
  | zero =>
      intro z hz
      simp [mul_inv_cancel₀ hz, zero_mem]
  | succ n ih =>
      rw [pow_succ]
      exact wild_mul P ih hσ

theorem pow_apply_eq_restrictNormal_pow (σ : L ≃ₐ[K] L) (F : IntermediateField K L) [Normal K F]
    (n : ℕ) (x : F) : (σ ^ n) (x : L) = (((σ.restrictNormal F) ^ n) x : F) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      have h := AlgEquiv.restrictNormal_commutes σ F x

      change ((σ.restrictNormal F x : F) : L) = σ (x : L) at h
      rw [← h, ih]

end WildInertiaOrder

open WildInertiaOrder in
theorem solution
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : ℕ} (hp : p.Prime) (P : ValuationSubring L) (hP : P.LiesOverPrime p)
    {σ : L ≃ₐ[K] L} (hwild : ∀ z : L, z ≠ 0 → σ z * z⁻¹ - 1 ∈ P.nonunits)
    (F : IntermediateField K L) [FiniteDimensional K F] [Normal K F] :
    ∃ a : ℕ, ∀ x ∈ F, (σ ^ (p ^ a)) x = x := by
  classical
  let σF : F ≃ₐ[K] F := σ.restrictNormal F

  have hfin : IsOfFinOrder σF := isOfFinOrder_of_finite σF
  set N := orderOf σF with hNdef
  have hN : N ≠ 0 := (IsOfFinOrder.orderOf_pos hfin).ne'
  obtain ⟨a, m, hm, hNam⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hp.ne_one
  refine ⟨a, fun x hx => ?_⟩

  have hρ : ∀ z : L, z ≠ 0 → (σ ^ (p ^ a)) z * z⁻¹ - 1 ∈ P.nonunits := wild_pow P hwild (p ^ a)
  have hfix : ((σ ^ (p ^ a)) ^ m) x = x := by
    rw [← pow_mul, ← hNam]
    have h := pow_apply_eq_restrictNormal_pow σ F N ⟨x, hx⟩
    rw [hNdef, pow_orderOf_eq_one] at h
    simpa using h
  have hcop : m.Coprime p := (Nat.Prime.coprime_iff_not_dvd hp).mpr hm |>.symm
  exact ValuationSubring.apply_eq_self_of_pow_apply_eq_self_of_wild P hP hρ hcop hfix
end S_ValuationSubring_exists_forall_pow_prime_pow_apply_eq_of_wild_of_normal
end FermatProofs
end
section

set_option autoImplicit false

theorem ValuationSubring.exists_forall_pow_prime_pow_apply_eq_of_wild_of_normal
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : ℕ} (hp : p.Prime) (P : ValuationSubring L) (hP : P.LiesOverPrime p)
    {σ : L ≃ₐ[K] L} (hwild : ∀ z : L, z ≠ 0 → σ z * z⁻¹ - 1 ∈ P.nonunits)
    (F : IntermediateField K L) [FiniteDimensional K F] [Normal K F] :
    ∃ a : ℕ, ∀ x ∈ F, (σ ^ (p ^ a)) x = x := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_exists_forall_pow_prime_pow_apply_eq_of_wild_of_normal.solution
end
section
namespace FermatProofs.S_ValuationSubring_exists_isFrobeniusAt_pow_forall_inertiaSubgroupIn_conj_mul_pow_inv_wild_of_isDiscreteValuationRing

set_option autoImplicit false

namespace GaloisValuationSubringLiesOverPrime

theorem liesOverPrime_of_ne_top
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (p : ℕ) (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) (hAtop : A ≠ ⊤) :
    A.LiesOverPrime p := by
  classical
  unfold ValuationSubring.LiesOverPrime
  by_contra hpu
  apply hAtop

  have hpA : (p : Ω) ∈ A := natCast_mem A p
  have hvp : A.valuation (p : Ω) = 1 :=
    le_antisymm (A.valuation_le_one_iff _ |>.mpr hpA) (not_lt.mp fun h => hpu (A.mem_nonunits_iff.mpr h))
  have hp0 : (p : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [hvp]; exact one_ne_zero)
  have hpΩ : (p : Ω) = algebraMap K Ω (algebraMap R K (p : R)) := by simp
  have hpR0 : (p : R) ≠ 0 := by
    intro h
    apply hp0
    rw [hpΩ, h, map_zero, map_zero]

  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨e, u, hpe⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hpR0 hπ
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, mul_one] at hpe
    exact (IsLocalRing.mem_maximalIdeal _).mp hp (hpe ▸ u.isUnit)
  set ι : R →+* Ω := (algebraMap K Ω).comp (algebraMap R K) with hιdef
  have hι : ∀ r : R, ι r ∈ A := fun r => hA r
  have hιinj : Function.Injective ι :=
    (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)
  have hπ0 : ι π ≠ 0 := (map_ne_zero_iff ι hιinj).mpr hπ.ne_zero

  have hpinvA : (p : Ω)⁻¹ ∈ A := (A.valuation_le_one_iff _).mp (by rw [map_inv₀, hvp, inv_one])
  have hπeinv : (ι π ^ e)⁻¹ ∈ A := by
    have h1 : ι π ^ e = ι (↑u⁻¹ : R) * (p : Ω) := by
      rw [← map_pow, hpΩ]
      change ι (π ^ e) = ι (↑u⁻¹ : R) * ι (p : R)
      rw [← map_mul, hpe, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h1, mul_inv]
    refine mul_mem ?_ hpinvA
    have h2 : (ι (↑u⁻¹ : R))⁻¹ = ι (u : R) := by
      have : ι (↑u⁻¹ : R) * ι (u : R) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
      exact (eq_inv_of_mul_eq_one_right this).symm
    rw [h2]
    exact hι u
  have hπinv : (ι π)⁻¹ ∈ A := by
    rw [← A.valuation_le_one_iff] at hπeinv ⊢
    rw [← inv_pow, map_pow] at hπeinv
    exact (pow_le_one_iff he).mp hπeinv

  have hKA : ∀ y : K, algebraMap K Ω y ∈ A := by
    intro y
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) y
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨n, v, hbv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπ
    rw [map_div₀]
    change ι a / ι b ∈ A
    rw [div_eq_mul_inv]
    refine mul_mem (hι a) ?_
    rw [hbv, map_mul, map_pow, mul_inv, ← inv_pow]
    refine mul_mem ?_ (pow_mem hπinv n)
    have h2 : (ι (v : R))⁻¹ = ι (↑v⁻¹ : R) := by
      have : ι (v : R) * ι (↑v⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      exact (eq_inv_of_mul_eq_one_right this).symm
    rw [h2]
    exact hι _

  refine top_unique fun z _ => ?_
  let φ : K →+* ↥A :=
    { toFun := fun y => ⟨algebraMap K Ω y, hKA y⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  have hzK : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  have hzA : IsIntegral ↥A z := by
    obtain ⟨f, hf, hfz⟩ := hzK
    refine ⟨f.map φ, hf.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap ↥A Ω).comp φ = algebraMap K Ω := RingHom.ext fun _ => rfl
    rw [this]
    exact hfz
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ↥A) (K := Ω)).mp hzA
  rw [← hy]
  exact y.2

end GaloisValuationSubringLiesOverPrime

open GaloisValuationSubringLiesOverPrime in
theorem solution
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (p : ℕ) [Fact p.Prime] (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) (hAtop : A ≠ ⊤)
    (F : IntermediateField K Ω) [FiniteDimensional K ↥F] :
    ∃ (d : ℕ) (φ : Ω ≃ₐ[K] Ω), 0 < d ∧ (∀ z ∈ F, φ z = z) ∧ A.IsFrobeniusAt φ (p ^ d) ∧
      ∀ τ : Ω ≃ₐ[K] Ω, τ ∈ A.inertiaSubgroupIn K →
        φ * τ * φ⁻¹ * (τ ^ (p ^ d))⁻¹ ∈ A.inertiaSubgroupIn K ∧
        (∀ z : Ω, z ≠ 0 → (φ * τ * φ⁻¹ * (τ ^ (p ^ d))⁻¹) z * z⁻¹ - 1 ∈ A.nonunits) ∧
        ∀ (F' : IntermediateField K Ω) [FiniteDimensional K ↥F'] [Normal K ↥F'],
          ∃ a : ℕ, ∀ x ∈ F', ((φ * τ * φ⁻¹ * (τ ^ (p ^ d))⁻¹) ^ (p ^ a)) x = x := by
  haveI : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  obtain ⟨d, φ, hd, hfix, hφ⟩ :=
    ValuationSubring.exists_isFrobeniusAt_pow_of_isDiscreteValuationRing p hp A hA hAtop F
  refine ⟨d, φ, hd, hfix, hφ, fun τ hτ => ?_⟩
  obtain ⟨hmem, hwild⟩ := hφ.conj_mul_pow_inv_mem_inertiaSubgroupIn_and_wild hτ
  refine ⟨hmem, hwild, fun F' _ _ => ?_⟩
  exact ValuationSubring.exists_forall_pow_prime_pow_apply_eq_of_wild_of_normal (Fact.out : p.Prime) A
    (liesOverPrime_of_ne_top p hp A hA hAtop) hwild F'
end S_ValuationSubring_exists_isFrobeniusAt_pow_forall_inertiaSubgroupIn_conj_mul_pow_inv_wild_of_isDiscreteValuationRing
end FermatProofs
end
section

set_option autoImplicit false

theorem ValuationSubring.exists_isFrobeniusAt_pow_forall_inertiaSubgroupIn_conj_mul_pow_inv_wild_of_isDiscreteValuationRing
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (p : ℕ) [Fact p.Prime] (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) (hAtop : A ≠ ⊤)
    (F : IntermediateField K Ω) [FiniteDimensional K ↥F] :
    ∃ (d : ℕ) (φ : Ω ≃ₐ[K] Ω), 0 < d ∧ (∀ z ∈ F, φ z = z) ∧ A.IsFrobeniusAt φ (p ^ d) ∧
      ∀ τ : Ω ≃ₐ[K] Ω, τ ∈ A.inertiaSubgroupIn K →
        φ * τ * φ⁻¹ * (τ ^ (p ^ d))⁻¹ ∈ A.inertiaSubgroupIn K ∧
        (∀ z : Ω, z ≠ 0 → (φ * τ * φ⁻¹ * (τ ^ (p ^ d))⁻¹) z * z⁻¹ - 1 ∈ A.nonunits) ∧
        ∀ (F' : IntermediateField K Ω) [FiniteDimensional K ↥F'] [Normal K ↥F'],
          ∃ a : ℕ, ∀ x ∈ F', ((φ * τ * φ⁻¹ * (τ ^ (p ^ d))⁻¹) ^ (p ^ a)) x = x := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_exists_isFrobeniusAt_pow_forall_inertiaSubgroupIn_conj_mul_pow_inv_wild_of_isDiscreteValuationRing.solution
end
