import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Ideal.Pointwise
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.MaximalIdealsIntegralClosure
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.LocalizationOfIntegralClosure
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.DecompositionRestrictionSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Subalgebras.KrullAkizuki
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.FreyCurve.Ramification
section
namespace FermatProofs.S_ValuationSubring_henselianLocalRing_comap_of_forall_comap_eq_imp_eq

set_option autoImplicit false

universe u

open Polynomial

namespace UniqueExtensionHenselian

theorem exists_sub_mem_nonunits_of_prod_mem_nonunits {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)
    (c : Ω) (hc : c ∈ A) (s : Multiset Ω) (hs : ∀ x ∈ s, x ∈ A)
    (h : (s.map (c - ·)).prod ∈ A.nonunits) : ∃ x ∈ s, c - x ∈ A.nonunits := by
  induction s using Multiset.induction_on with
  | empty =>
      exfalso
      rw [Multiset.map_zero, Multiset.prod_zero, ValuationSubring.mem_nonunits_iff, map_one] at h
      exact lt_irrefl _ h
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons] at h
      by_cases ha : c - a ∈ A.nonunits
      · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
      · have haA : c - a ∈ A := sub_mem hc (hs a (Multiset.mem_cons_self _ _))
        have h1 : A.valuation (c - a) = 1 :=
          le_antisymm ((A.valuation_le_one_iff _).mpr haA) (not_lt.mp (fun hlt => ha (A.mem_nonunits_iff.mpr hlt)))
        have hrest : (s.map (c - ·)).prod ∈ A.nonunits := by
          rw [ValuationSubring.mem_nonunits_iff, map_mul, h1, one_mul] at h
          exact A.mem_nonunits_iff.mpr h
        obtain ⟨x, hx, hxn⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)) hrest
        exact ⟨x, Multiset.mem_cons_of_mem hx, hxn⟩

theorem mul_mem_nonunits_of_mem {Ω : Type*} [Field Ω] (A : ValuationSubring Ω) {x y : Ω}
    (hx : x ∈ A.nonunits) (hy : y ∈ A) : x * y ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hx ⊢
  rw [map_mul]
  calc A.valuation x * A.valuation y ≤ A.valuation x * 1 :=
        mul_le_mul_right ((A.valuation_le_one_iff _).mpr hy) _
    _ = A.valuation x := mul_one _
    _ < 1 := hx

theorem eval_derivative_eq_zero_of_sq_dvd {R : Type*} [CommRing R] {p : R[X]} {a : R}
    (h : (X - C a) ^ 2 ∣ p) : p.derivative.eval a = 0 := by
  obtain ⟨g, rfl⟩ := h
  simp [derivative_mul, derivative_pow]

end UniqueExtensionHenselian

set_option maxHeartbeats 6400000 in
theorem solution
    {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (A : ValuationSubring Ω) (hAtop : A ≠ ⊤)
    (huniq : ∀ B : ValuationSubring Ω,
      B.comap (algebraMap K Ω) = A.comap (algebraMap K Ω) → B = A) :
    HenselianLocalRing ↥(A.comap (algebraMap K Ω)) := by
  classical
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  haveI halg : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic

  have hιinj : Function.Injective (algebraMap K Ω) := (algebraMap K Ω).injective
  have hmemR : ∀ x : K, x ∈ A.comap (algebraMap K Ω) ↔ algebraMap K Ω x ∈ A := fun x => ValuationSubring.mem_comap
  have hnu : ∀ x : K, x ∈ (A.comap (algebraMap K Ω)).nonunits ↔ algebraMap K Ω x ∈ A.nonunits := by
    intro x
    rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, hmemR, map_inv₀,
      map_eq_zero_iff _ hιinj]
  have hmaxR : ∀ r : ↥(A.comap (algebraMap K Ω)),
      r ∈ IsLocalRing.maximalIdeal ↥(A.comap (algebraMap K Ω)) ↔ algebraMap K Ω (r : K) ∈ A.nonunits := by
    intro r; rw [← ValuationSubring.coe_mem_nonunits_iff, hnu]

  let φA : ↥(A.comap (algebraMap K Ω)) →+* ↥A :=
    { toFun := fun r => ⟨algebraMap K Ω (r : K), (hmemR _).mp r.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  let φ : ↥(A.comap (algebraMap K Ω)) →+* Ω := A.subtype.comp φA
  have hφ : ∀ r, φ r = algebraMap K Ω (r : K) := fun r => rfl
  have hφinj : Function.Injective φ := by
    intro a b hab
    rw [hφ, hφ] at hab
    exact Subtype.ext (hιinj hab)
  refine { is_henselian := ?_ }
  intro f hf a₀ h₁ h₂

  set F : (Polynomial Ω) := f.map φ with hF
  have hFA : F = (f.map φA).map A.subtype := by rw [hF, Polynomial.map_map]
  have hFm : F.Monic := hf.map φ
  have hF0 : F ≠ 0 := hFm.ne_zero
  have hFs : F.Splits := IsAlgClosed.splits F
  have hrootA : ∀ α ∈ F.roots, α ∈ A := by
    intro α hα
    have hroot : F.eval α = 0 := (mem_roots hF0).mp hα
    have hint : IsIntegral ↥A α := by
      refine ⟨f.map φA, hf.map φA, ?_⟩
      rw [← eval_map]
      show ((f.map φA).map A.subtype).eval α = 0
      rw [← hFA]; exact hroot
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ↥A) (K := Ω)).mp hint
    rw [← hy]; exact y.2

  set c : Ω := algebraMap K Ω (a₀ : K) with hc
  have hcA : c ∈ A := (hmemR _).mp a₀.2
  have hFc : F.eval c ∈ A.nonunits := by
    have : F.eval c = φ (f.eval a₀) := by rw [hF, hc, ← hφ, eval_map, eval₂_at_apply]
    rw [this, hφ]
    exact (hmaxR _).mp h₁

  obtain ⟨α, hαr, hα⟩ : ∃ α ∈ F.roots, c - α ∈ A.nonunits := by
    apply UniqueExtensionHenselian.exists_sub_mem_nonunits_of_prod_mem_nonunits A c hcA F.roots hrootA
    rw [← hFs.eval_eq_prod_roots_of_monic hFm]; exact hFc
  have hαA : α ∈ A := hrootA α hαr

  have hder : F.derivative.eval α ∈ A ∧ F.derivative.eval α ∉ A.nonunits := by

    set G : (↥A)[X] := f.derivative.map φA with hG
    have hGeval : ∀ y : ↥A, ((G.eval y : ↥A) : Ω) = F.derivative.eval (y : Ω) := by
      intro y
      rw [hG, hF, derivative_map, ← Polynomial.map_map]
      show A.subtype ((f.derivative.map φA).eval y) = _
      rw [← eval₂_at_apply, ← eval_map]
      rfl
    have hunit₀ : IsUnit (G.eval (φA a₀)) := by
      rw [hG, eval_map, eval₂_at_apply]; exact h₂.map φA
    obtain ⟨t, ht⟩ := Polynomial.sub_dvd_eval_sub (⟨α, hαA⟩ : ↥A) (φA a₀) G
    have hm : (⟨α, hαA⟩ : ↥A) - φA a₀ ∈ IsLocalRing.maximalIdeal ↥A := by
      rw [← ValuationSubring.coe_mem_nonunits_iff]
      show α - c ∈ A.nonunits
      rw [← neg_sub]; exact A.nonunits.neg_mem hα
    have hunit : IsUnit (G.eval ⟨α, hαA⟩) := by
      by_contra hnu'
      have h1 : G.eval ⟨α, hαA⟩ ∈ IsLocalRing.maximalIdeal ↥A := (IsLocalRing.mem_maximalIdeal _).mpr hnu'
      have h2 : G.eval ⟨α, hαA⟩ - G.eval (φA a₀) ∈ IsLocalRing.maximalIdeal ↥A := by
        rw [ht]; exact Ideal.mul_mem_right _ _ hm
      have h3 : G.eval (φA a₀) ∈ IsLocalRing.maximalIdeal ↥A := by
        have := Ideal.sub_mem _ h1 h2
        rwa [sub_sub_cancel] at this
      exact (IsLocalRing.mem_maximalIdeal _).mp h3 hunit₀
    refine ⟨?_, ?_⟩
    · rw [← hGeval ⟨α, hαA⟩]; exact (G.eval ⟨α, hαA⟩).2
    · rw [← hGeval ⟨α, hαA⟩, ValuationSubring.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun h => h hunit

  have huniqα : ∀ β ∈ F.roots, c - β ∈ A.nonunits → β = α := by
    intro β hβr hβ
    by_contra hne
    have hβe : β ∈ F.roots.erase α := (Multiset.mem_erase_of_ne hne).mpr hβr
    have hprod := hFs.eval_root_derivative hFm hαr
    have hfac : α - β ∈ (F.roots.erase α).map (α - ·) := Multiset.mem_map_of_mem _ hβe
    have hsplit := Multiset.prod_erase hfac
    have hαβ : α - β ∈ A.nonunits := by
      have : α - β = (c - β) - (c - α) := by ring
      rw [this]; exact A.nonunits.sub_mem hβ hα
    have hrestA : (((F.roots.erase α).map (α - ·)).erase (α - β)).prod ∈ A := by
      apply multiset_prod_mem
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_erase hx)
      exact sub_mem hαA (hrootA y (Multiset.mem_of_mem_erase hy))
    apply hder.2
    rw [hprod, ← hsplit]
    exact UniqueExtensionHenselian.mul_mem_nonunits_of_mem A hαβ hrestA

  have hσA : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), σ x ∈ A ↔ x ∈ A := by
    intro σ x
    have hB := huniq (A.comap (σ : Ω →+* Ω)) (by
      ext y
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
      show σ (algebraMap K Ω y) ∈ A ↔ algebraMap K Ω y ∈ A
      rw [AlgEquiv.commutes])
    have := SetLike.ext_iff.mp hB x
    rwa [ValuationSubring.mem_comap] at this
  have hσnu : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), σ x ∈ A.nonunits ↔ x ∈ A.nonunits := by
    intro σ x
    rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, hσA,
      map_eq_zero_iff _ σ.injective]
  have hFσ : ∀ σ : Ω ≃ₐ[K] Ω, F.map (σ : Ω →+* Ω) = F := by
    intro σ
    rw [hF, Polynomial.map_map]
    congr 1
    ext r
    show σ (φ r) = φ r
    rw [hφ, AlgEquiv.commutes]
  have hfix : ∀ σ : Ω ≃ₐ[K] Ω, σ α = α := by
    intro σ
    apply huniqα
    · rw [mem_roots hF0, IsRoot, ← hFσ σ, eval_map]
      show eval₂ (σ : Ω →+* Ω) ((σ : Ω →+* Ω) α) F = 0
      rw [eval₂_at_apply]
      show σ (F.eval α) = 0
      rw [(mem_roots hF0).mp hαr, map_zero]
    · have : c - σ α = σ (c - α) := by rw [map_sub, hc, AlgEquiv.commutes]
      rw [this, hσnu]; exact hα

  have hαint : IsIntegral K α := (halg.isAlgebraic α).isIntegral
  set m := minpoly K α with hm
  set M : (Polynomial Ω) := m.map (algebraMap K Ω) with hM
  have hMm : M.Monic := (minpoly.monic hαint).map _
  have hMs : M.Splits := IsAlgClosed.splits M
  have hMroots : ∀ x ∈ M.roots, x = α := by
    intro x hx
    have hev : aeval x (minpoly K α) = 0 := by
      rw [aeval_def, ← eval_map]; exact (mem_roots hMm.ne_zero).mp hx
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (halg.isAlgebraic α) hev
    rw [← hσ, hfix σ]
  have hMeq : M = (X - C α) ^ M.natDegree := by
    conv_lhs => rw [hMs.eq_prod_roots_of_monic hMm]
    rw [(Multiset.eq_replicate (n := M.natDegree) (a := α)).mpr ⟨(hMs.natDegree_eq_card_roots).symm, hMroots⟩,
      Multiset.map_replicate, Multiset.prod_replicate]
  have hMdvd : M ∣ F := by
    have h1 : minpoly K α ∣ f.map (A.comap (algebraMap K Ω)).subtype := by
      apply minpoly.dvd
      rw [aeval_def, ← eval_map, Polynomial.map_map]
      show (f.map φ).eval α = 0
      exact (mem_roots hF0).mp hαr
    have h2 := Polynomial.map_dvd (algebraMap K Ω) h1
    rw [Polynomial.map_map] at h2
    exact h2
  have hdeg : m.natDegree = 1 := by
    have hpos : 0 < m.natDegree := minpoly.natDegree_pos hαint
    have hMdeg : M.natDegree = m.natDegree := (minpoly.monic hαint).natDegree_map _
    by_contra hne
    have h2 : 2 ≤ M.natDegree := by rw [hMdeg]; omega
    have hsq : (X - C α) ^ 2 ∣ F := (pow_dvd_pow _ h2).trans (hMeq ▸ hMdvd)
    exact hder.2 (by rw [UniqueExtensionHenselian.eval_derivative_eq_zero_of_sq_dvd hsq]; exact A.nonunits.zero_mem)
  obtain ⟨k, hk⟩ := minpoly.natDegree_eq_one_iff.mp hdeg

  have hkR : k ∈ A.comap (algebraMap K Ω) := by rw [hmemR, hk]; exact hαA
  refine ⟨⟨k, hkR⟩, ?_, ?_⟩
  · apply hφinj
    rw [map_zero, ← eval₂_at_apply, ← eval_map]
    show F.eval (algebraMap K Ω k) = 0
    rw [hk]; exact (mem_roots hF0).mp hαr
  · rw [hmaxR]
    show algebraMap K Ω (k - (a₀ : K)) ∈ A.nonunits
    rw [map_sub, hk, ← hc, ← neg_sub]
    exact A.nonunits.neg_mem hα
end S_ValuationSubring_henselianLocalRing_comap_of_forall_comap_eq_imp_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ValuationSubring.henselianLocalRing_comap_of_forall_comap_eq_imp_eq
    {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (A : ValuationSubring Ω) (hAtop : A ≠ ⊤)
    (huniq : ∀ B : ValuationSubring Ω,
      B.comap (algebraMap K Ω) = A.comap (algebraMap K Ω) → B = A) :
    HenselianLocalRing ↥(A.comap (algebraMap K Ω)) := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_henselianLocalRing_comap_of_forall_comap_eq_imp_eq.solution
end
section
namespace FermatProofs.S_ValuationSubring_exists_smul_eq_of_forall_algebraMap_mem_iff_of_isGalois

set_option autoImplicit false

noncomputable section

attribute [local instance] Ideal.Quotient.field

namespace ValConjT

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

end galois

end center

end ValConjT
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_smul_eq_of_forall_algebraMap_mem_iff_of_isGalois.ValConjT"

end
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_smul_eq_of_forall_algebraMap_mem_iff_of_isGalois.ValConjT"

open ValConjT IsLocalRing Pointwise in
theorem solution
    {E F : Type*} [Field E] [Field F] [Algebra E F] [FiniteDimensional E F] [IsGalois E F]
    (O₁ O₂ : ValuationSubring F)
    (h : ∀ x : E, algebraMap E F x ∈ O₁ ↔ algebraMap E F x ∈ O₂) :
    ∃ σ : F ≃ₐ[E] F, σ • O₁ = O₂ := by
  classical

  let O : ValuationSubring E := O₁.comap (algebraMap E F)
  have hO₁ : ∀ x : E, algebraMap E F x ∈ O₁ ↔ x ∈ O := fun x => Iff.rfl
  have hO₂ : ∀ x : E, algebraMap E F x ∈ O₂ ↔ x ∈ O := fun x => (h x).symm

  haveI : (centerQ O O₁ hO₁).IsPrime := (centerQ_isMaximal O O₁ hO₁).isPrime
  haveI : (centerQ O O₂ hO₂).IsPrime := (centerQ_isMaximal O O₂ hO₂).isPrime
  have hunder : Ideal.under ↥O (centerQ O O₁ hO₁) = Ideal.under ↥O (centerQ O O₂ hO₂) := by
    rw [← Ideal.LiesOver.over (P := centerQ O O₁ hO₁) (p := IsLocalRing.maximalIdeal ↥O),
      ← Ideal.LiesOver.over (P := centerQ O O₂ hO₂) (p := IsLocalRing.maximalIdeal ↥O)]
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ↥O ↥(integralClosure (↥O) F) Gal(F/E)
    (centerQ O O₁ hO₁) (centerQ O O₂ hO₂) hunder

  refine ⟨σ, ?_⟩
  refine (ValuationSubring.mem_iff_exists_integralClosure_valuation_eq_one_mul_eq_of_isAlgebraic O O₂ hO₂).2
    (σ • O₁) (smul_O'_over O O₁ hO₁ σ) ?_
  intro b
  rw [← mem_centerQ_iff O O₂ hO₂, val_smul_lt_one_iff O O₁ hO₁ σ b, hσ]
  exact Ideal.mem_pointwise_smul_iff_inv_smul_mem (a := σ) (S := centerQ O O₁ hO₁) (x := b)

end S_ValuationSubring_exists_smul_eq_of_forall_algebraMap_mem_iff_of_isGalois
end FermatProofs
end
section

set_option autoImplicit false

open scoped Pointwise

theorem ValuationSubring.exists_smul_eq_of_forall_algebraMap_mem_iff_of_isGalois
    {E F : Type*} [Field E] [Field F] [Algebra E F] [FiniteDimensional E F] [IsGalois E F]
    (O₁ O₂ : ValuationSubring F)
    (h : ∀ x : E, algebraMap E F x ∈ O₁ ↔ algebraMap E F x ∈ O₂) :
    ∃ σ : F ≃ₐ[E] F, σ • O₁ = O₂ := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_exists_smul_eq_of_forall_algebraMap_mem_iff_of_isGalois.solution
end
section
namespace FermatProofs.S_ValuationSubring_eq_of_comap_eq_of_forall_mem_decompositionSubgroup

set_option autoImplicit false

open scoped Pointwise

namespace DecFieldUniqueExt

section GaloisCore

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

abbrev restr (M : Type*) [Field M] [Algebra M L] (A : ValuationSubring L) : ValuationSubring M :=
  A.comap (algebraMap M L)

lemma mem_restr {M : Type*} [Field M] [Algebra M L] (A : ValuationSubring L) (x : M) :
    x ∈ restr M A ↔ algebraMap M L x ∈ A := ValuationSubring.mem_comap

theorem eq_of_forall_smul_eq_of_forall_algebraMap_mem_iff [IsGalois K L]
    (A B : ValuationSubring L) (hdec : ∀ σ : L ≃ₐ[K] L, σ • A = A)
    (h : ∀ x : K, algebraMap K L x ∈ B ↔ algebraMap K L x ∈ A) :
    B = A := by
  classical
  ext x

  let M : FiniteGaloisIntermediateField K L := FiniteGaloisIntermediateField.adjoin K ({x} : Set L)
  have hxM : x ∈ M.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin K ({x} : Set L) (Set.mem_singleton x)

  have hagree : ∀ z : K, algebraMap K M z ∈ restr M A ↔ algebraMap K M z ∈ restr M B := by
    intro z
    rw [mem_restr, mem_restr, ← IsScalarTower.algebraMap_apply]
    exact (h z).symm

  obtain ⟨σ, hσ⟩ :=
    ValuationSubring.exists_smul_eq_of_forall_algebraMap_mem_iff_of_isGalois
      (E := K) (F := M) (restr M A) (restr M B) hagree

  let τ : L ≃ₐ[K] L := σ.liftNormal L
  have hτA : τ • A = A := hdec τ

  have key : ∀ y : M, (algebraMap M L y ∈ B ↔ algebraMap M L (σ⁻¹ y) ∈ A) := by
    intro y
    rw [← mem_restr (A := B), ← hσ, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
      AlgEquiv.smul_def, mem_restr]
  have hτinv : τ (algebraMap M L (σ⁻¹ ⟨x, hxM⟩)) = x := by
    rw [AlgEquiv.liftNormal_commutes]
    simp
  have hτinv' : τ ((σ.symm ⟨x, hxM⟩ : M) : L) = x := hτinv
  constructor
  · intro hxB
    have h1 : algebraMap M L (σ⁻¹ ⟨x, hxM⟩) ∈ A := (key ⟨x, hxM⟩).mp hxB
    have h2 : τ • algebraMap M L (σ⁻¹ ⟨x, hxM⟩) ∈ τ • A :=
      ValuationSubring.smul_mem_pointwise_smul τ _ A h1
    rw [hτA] at h2
    simpa [AlgEquiv.smul_def, hτinv'] using h2
  · intro hxA
    apply (key ⟨x, hxM⟩).mpr
    have : τ⁻¹ • x ∈ τ⁻¹ • A := ValuationSubring.smul_mem_pointwise_smul τ⁻¹ _ A hxA
    rw [inv_smul_eq_iff.mpr hτA.symm] at this
    convert this using 1
    rw [AlgEquiv.smul_def, eq_comm, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    exact hτinv.symm

end GaloisCore

section Valuation

variable {Ω : Type*} [Field Ω]

lemma pow_mem_iff (V : ValuationSubring Ω) {n : ℕ} (hn : n ≠ 0) (x : Ω) :
    x ^ n ∈ V ↔ x ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff hn

end Valuation

section AbsFixed

variable {L Ω : Type*} [Field L] [Field Ω] [Algebra L Ω]

abbrev absFixed (L Ω : Type*) [Field L] [Field Ω] [Algebra L Ω] : IntermediateField L Ω :=
  IntermediateField.fixedField (⊤ : Subgroup (Ω ≃ₐ[L] Ω))

def overFixed (σ : Ω ≃ₐ[L] Ω) : Ω ≃ₐ[absFixed L Ω] Ω :=
  { σ.toRingEquiv with
    commutes' := fun z ↦ (IntermediateField.mem_fixedField_iff _ _).mp z.2 σ trivial }

@[scoped simp] lemma overFixed_apply (σ : Ω ≃ₐ[L] Ω) (x : Ω) : overFixed σ x = σ x := rfl

lemma overFixed_symm_apply (σ : Ω ≃ₐ[L] Ω) (x : Ω) : (overFixed σ).symm x = σ.symm x := rfl

lemma restrictScalars_overFixed (σ : Ω ≃ₐ[L] Ω) : (overFixed σ).restrictScalars L = σ := by
  ext x; rfl

lemma overFixed_restrictScalars (τ : Ω ≃ₐ[absFixed L Ω] Ω) :
    overFixed (τ.restrictScalars L) = τ := by
  ext x; rfl

lemma perfectField_absFixed [IsAlgClosed Ω] : PerfectField (absFixed L Ω) := by
  obtain ⟨p, hp⟩ := ExpChar.exists Ω
  haveI : ExpChar (absFixed L Ω) p :=
    RingHom.expChar (algebraMap (absFixed L Ω) Ω) (algebraMap (absFixed L Ω) Ω).injective p
  haveI : PerfectRing (absFixed L Ω) p := by
    refine PerfectRing.ofSurjective _ p fun y ↦ ?_
    have hp0 : 0 < p := expChar_pos Ω p
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y : Ω) hp0
    have hzfix : z ∈ absFixed L Ω := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ _
      apply frobenius_inj Ω p
      simp only [frobenius_def]
      rw [← map_pow, hz]
      exact (IntermediateField.mem_fixedField_iff _ _).mp y.2 σ trivial
    refine ⟨⟨z, hzfix⟩, ?_⟩
    apply Subtype.ext
    simp only [frobenius_def]
    exact hz
  exact PerfectRing.toPerfectField _ p

lemma isGalois_absFixed [Algebra.IsAlgebraic L Ω] [IsAlgClosed Ω] :
    IsGalois (absFixed L Ω) Ω := by
  haveI : Algebra.IsAlgebraic (absFixed L Ω) Ω := Algebra.IsAlgebraic.tower_top (K := L) _
  haveI : IsAlgClosure (absFixed L Ω) Ω := ⟨inferInstance, inferInstance⟩
  haveI : PerfectField (absFixed L Ω) := perfectField_absFixed
  exact ⟨⟩

lemma exists_pow_mem_range_of_mem_absFixed [Normal L Ω] (q : ℕ) [ExpChar L q]
    {z : Ω} (hz : z ∈ absFixed L Ω) :
    ∃ n : ℕ, z ^ q ^ n ∈ (algebraMap L Ω).range := by
  classical
  have hzint : IsIntegral L z := Algebra.IsIntegral.isIntegral z
  rw [← minpoly.natSepDegree_eq_one_iff_pow_mem q]

  have hfix : ∀ σ : Ω ≃ₐ[L] Ω, σ z = z := fun σ ↦
    (IntermediateField.mem_fixedField_iff _ _).mp hz σ trivial

  haveI : Normal L Ω := inferInstance
  let E := AlgebraicClosure Ω
  rw [Polynomial.natSepDegree_eq_of_isAlgClosed (E := E)]

  have hroots : ((minpoly L z).aroots E).toFinset = {algebraMap Ω E z} := by
    ext y
    simp only [Multiset.mem_toFinset, Finset.mem_singleton]
    constructor
    · intro hy
      have hy' : Polynomial.aeval y (minpoly L z) = 0 := by
        rw [Polynomial.mem_roots', Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hy
        exact hy.2

      have hsplit := Normal.splits (inferInstance : Normal L Ω) z

      have : y ∈ (minpoly L z).rootSet E := by
        rw [Polynomial.mem_rootSet]
        exact ⟨minpoly.ne_zero hzint, hy'⟩
      rw [← Polynomial.Splits.image_rootSet hsplit (IsScalarTower.toAlgHom L Ω E)] at this
      obtain ⟨w, hw, rfl⟩ := this
      rw [Polynomial.mem_rootSet] at hw
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := L) hzint.isAlgebraic hw.2
      rw [hfix σ] at hσ
      subst hσ
      rfl
    · rintro rfl
      rw [Polynomial.mem_roots', Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      refine ⟨?_, ?_⟩
      · exact Polynomial.map_ne_zero (minpoly.ne_zero hzint)
      · rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  rw [hroots, Finset.card_singleton]

lemma mem_iff_of_mem_absFixed [Normal L Ω] (A B : ValuationSubring Ω)
    (h : ∀ x : L, algebraMap L Ω x ∈ B ↔ algebraMap L Ω x ∈ A)
    {z : Ω} (hz : z ∈ absFixed L Ω) : z ∈ B ↔ z ∈ A := by
  obtain ⟨q, hq⟩ := ExpChar.exists L
  obtain ⟨n, ⟨ℓ, hℓ⟩⟩ := exists_pow_mem_range_of_mem_absFixed q hz
  have hqn : q ^ n ≠ 0 := pow_ne_zero n (expChar_pos L q).ne'
  rw [← pow_mem_iff B hqn, ← pow_mem_iff A hqn, ← hℓ]
  exact h ℓ

end AbsFixed

section Main

variable {L Ω : Type*} [Field L] [Field Ω] [Algebra L Ω]

theorem eq_of_forall_smul_eq_of_forall_algebraMap_mem_iff_of_isAlgClosed
    [Algebra.IsAlgebraic L Ω] [IsAlgClosed Ω]
    (A B : ValuationSubring Ω) (hdec : ∀ σ : Ω ≃ₐ[L] Ω, σ • A = A)
    (h : ∀ x : L, algebraMap L Ω x ∈ B ↔ algebraMap L Ω x ∈ A) :
    B = A := by
  haveI := isGalois_absFixed (L := L) (Ω := Ω)
  haveI : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  refine eq_of_forall_smul_eq_of_forall_algebraMap_mem_iff (K := absFixed L Ω) A B
    (fun τ ↦ ?_) (fun z ↦ mem_iff_of_mem_absFixed A B h z.2)

  have hτ : (τ.restrictScalars L) • A = A := hdec (τ.restrictScalars L)
  ext y
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.aut_inv]
  conv_rhs => rw [← hτ]
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.aut_inv]
  rfl

end Main

end DecFieldUniqueExt
p2m_reactivate "FermatProofs.S_ValuationSubring_eq_of_comap_eq_of_forall_mem_decompositionSubgroup.DecFieldUniqueExt"

universe u

theorem solution
    {L : Type u} [Field L] {Ω : Type u} [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
    (A : ValuationSubring Ω)
    (hdec : ∀ σ : Ω ≃ₐ[L] Ω, σ ∈ A.decompositionSubgroup L)
    (B : ValuationSubring Ω) (hB : B.comap (algebraMap L Ω) = A.comap (algebraMap L Ω)) :
    B = A := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  refine DecFieldUniqueExt.eq_of_forall_smul_eq_of_forall_algebraMap_mem_iff_of_isAlgClosed
    (L := L) A B (fun σ ↦ hdec σ) (fun x ↦ ?_)
  rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, hB]
end S_ValuationSubring_eq_of_comap_eq_of_forall_mem_decompositionSubgroup
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ValuationSubring.eq_of_comap_eq_of_forall_mem_decompositionSubgroup
    {L : Type u} [Field L] {Ω : Type u} [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
    (A : ValuationSubring Ω)
    (hdec : ∀ σ : Ω ≃ₐ[L] Ω, σ ∈ A.decompositionSubgroup L)
    (B : ValuationSubring Ω) (hB : B.comap (algebraMap L Ω) = A.comap (algebraMap L Ω)) :
    B = A := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_eq_of_comap_eq_of_forall_mem_decompositionSubgroup.solution
end
section
namespace FermatProofs.S_Ideal_ramificationIdx_under_eq_one_and_inertiaDeg_under_eq_one_of_isGaloisGroup_stabilizer

set_option autoImplicit false

universe u

open scoped Pointwise

theorem solution
    {A : Type u} {B : Type u} {C : Type u}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]
    [Algebra A C] [Module.Finite A C] [Module.IsTorsionFree A C]
    [Algebra A B] [Algebra B C] [IsScalarTower A B C] [Module.Finite B C] [Module.IsTorsionFree B C]
    (G : Type u) [Group G] [Finite G] [MulSemiringAction G C] [IsGaloisGroup G A C]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥) (P : Ideal C) [P.IsMaximal] [P.LiesOver p]
    [IsGaloisGroup ↥(MulAction.stabilizer G P) B C] :
    Ideal.ramificationIdx' p (P.under B) = 1 ∧ Ideal.inertiaDeg' p (P.under B) = 1 := by
  classical
  set q : Ideal B := P.under B with hq
  have hinjAC : Function.Injective (algebraMap A C) := FaithfulSMul.algebraMap_injective A C
  have hinjBC : Function.Injective (algebraMap B C) := FaithfulSMul.algebraMap_injective B C
  have hinjAB : Function.Injective (algebraMap A B) := by
    intro a b h
    apply hinjAC
    rw [IsScalarTower.algebraMap_apply A B C, IsScalarTower.algebraMap_apply A B C, h]

  haveI : Algebra.IsIntegral B C := Algebra.IsIntegral.of_finite B C
  haveI hqmax : q.IsMaximal := Ideal.IsMaximal.under B P
  haveI : P.LiesOver q := ⟨rfl⟩
  haveI : q.LiesOver p := by
    constructor
    rw [hq, Ideal.under_under]
    exact Ideal.LiesOver.over
  have hq0 : q ≠ ⊥ := by
    intro h0
    apply hp
    have : q.under A = p := (Ideal.LiesOver.over (p := p) (P := q)).symm
    rw [← this, h0]
    exact Ideal.comap_bot_of_injective _ hinjAB

  have h1 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p C G
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P G, Ideal.inertiaDegIn_eq_inertiaDeg p P G,
    ← Algebra.IsInvariant.orbit_eq_primesOver A C G p P, ← MulAction.index_stabilizer] at h1
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (p := p) (q := P) hp,
    ← Ideal.inertiaDeg'_eq_inertiaDeg (p := p) (P := P)] at h1
  have hD1 : Ideal.ramificationIdx' p P * Ideal.inertiaDeg' p P = Nat.card ↥(MulAction.stabilizer G P) := by
    have hidx := (MulAction.stabilizer G P).index_mul_card
    have hne : (MulAction.stabilizer G P).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne)
    rw [h1, hidx]

  have hPO : q.primesOver C = {P} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
    intro Q hQ
    haveI := hQ.1
    haveI := hQ.2
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup q P Q ↥(MulAction.stabilizer G P)
    rw [← hσ]
    show ((σ : G) • P) = P
    exact σ.2
  have h2 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q C ↥(MulAction.stabilizer G P)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx q P ↥(MulAction.stabilizer G P),
    Ideal.inertiaDegIn_eq_inertiaDeg q P ↥(MulAction.stabilizer G P), hPO, Set.ncard_singleton, one_mul] at h2
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (p := q) (q := P) hq0,
    ← Ideal.inertiaDeg'_eq_inertiaDeg (p := q) (P := P)] at h2

  have he := Ideal.ramificationIdx_algebra_tower (p := p) (P := q) (Q := P)
    (by rw [Ne, Ideal.map_eq_bot_iff_of_injective hinjBC]; exact hq0)
    (by rw [Ne, Ideal.map_eq_bot_iff_of_injective hinjAC]; exact hp)
    (Ideal.map_le_iff_le_comap.mpr le_rfl)
  have hf := Ideal.inertiaDeg_algebra_tower p q P

  have hne : Ideal.ramificationIdx' q P * Ideal.inertiaDeg' q P ≠ 0 := by
    rw [h2]; exact Nat.card_pos.ne'
  have h3 : Ideal.ramificationIdx' p P * Ideal.inertiaDeg' p P =
      Ideal.ramificationIdx' q P * Ideal.inertiaDeg' q P := hD1.trans h2.symm
  rw [he, hf] at h3
  have hprod : (Ideal.ramificationIdx' p q * Ideal.inertiaDeg' p q) *
      (Ideal.ramificationIdx' q P * Ideal.inertiaDeg' q P) =
      1 * (Ideal.ramificationIdx' q P * Ideal.inertiaDeg' q P) := by
    calc (Ideal.ramificationIdx' p q * Ideal.inertiaDeg' p q) * (Ideal.ramificationIdx' q P * Ideal.inertiaDeg' q P)
        = (Ideal.ramificationIdx' p q * Ideal.ramificationIdx' q P) * (Ideal.inertiaDeg' p q * Ideal.inertiaDeg' q P) := by ring
      _ = 1 * (Ideal.ramificationIdx' q P * Ideal.inertiaDeg' q P) := by rw [h3, one_mul]
  have h11 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) hprod
  exact ⟨Nat.eq_one_of_mul_eq_one_right h11, Nat.eq_one_of_mul_eq_one_left h11⟩
end S_Ideal_ramificationIdx_under_eq_one_and_inertiaDeg_under_eq_one_of_isGaloisGroup_stabilizer
end FermatProofs
end
section

set_option autoImplicit false

universe u

open scoped Pointwise

theorem Ideal.ramificationIdx_under_eq_one_and_inertiaDeg_under_eq_one_of_isGaloisGroup_stabilizer
    {A : Type u} {B : Type u} {C : Type u}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]
    [Algebra A C] [Module.Finite A C] [Module.IsTorsionFree A C]
    [Algebra A B] [Algebra B C] [IsScalarTower A B C] [Module.Finite B C] [Module.IsTorsionFree B C]
    (G : Type u) [Group G] [Finite G] [MulSemiringAction G C] [IsGaloisGroup G A C]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥) (P : Ideal C) [P.IsMaximal] [P.LiesOver p]
    [IsGaloisGroup ↥(MulAction.stabilizer G P) B C] :
    Ideal.ramificationIdx' p (P.under B) = 1 ∧ Ideal.inertiaDeg' p (P.under B) = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_Ideal_ramificationIdx_under_eq_one_and_inertiaDeg_under_eq_one_of_isGaloisGroup_stabilizer.solution
end
section
namespace FermatProofs.S_ValuationSubring_integralClosure_le_and_exists_ideal_mem_iff_mem_nonunits_and_mem_iff_exists_of_isDiscreteValuationRing

set_option autoImplicit false

universe u

open scoped Pointwise

set_option linter.unusedSectionVars false

namespace IntegralClosureCenter₂

section NoK

variable {C : Type u} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  {M : Type u} [Field M] [Algebra C M]

theorem coe_mem (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (b : ↥(integralClosure C M)) : (b : M) ∈ V := by
  have hb : IsIntegral C (b : M) := b.2
  set φ : C →+* ↥V := (algebraMap C M).codRestrict V hCV with hφ
  have hcomp : (algebraMap (↥V) M).comp φ = algebraMap C M := RingHom.ext fun _ => rfl
  have hb' : IsIntegral (↥V) (b : M) := by
    obtain ⟨p, hp, hpb⟩ := hb
    refine ⟨p.map φ, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact hpb
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ↥V) (K := M)).mp hb'
  rw [← hy]
  exact y.2

noncomputable def psi (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V) :
    ↥(integralClosure C M) →+* ↥V :=
  (algebraMap (↥(integralClosure C M)) M).codRestrict V (coe_mem V hCV)

noncomputable def PP (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V) :
    Ideal ↥(integralClosure C M) :=
  (IsLocalRing.maximalIdeal ↥V).comap (psi V hCV)

theorem mem_centreIdeal_iff₂ (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (b : ↥(integralClosure C M)) :
    b ∈ PP V hCV ↔ (b : M) ∈ V.nonunits := by
  rw [PP, Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff]
  rfl

scoped instance ValuationCenter_isPrime (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V) :
    (PP V hCV).IsPrime := by
  unfold PP; infer_instance

theorem under_centreIdeal (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (hCVmax : ∀ c : C, algebraMap C M c ∈ V.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C) :
    (PP V hCV).under C = IsLocalRing.maximalIdeal C := by
  ext c
  rw [Ideal.under_def, Ideal.mem_comap, mem_centreIdeal_iff₂, ← hCVmax]
  rfl

theorem PP_liesOver_maximalIdeal (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (hCVmax : ∀ c : C, algebraMap C M c ∈ V.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C) :
    (PP V hCV).LiesOver (IsLocalRing.maximalIdeal C) :=
  ⟨(under_centreIdeal V hCV hCVmax).symm⟩

theorem coe_ne_zero_of_not_mem (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (s : ↥(integralClosure C M)) (hs : s ∉ PP V hCV) : (s : M) ≠ 0 := by
  intro h0
  apply hs
  have : s = 0 := by exact_mod_cast h0
  rw [this]; exact Ideal.zero_mem _

end NoK

section WithK

variable {C : Type u} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  (K : Type u) [Field K] [Algebra C K] [IsFractionRing C K]
  {M : Type u} [Field M] [Algebra K M] [Algebra C M] [IsScalarTower C K M]

include K in
theorem exists_unif (V : ValuationSubring M)
    (hCVmax : ∀ c : C, algebraMap C M c ∈ V.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C) :
    ∃ ϖ : C, ϖ ≠ 0 ∧ algebraMap C M ϖ ≠ 0 ∧ algebraMap C M ϖ ∈ V.nonunits := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible C
  refine ⟨ϖ, hϖ.ne_zero, ?_, (hCVmax ϖ).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)⟩
  rw [IsScalarTower.algebraMap_apply C K M]
  exact (map_ne_zero (algebraMap K M)).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective C K)).mpr hϖ.ne_zero)

include K in
theorem PP_ne_bot_of_dominates (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (hCVmax : ∀ c : C, algebraMap C M c ∈ V.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C) :
    PP V hCV ≠ ⊥ := by
  obtain ⟨ϖ, hϖ0, hϖM, hϖV⟩ := exists_unif K V hCVmax
  intro h
  have hmem : algebraMap C (↥(integralClosure C M)) ϖ ∈ PP V hCV := by
    rw [mem_centreIdeal_iff₂]
    simpa using hϖV
  rw [h, Ideal.mem_bot] at hmem
  apply hϖM
  have := congrArg (fun b : ↥(integralClosure C M) => (b : M)) hmem
  simpa using this

include K in
theorem V_ne_top (V : ValuationSubring M)
    (hCVmax : ∀ c : C, algebraMap C M c ∈ V.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C) :
    V ≠ ⊤ := by
  obtain ⟨ϖ, hϖ0, hϖM, hϖV⟩ := exists_unif K V hCVmax
  intro h
  rcases (ValuationSubring.mem_nonunits_iff_or V).mp hϖV with h0 | hinv
  · exact hϖM h0
  · exact hinv (h.symm ▸ ValuationSubring.mem_top _)

variable [FiniteDimensional K M] [Algebra.IsSeparable K M]

include K in
theorem PP_isMaximal_of_dominates (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (hCVmax : ∀ c : C, algebraMap C M c ∈ V.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C) :
    (PP V hCV).IsMaximal := by
  haveI : IsDedekindDomain ↥(integralClosure C M) := integralClosure.isDedekindDomain C K M
  exact Ideal.IsPrime.isMaximal inferInstance (PP_ne_bot_of_dominates K V hCV hCVmax)

include K in
theorem main (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (hCVmax : ∀ c : C, algebraMap C M c ∈ V.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C) :
    (∀ b : ↥(integralClosure C M), (b : M) ∈ V) ∧
    ∃ P : Ideal ↥(integralClosure C M), P.IsMaximal ∧ P.LiesOver (IsLocalRing.maximalIdeal C) ∧
      (∀ b : ↥(integralClosure C M), b ∈ P ↔ (b : M) ∈ V.nonunits) ∧
      (∀ y : M, y ∈ V ↔ ∃ b s : ↥(integralClosure C M), s ∉ P ∧ y * (s : M) = (b : M)) := by
  haveI hDD : IsDedekindDomain ↥(integralClosure C M) := integralClosure.isDedekindDomain C K M
  haveI hFR : IsFractionRing ↥(integralClosure C M) M :=
    IsIntegralClosure.isFractionRing_of_finite_extension C K M ↥(integralClosure C M)
  refine ⟨coe_mem V hCV, PP V hCV, PP_isMaximal_of_dominates K V hCV hCVmax, PP_liesOver_maximalIdeal V hCV hCVmax,
    mem_centreIdeal_iff₂ V hCV, ?_⟩
  let v : IsDedekindDomain.HeightOneSpectrum ↥(integralClosure C M) :=
    ⟨PP V hCV, inferInstance, PP_ne_bot_of_dominates K V hCV hCVmax⟩
  have hle : IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime M v ≤ V := by
    rintro x ⟨a, s, hs, rfl⟩
    have ha : algebraMap (↥(integralClosure C M)) M a ∈ V := coe_mem V hCV a
    have hsV : algebraMap (↥(integralClosure C M)) M s ∈ V := coe_mem V hCV s
    have hs' : (s : M) ∉ V.nonunits := fun h => hs ((mem_centreIdeal_iff₂ V hCV s).mpr h)
    rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hs'
    exact V.mul_mem _ _ ha hs'.2
  have heq : IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime M v = V :=
    ValuationSubring.eq_of_le_of_ne_top _ hle (V_ne_top K V hCVmax)
  intro y
  have key : y ∈ V ↔ y ∈ IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime M v := by
    rw [heq]
  rw [key]
  constructor
  · rintro ⟨b, s, hs, rfl⟩
    refine ⟨b, s, hs, ?_⟩
    rw [← eq_mul_inv_iff_mul_eq₀ (coe_ne_zero_of_not_mem V hCV s hs)]
    rfl
  · rintro ⟨b, s, hs, h⟩
    refine ⟨b, s, hs, ?_⟩
    change y = (b : M) * ((s : M))⁻¹
    rw [eq_mul_inv_iff_mul_eq₀ (coe_ne_zero_of_not_mem V hCV s hs)]
    exact h

end WithK

end IntegralClosureCenter₂
p2m_reactivate "FermatProofs.S_ValuationSubring_integralClosure_le_and_exists_ideal_mem_iff_mem_nonunits_and_mem_iff_exists_of_isDiscreteValuationRing.IntegralClosureCenter₂"

theorem solution
    {C : Type u} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    (K : Type u) [Field K] [Algebra C K] [IsFractionRing C K]
    {M : Type u} [Field M] [Algebra K M] [Algebra C M] [IsScalarTower C K M]
    [FiniteDimensional K M] [Algebra.IsSeparable K M]
    (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (hCVmax : ∀ c : C, algebraMap C M c ∈ V.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C) :
    (∀ b : ↥(integralClosure C M), (b : M) ∈ V) ∧
    ∃ P : Ideal ↥(integralClosure C M), P.IsMaximal ∧ P.LiesOver (IsLocalRing.maximalIdeal C) ∧
      (∀ b : ↥(integralClosure C M), b ∈ P ↔ (b : M) ∈ V.nonunits) ∧
      (∀ y : M, y ∈ V ↔ ∃ b s : ↥(integralClosure C M), s ∉ P ∧ y * (s : M) = (b : M)) := by
  exact IntegralClosureCenter₂.main K V hCV hCVmax
end S_ValuationSubring_integralClosure_le_and_exists_ideal_mem_iff_mem_nonunits_and_mem_iff_exists_of_isDiscreteValuationRing
end FermatProofs
end
section

set_option autoImplicit false

universe u

open scoped Pointwise

theorem ValuationSubring.integralClosure_le_and_exists_ideal_mem_iff_mem_nonunits_and_mem_iff_exists_of_isDiscreteValuationRing
    {C : Type u} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    (K : Type u) [Field K] [Algebra C K] [IsFractionRing C K]
    {M : Type u} [Field M] [Algebra K M] [Algebra C M] [IsScalarTower C K M]
    [FiniteDimensional K M] [Algebra.IsSeparable K M]
    (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (hCVmax : ∀ c : C, algebraMap C M c ∈ V.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C) :
    (∀ b : ↥(integralClosure C M), (b : M) ∈ V) ∧
    ∃ P : Ideal ↥(integralClosure C M), P.IsMaximal ∧ P.LiesOver (IsLocalRing.maximalIdeal C) ∧
      (∀ b : ↥(integralClosure C M), b ∈ P ↔ (b : M) ∈ V.nonunits) ∧
      (∀ y : M, y ∈ V ↔ ∃ b s : ↥(integralClosure C M), s ∉ P ∧ y * (s : M) = (b : M)) := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_integralClosure_le_and_exists_ideal_mem_iff_mem_nonunits_and_mem_iff_exists_of_isDiscreteValuationRing.solution
end
section
namespace FermatProofs.S_IsDedekindDomain_exists_zpow_mul_div_of_ramificationIdx_eq_one

set_option autoImplicit false

universe u

open scoped Pointwise

open IsDedekindDomain WithZero

theorem solution
    {A : Type u} {B : Type u} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] (π : A) (p : Ideal A) [p.IsMaximal] (hp : p = Ideal.span {π})
    (q : Ideal B) [q.IsMaximal] (hq : q ≠ ⊥) (hpq : Ideal.map (algebraMap A B) p ≤ q)
    (he : Ideal.ramificationIdx' p q = 1)
    (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L]
    (z : L) (hz : z ≠ 0) :
    ∃ (n : ℤ) (b s : B), b ∉ q ∧ s ∉ q ∧
      z * (algebraMap B L s) = (algebraMap A L π) ^ n * algebraMap B L b := by
  classical

  let v : HeightOneSpectrum B := ⟨q, inferInstance, hq⟩
  have hv : v.asIdeal = q := rfl
  set πB : B := algebraMap A B π with hπB
  have hmap : Ideal.map (algebraMap A B) p = Ideal.span {πB} := by
    rw [hp, Ideal.map_span, Set.image_singleton]

  have hπB0 : πB ≠ 0 := by
    intro h0
    have hbot : Ideal.map (algebraMap A B) p = ⊥ := by rw [hmap, h0, Ideal.span_singleton_eq_bot]
    have : Ideal.ramificationIdx' p q = 0 :=
      Ideal.ramificationIdx_eq_zero (fun n => ⟨n + 1, by rw [hbot]; exact bot_le, Nat.lt_succ_self n⟩)
    omega
  have hmap0 : Ideal.map (algebraMap A B) p ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]; exact hπB0
  have hvπ : v.intValuation πB = exp (-1 : ℤ) := by
    rw [v.intValuation_eq_exp_neg_multiplicity hπB0, hv, ← hmap,
      ← Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hmap0 (inferInstance : q.IsPrime), he]
    rfl
  have hπL : algebraMap A L π = algebraMap B L πB := by
    rw [hπB, ← IsScalarTower.algebraMap_apply]
  have hwπ : v.valuation L (algebraMap A L π) = exp (-1 : ℤ) := by
    rw [hπL, HeightOneSpectrum.valuation_of_algebraMap, hvπ]
  have hπL0 : algebraMap A L π ≠ 0 := by
    rw [hπL]; exact (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hπB0

  have hwz0 : v.valuation L z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  set k : ℤ := log (v.valuation L z) with hk
  have hwz : v.valuation L z = exp k := by rw [hk, exp_log hwz0]

  set y : L := z * (algebraMap A L π) ^ k with hy
  have hwy : v.valuation L y = 1 := by
    rw [hy, map_mul, map_zpow₀, hwz, hwπ, ← exp_zsmul, ← exp_add]
    simp

  obtain ⟨b, ⟨s, hs⟩, hbs⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v y hwy.le
  have hs' : s ∉ q := hs
  have hws : v.valuation L (algebraMap B L s) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact (v.intValuation_eq_one_iff_mem_primeCompl s).mpr hs
  have hb' : b ∉ q := by
    have hwb : v.valuation L (algebraMap B L b) = 1 := by rw [← hbs, map_mul, hwy, hws, one_mul]
    rw [HeightOneSpectrum.valuation_of_algebraMap] at hwb
    exact (v.intValuation_eq_one_iff_mem_primeCompl b).mp hwb
  refine ⟨-k, b, s, hb', hs', ?_⟩

  rw [← hbs, hy, zpow_neg]
  field_simp
end S_IsDedekindDomain_exists_zpow_mul_div_of_ramificationIdx_eq_one
end FermatProofs
end
section

set_option autoImplicit false

universe u

open scoped Pointwise

theorem IsDedekindDomain.exists_zpow_mul_div_of_ramificationIdx_eq_one
    {A : Type u} {B : Type u} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] (π : A) (p : Ideal A) [p.IsMaximal] (hp : p = Ideal.span {π})
    (q : Ideal B) [q.IsMaximal] (hq : q ≠ ⊥) (hpq : Ideal.map (algebraMap A B) p ≤ q)
    (he : Ideal.ramificationIdx' p q = 1)
    (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L]
    (z : L) (hz : z ≠ 0) :
    ∃ (n : ℤ) (b s : B), b ∉ q ∧ s ∉ q ∧
      z * (algebraMap B L s) = (algebraMap A L π) ^ n * algebraMap B L b := by p2m_exact_reverting @_root_.FermatProofs.S_IsDedekindDomain_exists_zpow_mul_div_of_ramificationIdx_eq_one.solution
end
section
namespace FermatProofs.S_ValuationSubring_exists_ne_zero_and_div_mem_of_forall_smul_eq_imp_apply_eq

set_option autoImplicit false

universe u

open scoped Pointwise

namespace ValuationDivisionMembership

theorem isTorsionFree_of_injective {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S] [Algebra R S]
    (h : Function.Injective (algebraMap R S)) : Module.IsTorsionFree R S :=
  Module.IsTorsionFree.of_smul_eq_zero (fun r m hm => by
    rw [Algebra.smul_def, mul_eq_zero] at hm
    rcases hm with h1 | h1
    · left; exact h (by rw [h1, map_zero])
    · right; exact h1)

theorem inv_mem_of_not_mem_nonunits {M : Type*} [Field M] (V : ValuationSubring M) {x : M}
    (hx : x ∉ V.nonunits) : x⁻¹ ∈ V := by
  rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hx
  exact hx.2

theorem ne_zero_of_not_mem_nonunits {M : Type*} [Field M] (V : ValuationSubring M) {x : M}
    (hx : x ∉ V.nonunits) : x ≠ 0 := by
  rintro rfl; exact hx V.nonunits.zero_mem

end ValuationDivisionMembership

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 12800000 in
theorem solution
    {C : Type u} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    (K : Type u) [Field K] [Algebra C K] [IsFractionRing C K]
    {M : Type u} [Field M] [Algebra K M] [Algebra C M] [IsScalarTower C K M]
    [FiniteDimensional K M] [IsGalois K M]
    (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (hCVmax : ∀ c : C, algebraMap C M c ∈ V.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C)
    (z : M) (hz : z ≠ 0)
    (hfix : ∀ σ : M ≃ₐ[K] M, σ • V = V → σ z = z) :
    ∃ c : K, c ≠ 0 ∧ z * (algebraMap K M c)⁻¹ ∈ V ∧ algebraMap K M c * z⁻¹ ∈ V := by
  classical
  haveI : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.of_finite K M

  have hinjCK : Function.Injective (algebraMap C K) := IsFractionRing.injective C K
  have hinjCM : Function.Injective (algebraMap C M) := by
    rw [IsScalarTower.algebraMap_eq C K M]; exact (algebraMap K M).injective.comp hinjCK

  haveI : IsIntegralClosure ↥(integralClosure C M) C M := inferInstance
  haveI hBfin : Module.Finite C ↥(integralClosure C M) := IsIntegralClosure.finite C K M ↥(integralClosure C M)
  haveI hBded : IsDedekindDomain ↥(integralClosure C M) := IsIntegralClosure.isDedekindDomain C K M ↥(integralClosure C M)
  haveI : IsFractionRing ↥(integralClosure C M) M :=
    IsIntegralClosure.isFractionRing_of_finite_extension C K M ↥(integralClosure C M)
  have hinjCB : Function.Injective (algebraMap C ↥(integralClosure C M)) := by
    intro a b h; apply hinjCM
    rw [IsScalarTower.algebraMap_apply C ↥(integralClosure C M) M, IsScalarTower.algebraMap_apply C ↥(integralClosure C M) M, h]
  haveI : Module.IsTorsionFree C ↥(integralClosure C M) := ValuationDivisionMembership.isTorsionFree_of_injective hinjCB
  letI instG : MulSemiringAction (M ≃ₐ[K] M) ↥(integralClosure C M) :=
    IsIntegralClosure.MulSemiringAction C K M ↥(integralClosure C M)
  haveI : IsGaloisGroup (M ≃ₐ[K] M) C ↥(integralClosure C M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[K] M) C ↥(integralClosure C M) K M
  have hsmulB : ∀ (σ : M ≃ₐ[K] M) (b : ↥(integralClosure C M)),
      ((σ • b : ↥(integralClosure C M)) : M) = σ (b : M) := fun σ b => algebraMap_galRestrict_apply C σ b

  obtain ⟨hBV, P, hPmax, hPover, hPmem, hLocalGroupFactor⟩ :=
    ValuationSubring.integralClosure_le_and_exists_ideal_mem_iff_mem_nonunits_and_mem_iff_exists_of_isDiscreteValuationRing
      K V hCV hCVmax
  haveI := hPmax
  haveI := hPover

  have hHV : ∀ σ : M ≃ₐ[K] M, σ ∈ MulAction.stabilizer (M ≃ₐ[K] M) P → σ • V = V := by
    intro σ hσ
    have hσP : σ • P = P := hσ

    have hfwd : ∀ (τ : M ≃ₐ[K] M), τ • P = P → ∀ y : M, y ∈ V → τ y ∈ V := by
      intro τ hτ y hy
      obtain ⟨b, s, hs, hys⟩ := (hLocalGroupFactor y).mp hy
      refine (hLocalGroupFactor (τ y)).mpr ⟨τ • b, τ • s, ?_, ?_⟩
      · intro h
        apply hs
        have : τ • s ∈ τ • P := by rw [hτ]; exact h
        exact Ideal.smul_mem_pointwise_smul_iff.mp this
      · rw [hsmulB, hsmulB, ← map_mul, hys]
    ext y
    rw [ValuationSubring.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hfwd σ hσP v hv
    · intro hy
      refine ⟨σ⁻¹ • y, ?_, by simp⟩
      have hσP' : σ⁻¹ • P = P := by
        rw [inv_smul_eq_iff, hσP]
      exact hfwd σ⁻¹ hσP' y hy

  set H : Subgroup (M ≃ₐ[K] M) := MulAction.stabilizer (M ≃ₐ[K] M) P with hH
  let Z : IntermediateField K M := FixedPoints.intermediateField ↥H
  have hzZ : z ∈ Z := fun h => hfix h (hHV h h.2)
  haveI : IsGaloisGroup ↥H ↥Z M := IsGaloisGroup.subgroup (M ≃ₐ[K] M) K M H

  haveI : IsScalarTower C ↥Z M := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  haveI : IsScalarTower C K ↥Z := IsScalarTower.of_algebraMap_eq (fun c => Subtype.ext (by
    show algebraMap C M c = algebraMap K M (algebraMap C K c)
    exact IsScalarTower.algebraMap_apply C K M c))
  have hinjCZ : Function.Injective (algebraMap C ↥Z) := by
    intro a b h; apply hinjCM
    rw [IsScalarTower.algebraMap_apply C ↥Z M, IsScalarTower.algebraMap_apply C ↥Z M, h]

  haveI : IsIntegralClosure ↥(integralClosure C ↥Z) C ↥Z := inferInstance
  haveI : Module.Finite C ↥(integralClosure C ↥Z) := IsIntegralClosure.finite C K ↥Z ↥(integralClosure C ↥Z)
  haveI : IsDedekindDomain ↥(integralClosure C ↥Z) := IsIntegralClosure.isDedekindDomain C K ↥Z ↥(integralClosure C ↥Z)
  haveI : IsFractionRing ↥(integralClosure C ↥Z) ↥Z :=
    IsIntegralClosure.isFractionRing_of_finite_extension C K ↥Z ↥(integralClosure C ↥Z)
  have hinjCZ' : Function.Injective (algebraMap C ↥(integralClosure C ↥Z)) := by
    intro a b h; apply hinjCZ
    rw [IsScalarTower.algebraMap_apply C ↥(integralClosure C ↥Z) ↥Z,
      IsScalarTower.algebraMap_apply C ↥(integralClosure C ↥Z) ↥Z, h]

  let f : ↥(integralClosure C ↥Z) →+* ↥(integralClosure C M) :=
    { toFun := fun b => ⟨algebraMap ↥Z M (b : ↥Z),
        (mem_integralClosure_iff C M).mpr ((mem_integralClosure_iff C ↥Z).mp b.2).algebraMap⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hf : ∀ b : ↥(integralClosure C ↥Z), ((f b : ↥(integralClosure C M)) : M) = algebraMap ↥Z M (b : ↥Z) :=
    fun _ => rfl
  have hfinj : Function.Injective f := by
    intro a b hab
    have := congrArg (fun x : ↥(integralClosure C M) => (x : M)) hab
    simp only [hf] at this
    exact Subtype.ext ((algebraMap ↥Z M).injective this)
  letI : Algebra ↥(integralClosure C ↥Z) ↥(integralClosure C M) := f.toAlgebra
  haveI : IsScalarTower C ↥(integralClosure C ↥Z) ↥(integralClosure C M) :=
    IsScalarTower.of_algebraMap_eq (fun c => Subtype.ext (by
      show algebraMap C M c = algebraMap ↥Z M (algebraMap C ↥Z c : ↥Z)
      rw [IsScalarTower.algebraMap_apply C ↥Z M]))
  haveI : IsScalarTower ↥(integralClosure C ↥Z) ↥Z M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower ↥(integralClosure C ↥Z) ↥(integralClosure C M) M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.Finite ↥(integralClosure C ↥Z) ↥(integralClosure C M) :=
    Module.Finite.of_restrictScalars_finite C ↥(integralClosure C ↥Z) ↥(integralClosure C M)
  haveI : Module.IsTorsionFree ↥(integralClosure C ↥Z) ↥(integralClosure C M) :=
    ValuationDivisionMembership.isTorsionFree_of_injective hfinj
  haveI : Algebra.IsIntegral ↥(integralClosure C ↥Z) ↥(integralClosure C M) :=
    Algebra.IsIntegral.tower_top (R := C)
  haveI : SMulDistribClass ↥H ↥(integralClosure C M) M := ⟨fun h b m => by
    show ((h : M ≃ₐ[K] M) • ((b : M) * m)) = ((((h : M ≃ₐ[K] M) • b : ↥(integralClosure C M)) : M) * ((h : M ≃ₐ[K] M) • m))
    rw [smul_mul', hsmulB]; rfl⟩
  haveI : IsGaloisGroup ↥H ↥(integralClosure C ↥Z) ↥(integralClosure C M) :=
    IsGaloisGroup.of_isFractionRing ↥H ↥(integralClosure C ↥Z) ↥(integralClosure C M) ↥Z M

  have hm0 : IsLocalRing.maximalIdeal C ≠ ⊥ := IsDiscreteValuationRing.not_a_field C
  have hef := Ideal.ramificationIdx_under_eq_one_and_inertiaDeg_under_eq_one_of_isGaloisGroup_stabilizer
    (A := C) (B := ↥(integralClosure C ↥Z)) (C := ↥(integralClosure C M)) (M ≃ₐ[K] M)
    (IsLocalRing.maximalIdeal C) hm0 P

  set VZ : ValuationSubring ↥Z := V.comap (algebraMap ↥Z M) with hVZ
  have hnuZ : ∀ x : ↥Z, x ∈ VZ.nonunits ↔ algebraMap ↥Z M x ∈ V.nonunits := by
    intro x
    rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, hVZ, ValuationSubring.mem_comap,
      map_inv₀, map_eq_zero_iff _ (algebraMap ↥Z M).injective]
  have hCVZ : ∀ c : C, algebraMap C ↥Z c ∈ VZ := by
    intro c; rw [hVZ, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply C ↥Z M]; exact hCV c
  have hCVmaxZ : ∀ c : C, algebraMap C ↥Z c ∈ VZ.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C := by
    intro c; rw [hnuZ, ← IsScalarTower.algebraMap_apply C ↥Z M]; exact hCVmax c
  haveI : Algebra.IsSeparable K ↥Z := Algebra.isSeparable_tower_bot_of_isSeparable K ↥Z M
  obtain ⟨hBZV, PZ, hPZmax, hPZover, hPZmem, hVZloc⟩ :=
    ValuationSubring.integralClosure_le_and_exists_ideal_mem_iff_mem_nonunits_and_mem_iff_exists_of_isDiscreteValuationRing
      K VZ hCVZ hCVmaxZ
  haveI := hPZmax
  haveI := hPZover

  have hPZeq : P.under ↥(integralClosure C ↥Z) = PZ := by
    ext b
    rw [Ideal.under_def, Ideal.mem_comap, hPZmem, hnuZ, hPmem]
    rfl
  have he1 : Ideal.ramificationIdx' (IsLocalRing.maximalIdeal C) PZ = 1 := by rw [← hPZeq]; exact hef.1

  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible C
  have hp : IsLocalRing.maximalIdeal C = Ideal.span {π} := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hPZ0 : PZ ≠ ⊥ := by
    intro h0
    apply hm0
    rw [hPZover.over, h0]
    exact Ideal.comap_bot_of_injective _ hinjCZ'
  have hpq : Ideal.map (algebraMap C ↥(integralClosure C ↥Z)) (IsLocalRing.maximalIdeal C) ≤ PZ :=
    Ideal.map_le_iff_le_comap.mpr (le_of_eq hPZover.over)
  have hz' : (⟨z, hzZ⟩ : ↥Z) ≠ 0 := fun h => hz (congrArg Subtype.val h)
  obtain ⟨n, b, s, hb, hs, heq⟩ := IsDedekindDomain.exists_zpow_mul_div_of_ramificationIdx_eq_one
    π (IsLocalRing.maximalIdeal C) hp PZ hPZ0 hpq he1 ↥Z ⟨z, hzZ⟩ hz'

  set S : M := algebraMap ↥Z M (algebraMap ↥(integralClosure C ↥Z) ↥Z s) with hS
  set Bb : M := algebraMap ↥Z M (algebraMap ↥(integralClosure C ↥Z) ↥Z b) with hBb
  set ϖ : M := algebraMap C M π with hϖ
  have heqM : z * S = ϖ ^ n * Bb := by
    have := congrArg (algebraMap ↥Z M) heq
    rw [map_mul, map_mul, map_zpow₀, ← IsScalarTower.algebraMap_apply C ↥Z M] at this
    exact this
  have hSV : S ∈ V := hBZV s
  have hBbV : Bb ∈ V := hBZV b
  have hSnu : S ∉ V.nonunits := fun h => hs ((hPZmem s).mpr ((hnuZ _).mpr h))
  have hBbnu : Bb ∉ V.nonunits := fun h => hb ((hPZmem b).mpr ((hnuZ _).mpr h))
  have hS0 : S ≠ 0 := ValuationDivisionMembership.ne_zero_of_not_mem_nonunits V hSnu
  have hBb0 : Bb ≠ 0 := ValuationDivisionMembership.ne_zero_of_not_mem_nonunits V hBbnu
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hϖ0 : ϖ ≠ 0 := fun h => hπ0 (hinjCM (by rw [← hϖ, h, map_zero]))
  have hϖn : ϖ ^ n ≠ 0 := zpow_ne_zero n hϖ0
  refine ⟨algebraMap C K π ^ n, zpow_ne_zero n (fun h => hπ0 (hinjCK (by rw [h, map_zero]))), ?_, ?_⟩
  · have hc : algebraMap K M (algebraMap C K π ^ n) = ϖ ^ n := by
      rw [map_zpow₀, ← IsScalarTower.algebraMap_apply C K M]
    rw [hc]
    have hz1 : z = ϖ ^ n * Bb * S⁻¹ := by rw [eq_mul_inv_iff_mul_eq₀ hS0]; exact heqM
    have e1 : z * (ϖ ^ n)⁻¹ = Bb * S⁻¹ := by
      rw [hz1]
      calc ϖ ^ n * Bb * S⁻¹ * (ϖ ^ n)⁻¹ = (ϖ ^ n * (ϖ ^ n)⁻¹) * (Bb * S⁻¹) := by ring
        _ = Bb * S⁻¹ := by rw [mul_inv_cancel₀ hϖn, one_mul]
    rw [e1]
    exact mul_mem hBbV (ValuationDivisionMembership.inv_mem_of_not_mem_nonunits V hSnu)
  · have hc : algebraMap K M (algebraMap C K π ^ n) = ϖ ^ n := by
      rw [map_zpow₀, ← IsScalarTower.algebraMap_apply C K M]
    rw [hc]
    have hz1 : z = ϖ ^ n * Bb * S⁻¹ := by rw [eq_mul_inv_iff_mul_eq₀ hS0]; exact heqM
    have e2 : ϖ ^ n * z⁻¹ = S * Bb⁻¹ := by
      rw [hz1, mul_inv, mul_inv, inv_inv]
      calc ϖ ^ n * ((ϖ ^ n)⁻¹ * Bb⁻¹ * S) = (ϖ ^ n * (ϖ ^ n)⁻¹) * (S * Bb⁻¹) := by ring
        _ = S * Bb⁻¹ := by rw [mul_inv_cancel₀ hϖn, one_mul]
    rw [e2]
    exact mul_mem hSV (ValuationDivisionMembership.inv_mem_of_not_mem_nonunits V hBbnu)
end S_ValuationSubring_exists_ne_zero_and_div_mem_of_forall_smul_eq_imp_apply_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

open scoped Pointwise

theorem ValuationSubring.exists_ne_zero_and_div_mem_of_forall_smul_eq_imp_apply_eq
    {C : Type u} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    (K : Type u) [Field K] [Algebra C K] [IsFractionRing C K]
    {M : Type u} [Field M] [Algebra K M] [Algebra C M] [IsScalarTower C K M]
    [FiniteDimensional K M] [IsGalois K M]
    (V : ValuationSubring M) (hCV : ∀ c : C, algebraMap C M c ∈ V)
    (hCVmax : ∀ c : C, algebraMap C M c ∈ V.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C)
    (z : M) (hz : z ≠ 0)
    (hfix : ∀ σ : M ≃ₐ[K] M, σ • V = V → σ z = z) :
    ∃ c : K, c ≠ 0 ∧ z * (algebraMap K M c)⁻¹ ∈ V ∧ algebraMap K M c * z⁻¹ ∈ V := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_exists_ne_zero_and_div_mem_of_forall_smul_eq_imp_apply_eq.solution
end
section
namespace FermatProofs.S_ValuationSubring_isDiscreteValuationRing_comap_of_forall_exists_div_mem_units

set_option autoImplicit false

universe u

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem solution
    {L : Type u} [Field L] {Ω : Type u} [Field Ω] [Algebra L Ω]
    (A : ValuationSubring Ω)
    (hdvr : IsDiscreteValuationRing ↥(A.comap (algebraMap L Ω)))
    (M : IntermediateField L Ω)
    (hval : ∀ x : Ω, x ∈ M → x ≠ 0 →
      ∃ c : L, c ≠ 0 ∧ x * (algebraMap L Ω c)⁻¹ ∈ A ∧ algebraMap L Ω c * x⁻¹ ∈ A) :
    IsDiscreteValuationRing ↥(A.comap (algebraMap ↥M Ω)) := by
  classical
  set OL : ValuationSubring L := A.comap (algebraMap L Ω) with hOL
  set O : ValuationSubring ↥M := A.comap (algebraMap ↥M Ω) with hO
  haveI := hdvr
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible ↥OL
  have hmemO : ∀ y : ↥M, y ∈ O ↔ (y : Ω) ∈ A := fun y => by rw [hO, ValuationSubring.mem_comap]; rfl
  have hmemOL : ∀ c : L, c ∈ OL ↔ algebraMap L Ω c ∈ A := fun c => by rw [hOL, ValuationSubring.mem_comap]
  have hcoeO : ∀ z : ↥O, (((z : ↥M) : Ω)) ∈ A := fun z => (hmemO _).mp z.2

  have unitO : ∀ (y : ↥M) (hy : y ∈ O), (y : Ω) ≠ 0 → ((y : Ω))⁻¹ ∈ A → IsUnit (⟨y, hy⟩ : ↥O) := by
    intro y hy hy0 hyinv
    have hyinvM : ((y⁻¹ : ↥M) : Ω) = ((y : Ω))⁻¹ := by push_cast; rfl
    refine isUnit_iff_exists_inv.mpr ⟨⟨y⁻¹, (hmemO _).mpr (by rw [hyinvM]; exact hyinv)⟩, ?_⟩
    apply Subtype.ext
    show y * y⁻¹ = 1
    exact mul_inv_cancel₀ (fun h => hy0 (by rw [h]; rfl))

  have hπA : algebraMap L Ω (π : L) ∈ A := (hmemOL _).mp π.2
  have hπ0 : (π : L) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hπΩ0 : algebraMap L Ω (π : L) ≠ 0 := (map_ne_zero _).mpr hπ0
  let pM : ↥M := algebraMap L ↥M (π : L)
  have hpM : (pM : Ω) = algebraMap L Ω (π : L) := (IsScalarTower.algebraMap_apply L ↥M Ω _).symm
  have hpMO : pM ∈ O := (hmemO _).mpr (by rw [hpM]; exact hπA)
  let p : ↥O := ⟨pM, hpMO⟩
  have hp0 : p ≠ 0 := by
    intro h
    have h1 : pM = 0 := congrArg Subtype.val h
    apply hπΩ0
    rw [← hpM, h1]
    simp

  have hfac : ∀ x : ↥O, x ≠ 0 → ∃ n : ℕ, Associated (p ^ n) x := by
    intro x hx0
    have hxΩ0 : ((x : ↥M) : Ω) ≠ 0 := by
      intro h; apply hx0; apply Subtype.ext
      show (x : ↥M) = 0
      exact_mod_cast h
    have hxA : ((x : ↥M) : Ω) ∈ A := hcoeO x
    obtain ⟨c, hc0, hxc, hcx⟩ := hval _ (x : ↥M).2 hxΩ0
    have hcΩ0 : algebraMap L Ω c ≠ 0 := (map_ne_zero _).mpr hc0
    have hcA : algebraMap L Ω c ∈ A := by
      have : algebraMap L Ω c = (algebraMap L Ω c * (((x : ↥M) : Ω))⁻¹) * ((x : ↥M) : Ω) := by
        field_simp
      rw [this]; exact A.mul_mem _ _ hcx hxA
    let cL : ↥OL := ⟨c, (hmemOL c).mpr hcA⟩
    have hcL0 : cL ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
    obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.associated_pow_irreducible hcL0 hπ

    have hwΩ : algebraMap L Ω c * algebraMap L Ω ((w : ↥OL) : L) = algebraMap L Ω (π : L) ^ n := by
      rw [← map_mul, ← map_pow]; congr 1
      have := congrArg (fun z : ↥OL => (z : L)) hw
      simpa using this
    set wΩ : Ω := algebraMap L Ω ((w : ↥OL) : L) with hwΩdef
    set wΩ' : Ω := algebraMap L Ω ((↑(w⁻¹) : ↥OL) : L) with hwΩ'def
    have hwA : wΩ ∈ A := (hmemOL _).mp (w : ↥OL).2
    have hw'A : wΩ' ∈ A := (hmemOL _).mp (↑(w⁻¹) : ↥OL).2
    have hww' : wΩ * wΩ' = 1 := by
      rw [hwΩdef, hwΩ'def, ← map_mul]
      have h : ((w : ↥OL) : L) * ((↑(w⁻¹) : ↥OL) : L) = 1 := by
        have h0 := w.mul_inv
        exact_mod_cast congrArg (fun z : ↥OL => (z : L)) h0
      rw [h, map_one]
    have hwΩ0 : wΩ ≠ 0 := fun h => by rw [h, zero_mul] at hww'; exact zero_ne_one hww'
    have hw'inv : wΩ' = wΩ⁻¹ := eq_inv_of_mul_eq_one_right hww'

    set xΩ : Ω := ((x : ↥M) : Ω) with hxΩdef
    set cΩ : Ω := algebraMap L Ω c with hcΩdef
    let vM : ↥M := algebraMap L ↥M ((↑(w⁻¹) : ↥OL) : L) * ((x : ↥M) * (algebraMap L ↥M c)⁻¹)
    have hvM : (vM : Ω) = wΩ' * (xΩ * cΩ⁻¹) := by
      show ((algebraMap L ↥M ((↑(w⁻¹) : ↥OL) : L) * ((x : ↥M) * (algebraMap L ↥M c)⁻¹) : ↥M) : Ω) = _
      rw [hwΩ'def, hxΩdef, hcΩdef]
      push_cast
      rfl
    have hvA : (vM : Ω) ∈ A := by rw [hvM]; exact A.mul_mem _ _ hw'A hxc
    have hv0 : (vM : Ω) ≠ 0 := by
      rw [hvM, hw'inv]; exact mul_ne_zero (inv_ne_zero hwΩ0) (mul_ne_zero hxΩ0 (inv_ne_zero hcΩ0))
    have hvinvA : ((vM : Ω))⁻¹ ∈ A := by
      have : ((vM : Ω))⁻¹ = wΩ * (cΩ * xΩ⁻¹) := by
        rw [hvM, hw'inv]; field_simp
      rw [this]; exact A.mul_mem _ _ hwA hcx
    have hvunit : IsUnit (⟨vM, (hmemO _).mpr hvA⟩ : ↥O) := unitO vM _ hv0 hvinvA
    refine ⟨n, hvunit.unit, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    show (((p ^ n * hvunit.unit : ↥O) : ↥M) : Ω) = xΩ
    have h1 : (((p ^ n * (hvunit.unit : ↥O) : ↥O) : ↥M) : Ω) = (pM : Ω) ^ n * (vM : Ω) := by
      rw [IsUnit.unit_spec]
      push_cast
      rfl
    rw [h1, hpM, ← hwΩ, hvM, hw'inv]
    field_simp

  have hpunit : ¬ IsUnit p := by
    intro hu
    apply hπ.not_isUnit
    obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp hu
    have hqΩ : (pM : Ω) * (((q : ↥O) : ↥M) : Ω) = 1 := by
      have := congrArg (fun z : ↥O => ((z : ↥M) : Ω)) hq
      simpa using this
    have hinvA : (algebraMap L Ω (π : L))⁻¹ ∈ A := by
      rw [← hpM, ← eq_inv_of_mul_eq_one_right hqΩ]
      exact hcoeO q
    refine isUnit_iff_exists_inv.mpr ⟨⟨(π : L)⁻¹, (hmemOL _).mpr (by rw [map_inv₀]; exact hinvA)⟩, ?_⟩
    apply Subtype.ext
    show (π : L) * (π : L)⁻¹ = 1
    exact mul_inv_cancel₀ hπ0
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨p, ⟨hpunit, fun a b hab => ?_⟩, fun {x} hx => hfac x hx⟩
  have ha0 : a ≠ 0 := by intro h; apply hp0; rw [hab, h, zero_mul]
  obtain ⟨i, hi⟩ := hfac a ha0
  rcases i with _ | k
  · left
    rw [pow_zero] at hi
    exact associated_one_iff_isUnit.mp hi.symm
  · right
    obtain ⟨a', ha'⟩ := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hi.dvd
    have h1 : p * 1 = p * (a' * b) := by rw [mul_one, ← mul_assoc, ← ha', ← hab]
    have h2 : a' * b = 1 := (mul_left_cancel₀ hp0 h1).symm
    exact isUnit_iff_exists_inv.mpr ⟨a', by rwa [mul_comm] at h2⟩
end S_ValuationSubring_isDiscreteValuationRing_comap_of_forall_exists_div_mem_units
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ValuationSubring.isDiscreteValuationRing_comap_of_forall_exists_div_mem_units
    {L : Type u} [Field L] {Ω : Type u} [Field Ω] [Algebra L Ω]
    (A : ValuationSubring Ω)
    (hdvr : IsDiscreteValuationRing ↥(A.comap (algebraMap L Ω)))
    (M : IntermediateField L Ω)
    (hval : ∀ x : Ω, x ∈ M → x ≠ 0 →
      ∃ c : L, c ≠ 0 ∧ x * (algebraMap L Ω c)⁻¹ ∈ A ∧ algebraMap L Ω c * x⁻¹ ∈ A) :
    IsDiscreteValuationRing ↥(A.comap (algebraMap ↥M Ω)) := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_isDiscreteValuationRing_comap_of_forall_exists_div_mem_units.solution
end
section
namespace FermatProofs.S_ValuationSubring_isDiscreteValuationRing_comap_of_forall_isSeparable_of_forall_smul_eq

set_option autoImplicit false

open scoped Pointwise

universe u

theorem ImmAux.isUnit_iff {F : Type u} [Field F] (B : ValuationSubring F) (b : F) (hb : b ∈ B) :
    IsUnit (⟨b, hb⟩ : ↥B) ↔ b ≠ 0 ∧ b⁻¹ ∈ B := by
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := hu
    have hmul : (((w⁻¹ : (↥B)ˣ) : ↥B) : F) * b = 1 := by
      have := congrArg (fun t : ↥B => (t : F)) w.inv_mul
      rw [hw] at this; simpa using this
    have hb0 : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
    refine ⟨hb0, ?_⟩
    rw [show b⁻¹ = (((w⁻¹ : (↥B)ˣ) : ↥B) : F) from (eq_inv_of_mul_eq_one_left hmul).symm]
    exact ((w⁻¹ : (↥B)ˣ) : ↥B).2
  · rintro ⟨hb0, hinv⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨b⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hb0)⟩

theorem ImmAux.mem_maximalIdeal_iff {F : Type u} [Field F] (B : ValuationSubring F) (b : F) (hb : b ∈ B) :
    (⟨b, hb⟩ : ↥B) ∈ IsLocalRing.maximalIdeal ↥B ↔ (b ≠ 0 → b⁻¹ ∉ B) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ImmAux.isUnit_iff]
  tauto

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem solution
    {L : Type u} [Field L] {Ω : Type u} [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
    (A : ValuationSubring Ω)
    (hdvr : IsDiscreteValuationRing ↥(A.comap (algebraMap L Ω)))
    (M : IntermediateField L Ω)
    (hsep : ∀ x : Ω, x ∈ M → IsSeparable L x)
    (hfix : ∀ σ : Ω ≃ₐ[L] Ω, σ ∈ A.decompositionSubgroup L → ∀ x : Ω, x ∈ M → σ x = x) :
    IsDiscreteValuationRing ↥(A.comap (algebraMap ↥M Ω)) := by
  classical
  apply ValuationSubring.isDiscreteValuationRing_comap_of_forall_exists_div_mem_units A hdvr M
  intro x hxM hx0

  let S : IntermediateField L Ω := separableClosure L Ω
  haveI : IsGalois L ↥S := separableClosure.isGalois L Ω
  have hxS : x ∈ S := mem_separableClosure_iff.mpr (hsep x hxM)
  let xS : ↥S := ⟨x, hxS⟩
  let N : FiniteGaloisIntermediateField L ↥S := FiniteGaloisIntermediateField.adjoin L ({xS} : Set ↥S)
  have hxN : xS ∈ N.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin L ({xS} : Set ↥S) (Set.mem_singleton xS)

  let NF : Type u := ↥N.toIntermediateField
  letI algNΩ : Algebra NF Ω := ((algebraMap ↥S Ω).comp (algebraMap NF ↥S)).toAlgebra
  haveI : IsScalarTower NF ↥S Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hNΩ : ∀ y : NF, algebraMap NF Ω y = ((y : ↥S) : Ω) := fun _ => rfl
  have hLN : ∀ c : L, algebraMap NF Ω (algebraMap L NF c) = algebraMap L Ω c := by
    intro c
    show algebraMap ↥S Ω (algebraMap NF ↥S (algebraMap L NF c)) = algebraMap L Ω c
    rw [← IsScalarTower.algebraMap_apply L NF ↥S, ← IsScalarTower.algebraMap_apply L ↥S Ω]

  let C : Type u := ↥(A.comap (algebraMap L Ω))
  letI algCN : Algebra C NF := ((algebraMap L NF).comp (algebraMap C L)).toAlgebra
  haveI : IsScalarTower C L NF := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hCN : ∀ c : C, algebraMap NF Ω (algebraMap C NF c) = algebraMap L Ω (c : L) := by
    intro c
    exact hLN (c : L)
  let V : ValuationSubring NF := A.comap (algebraMap NF Ω)
  let z : NF := ⟨xS, hxN⟩
  have hzΩ : algebraMap NF Ω z = x := rfl
  have hz : z ≠ 0 := fun h => hx0 (by rw [← hzΩ, h, map_zero])

  have hCV : ∀ c : C, algebraMap C NF c ∈ V := fun c => by
    show algebraMap NF Ω (algebraMap C NF c) ∈ A
    rw [hCN]; exact c.2
  have hCVmax : ∀ c : C, algebraMap C NF c ∈ V.nonunits ↔ c ∈ IsLocalRing.maximalIdeal C := by
    intro c
    have hcoe : algebraMap C NF c = ((⟨algebraMap C NF c, hCV c⟩ : ↥V) : NF) := rfl
    rw [hcoe, ValuationSubring.coe_mem_nonunits_iff, ImmAux.mem_maximalIdeal_iff,
      show c = ⟨(c : L), c.2⟩ from rfl, ImmAux.mem_maximalIdeal_iff (A.comap (algebraMap L Ω)) (c : L) c.2]
    have h0 : algebraMap C NF c ≠ 0 ↔ (c : L) ≠ 0 := by
      rw [show algebraMap C NF c = algebraMap L NF (c : L) from rfl, map_ne_zero_iff _ (algebraMap L NF).injective]
    have hinv : (algebraMap C NF c)⁻¹ ∈ V ↔ (c : L)⁻¹ ∈ A.comap (algebraMap L Ω) := by
      show algebraMap NF Ω (algebraMap C NF c)⁻¹ ∈ A ↔ algebraMap L Ω (c : L)⁻¹ ∈ A
      rw [map_inv₀, map_inv₀, hCN]
    rw [h0, hinv]
  have hfixN : ∀ σ : NF ≃ₐ[L] NF, σ • V = V → σ z = z := by
    intro σ hσV

    let AS : ValuationSubring ↥S := A.comap (algebraMap ↥S Ω)
    have hVAS : AS.comap (algebraMap NF ↥S) = V := by
      ext y; rfl
    obtain ⟨σ₁, hσ₁D, hσ₁res⟩ :=
      ValuationSubring.exists_mem_decompositionSubgroup_restrictNormal_eq (K := L) N.toIntermediateField AS σ
        (by rw [hVAS]; exact hσV)
    have hσ₁AS : σ₁ • AS = AS := MulAction.mem_stabilizer_iff.mp hσ₁D

    let σt : Ω ≃ₐ[L] Ω := σ₁.liftNormal Ω
    have hσt : ∀ s : ↥S, σt (s : Ω) = ((σ₁ s : ↥S) : Ω) := fun s => AlgEquiv.liftNormal_commutes σ₁ Ω s

    have hσtA : σt • A = A := by
      haveI : IsPurelyInseparable ↥S Ω := separableClosure.isPurelyInseparable L Ω
      let q := ringExpChar ↥S
      haveI hExp : ExpChar ↥S q := ringExpChar.expChar ↥S
      have hq : 0 < q := expChar_pos ↥S q
      have hpow : ∀ (w : Ω) (n : ℕ), (w ^ q ^ n ∈ A ↔ w ∈ A) := by
        intro w n
        rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_pow]
        exact pow_le_one_iff (pow_ne_zero n hq.ne')
      have hpow' : ∀ (w : Ω) (n : ℕ), (w ^ q ^ n ∈ σt • A ↔ w ∈ σt • A) := by
        intro w n
        rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
          smul_pow', hpow]
      ext w
      obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem ↥S q w
      rw [← hpow' w n, ← hpow w n, ← hy]
      show (y : Ω) ∈ σt • A ↔ (y : Ω) ∈ A
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      have hinv : σt⁻¹ • (y : Ω) = ((σ₁.symm y : ↥S) : Ω) := by
        apply σt.injective
        rw [AlgEquiv.smul_def, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, hσt, AlgEquiv.apply_symm_apply]
      rw [hinv]
      show σ₁.symm y ∈ AS ↔ y ∈ AS
      constructor
      · intro h
        have h2 : σ₁ (σ₁.symm y) ∈ σ₁ • AS := ValuationSubring.smul_mem_pointwise_smul _ _ AS h
        rw [AlgEquiv.apply_symm_apply, hσ₁AS] at h2
        exact h2
      · intro h
        have h1 : y ∈ σ₁ • AS := by rw [hσ₁AS]; exact h
        rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.aut_inv] at h1
        exact h1

    have hσtx : σt x = x := hfix σt (MulAction.mem_stabilizer_iff.mpr hσtA) x hxM
    apply Subtype.ext; apply Subtype.ext
    show (((σ z : NF) : ↥S) : Ω) = x
    have e1 : ((σ z : NF) : ↥S) = σ₁ (z : ↥S) := by
      have := AlgEquiv.restrictNormal_commutes σ₁ NF z
      rw [hσ₁res] at this
      exact this
    rw [e1, ← hσt]
    exact hσtx
  obtain ⟨c, hc0, h1, h2⟩ :=
    ValuationSubring.exists_ne_zero_and_div_mem_of_forall_smul_eq_imp_apply_eq L V hCV hCVmax z hz hfixN
  refine ⟨c, hc0, ?_, ?_⟩
  · have : algebraMap NF Ω (z * (algebraMap L NF c)⁻¹) ∈ A := h1
    rwa [map_mul, map_inv₀, hzΩ, hLN] at this
  · have : algebraMap NF Ω (algebraMap L NF c * z⁻¹) ∈ A := h2
    rwa [map_mul, map_inv₀, hzΩ, hLN] at this
end S_ValuationSubring_isDiscreteValuationRing_comap_of_forall_isSeparable_of_forall_smul_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ValuationSubring.isDiscreteValuationRing_comap_of_forall_isSeparable_of_forall_smul_eq
    {L : Type u} [Field L] {Ω : Type u} [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
    (A : ValuationSubring Ω)
    (hdvr : IsDiscreteValuationRing ↥(A.comap (algebraMap L Ω)))
    (M : IntermediateField L Ω)
    (hsep : ∀ x : Ω, x ∈ M → IsSeparable L x)
    (hfix : ∀ σ : Ω ≃ₐ[L] Ω, σ ∈ A.decompositionSubgroup L → ∀ x : Ω, x ∈ M → σ x = x) :
    IsDiscreteValuationRing ↥(A.comap (algebraMap ↥M Ω)) := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_isDiscreteValuationRing_comap_of_forall_isSeparable_of_forall_smul_eq.solution
end
section
namespace FermatProofs.S_ValuationSubring_mem_decompositionSubgroup_of_forall_apply_eq_of_mem_inf_fixedField

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Pointwise

namespace DecompositionSubgroupClosed
namespace ClosedDecompositionSubgroup

theorem isClosed_decompositionSubgroup {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (P : ValuationSubring L) :
    IsClosed ((P.decompositionSubgroup K : Subgroup (L ≃ₐ[K] L)) : Set (L ≃ₐ[K] L)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  have hne : σ • P ≠ P := fun h => hσ (MulAction.mem_stabilizer_iff.mpr h)
  obtain ⟨x, hx⟩ : ∃ x : L, ¬ (x ∈ σ • P ↔ x ∈ P) := by
    by_contra hall
    push Not at hall
    exact hne (SetLike.ext hall)
  refine ⟨σ • (MulAction.stabilizer (L ≃ₐ[K] L) (σ⁻¹ • x) : Set (L ≃ₐ[K] L)), ?_, ?_, ?_⟩
  · intro ρ hρ hρD
    obtain ⟨s, hs, rfl⟩ := Set.mem_smul_set.mp hρ
    have hsx : s • (σ⁻¹ • x) = σ⁻¹ • x := MulAction.mem_stabilizer_iff.mp hs
    have hD : (σ • s) • P = P := MulAction.mem_stabilizer_iff.mp hρD
    apply hx
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    conv_rhs => rw [← hD, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    rw [smul_eq_mul, mul_inv_rev, mul_smul]
    have hs' : s⁻¹ • (σ⁻¹ • x) = σ⁻¹ • x := by rw [inv_smul_eq_iff, hsx]
    rw [hs']
  · exact (stabilizer_isOpen_of_isIntegral (K := K) (σ⁻¹ • x)).smul σ
  · exact Set.mem_smul_set.mpr ⟨1, MulAction.mem_stabilizer_iff.mpr (one_smul _ _), by simp⟩

end DecompositionSubgroupClosed.ClosedDecompositionSubgroup

theorem solution
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (P : ValuationSubring L) (τ : L ≃ₐ[K] L)
    (h : ∀ x : L, x ∈ P → x ∈ IntermediateField.fixedField (P.decompositionSubgroup K) → τ x = x) :
    τ ∈ P.decompositionSubgroup K := by
  have hfix : τ ∈ (IntermediateField.fixedField (P.decompositionSubgroup K)).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    rcases ValuationSubring.mem_or_inv_mem P z with hzP | hzP
    · exact h z hzP hz
    · have h1 : τ z⁻¹ = z⁻¹ := h z⁻¹ hzP ((IntermediateField.fixedField (P.decompositionSubgroup K)).inv_mem hz)
      rw [map_inv₀] at h1
      exact inv_injective h1
  have key := InfiniteGalois.fixingSubgroup_fixedField (k := K) (K := L)
    ⟨P.decompositionSubgroup K, DecompositionSubgroupClosed.ClosedDecompositionSubgroup.isClosed_decompositionSubgroup P⟩
  rw [key] at hfix
  exact hfix
end S_ValuationSubring_mem_decompositionSubgroup_of_forall_apply_eq_of_mem_inf_fixedField
end FermatProofs
end
section

set_option autoImplicit false

theorem ValuationSubring.mem_decompositionSubgroup_of_forall_apply_eq_of_mem_inf_fixedField
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (P : ValuationSubring L) (τ : L ≃ₐ[K] L)
    (h : ∀ x : L, x ∈ P → x ∈ IntermediateField.fixedField (P.decompositionSubgroup K) → τ x = x) :
    τ ∈ P.decompositionSubgroup K := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_mem_decompositionSubgroup_of_forall_apply_eq_of_mem_inf_fixedField.solution
end
section
namespace FermatProofs.S_ValuationSubring_mem_decompositionSubgroup_of_forall_mem_fixedField_inf_separableClosure_imp_eq

set_option autoImplicit false

open scoped Pointwise

universe u

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem solution
    {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (A : ValuationSubring Ω) (K' : IntermediateField K Ω)
    (τ : Ω ≃ₐ[K] Ω)
    (hτ : ∀ x : Ω,
      x ∈ IntermediateField.fixedField (A.decompositionSubgroup K ⊓ K'.fixingSubgroup) ⊓
        (separableClosure ↥K' Ω).restrictScalars K →
      τ x = x) :
    τ ∈ A.decompositionSubgroup K := by
  classical
  set H : Subgroup (Ω ≃ₐ[K] Ω) := A.decompositionSubgroup K ⊓ K'.fixingSubgroup with hH

  have hmemH : ∀ σ : Ω ≃ₐ[K] Ω, σ ∈ H ↔ σ • A = A ∧ ∀ x : Ω, x ∈ K' → σ x = x := by
    intro σ
    rw [hH, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, IntermediateField.mem_fixingSubgroup_iff]
  have hτK' : ∀ x : Ω, x ∈ K' → τ x = x := by
    intro x hx
    apply hτ
    rw [IntermediateField.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      exact ((hmemH σ).mp hσ).2 x hx
    · rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff]
      exact isSeparable_algebraMap (⟨x, hx⟩ : ↥K')

  haveI hAlgK' : IsAlgClosure ↥K' Ω :=
    { isAlgClosed := IsAlgClosure.isAlgClosed K, isAlgebraic := Algebra.IsAlgebraic.tower_top (K := K) ↥K' }

  have lift : ∀ σ : Ω ≃ₐ[K] Ω, (∀ x : Ω, x ∈ K' → σ x = x) → ∃ σ' : Ω ≃ₐ[↥K'] Ω, ∀ x : Ω, σ' x = σ x := by
    intro σ hσ
    exact ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun y => hσ y y.2), fun _ => rfl⟩
  let E : IntermediateField ↥K' Ω := separableClosure ↥K' Ω
  let P : ValuationSubring ↥E := A.comap (algebraMap ↥E Ω)

  have hresP : ∀ σ' : Ω ≃ₐ[↥K'] Ω, (σ'.restrictScalars K) • A = A → σ'.restrictNormal E ∈ P.decompositionSubgroup ↥K' := by
    intro σ' hσA
    rw [MulAction.mem_stabilizer_iff]
    ext y
    rw [ValuationSubring.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨s, hs, rfl⟩
      show ((σ'.restrictNormal E s : ↥E) : Ω) ∈ A
      rw [AlgEquiv.restrictNormal_apply]
      rw [← hσA]
      exact ValuationSubring.smul_mem_pointwise_smul (σ'.restrictScalars K) _ A hs
    · intro hy
      refine ⟨(σ'.restrictNormal E).symm y, ?_, AlgEquiv.apply_symm_apply _ _⟩
      show (((σ'.restrictNormal E).symm y : ↥E) : Ω) ∈ A
      have h1 : σ' ((((σ'.restrictNormal E).symm y : ↥E) : Ω)) = (y : Ω) := by
        rw [← AlgEquiv.restrictNormal_apply E σ', AlgEquiv.apply_symm_apply]
      have h2 : (y : Ω) ∈ (σ'.restrictScalars K) • A := by rw [hσA]; exact hy
      rw [ValuationSubring.mem_smul_pointwise_iff_exists] at h2
      obtain ⟨s, hs, hsy⟩ := h2
      have : s = (((σ'.restrictNormal E).symm y : ↥E) : Ω) := σ'.injective (hsy.trans h1.symm)
      rw [← this]; exact hs

  obtain ⟨τ', hτ'⟩ := lift τ hτK'
  have hkey : τ'.restrictNormal E ∈ P.decompositionSubgroup ↥K' := by
    apply ValuationSubring.mem_decompositionSubgroup_of_forall_apply_eq_of_mem_inf_fixedField P (τ'.restrictNormal E)
    intro x _ hxfix
    apply Subtype.ext
    rw [AlgEquiv.restrictNormal_apply, hτ']
    apply hτ
    rw [IntermediateField.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      obtain ⟨hσA, hσK'⟩ := (hmemH σ).mp hσ
      obtain ⟨σ', hσ'⟩ := lift σ hσK'
      have hσA' : (σ'.restrictScalars K) • A = A := by
        have : σ'.restrictScalars K = σ := AlgEquiv.ext (fun x => hσ' x)
        rw [this]; exact hσA
      have h1 := (IntermediateField.mem_fixedField_iff _ _).mp hxfix (σ'.restrictNormal E) (hresP σ' hσA')
      have h2 := congrArg (fun z : ↥E => (z : Ω)) h1
      simp only [AlgEquiv.restrictNormal_apply] at h2
      rw [← hσ']; exact h2
    · rw [IntermediateField.mem_restrictScalars]
      exact x.2
  rw [MulAction.mem_stabilizer_iff] at hkey

  rw [MulAction.mem_stabilizer_iff]
  haveI : IsPurelyInseparable ↥E Ω := separableClosure.isPurelyInseparable ↥K' Ω
  let q := ringExpChar ↥E
  haveI hExp : ExpChar ↥E q := ringExpChar.expChar ↥E
  have hq : 0 < q := expChar_pos ↥E q
  have hpow : ∀ (z : Ω) (n : ℕ), (z ^ q ^ n ∈ A ↔ z ∈ A) := by
    intro z n
    rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_pow]
    exact pow_le_one_iff (pow_ne_zero n hq.ne')
  have hpow' : ∀ (z : Ω) (n : ℕ), (z ^ q ^ n ∈ τ • A ↔ z ∈ τ • A) := by
    intro z n
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
      smul_pow', hpow]
  have hinvE : ∀ y : ↥E, τ⁻¹ • (y : Ω) = (((τ'.restrictNormal E).symm y : ↥E) : Ω) := by
    intro y
    apply τ.injective
    have h1 : τ ((((τ'.restrictNormal E).symm y : ↥E) : Ω)) = (y : Ω) := by
      rw [← hτ', ← AlgEquiv.restrictNormal_apply E τ', AlgEquiv.apply_symm_apply]
    rw [h1, AlgEquiv.smul_def, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  have hinvE' : ∀ y : ↥E, (τ'.restrictNormal E)⁻¹ • y = (τ'.restrictNormal E).symm y := fun y => by
    rw [AlgEquiv.smul_def, AlgEquiv.aut_inv]
  ext x
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem ↥E q x
  rw [← hpow' x n, ← hpow x n, ← hy]
  show (y : Ω) ∈ τ • A ↔ (y : Ω) ∈ A
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hinvE]
  constructor
  · intro h
    have h2 : (τ'.restrictNormal E) ((τ'.restrictNormal E).symm y) ∈ (τ'.restrictNormal E) • P :=
      ValuationSubring.smul_mem_pointwise_smul _ _ P h
    rw [AlgEquiv.apply_symm_apply, hkey] at h2
    exact h2
  · intro h
    have h1 : y ∈ (τ'.restrictNormal E) • P := by rw [hkey]; exact h
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hinvE'] at h1
    exact h1
end S_ValuationSubring_mem_decompositionSubgroup_of_forall_mem_fixedField_inf_separableClosure_imp_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ValuationSubring.mem_decompositionSubgroup_of_forall_mem_fixedField_inf_separableClosure_imp_eq
    {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (A : ValuationSubring Ω) (K' : IntermediateField K Ω)
    (τ : Ω ≃ₐ[K] Ω)
    (hτ : ∀ x : Ω,
      x ∈ IntermediateField.fixedField (A.decompositionSubgroup K ⊓ K'.fixingSubgroup) ⊓
        (separableClosure ↥K' Ω).restrictScalars K →
      τ x = x) :
    τ ∈ A.decompositionSubgroup K := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_mem_decompositionSubgroup_of_forall_mem_fixedField_inf_separableClosure_imp_eq.solution
end
section
namespace FermatProofs.S_ValuationSubring_isDiscreteValuationRing_of_algebraMap_mem_of_finite

set_option autoImplicit false

namespace KrullAkizukiDiscreteValuationRing

theorem main {A K L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]
    (O : ValuationSubring L) (hA : ∀ a : A, algebraMap A L a ∈ O) (hO : O ≠ ⊤) :
    IsDiscreteValuationRing O := by

  let B : Subalgebra A L :=
    { carrier := O
      mul_mem' := fun ha hb => O.mul_mem _ _ ha hb
      one_mem' := O.one_mem
      add_mem' := fun ha hb => O.add_mem _ _ ha hb
      zero_mem' := O.zero_mem
      algebraMap_mem' := hA }
  have hB := Subalgebra.isNoetherianRing_and_dimensionLEOne_of_isFractionRing_of_finite (K := K) B
  haveI : IsNoetherianRing B := hB.1

  let e : B ≃+* O :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  haveI : IsNoetherianRing O := isNoetherianRing_of_ringEquiv B e

  have hnf : ¬ IsField O := by
    intro hF
    apply hO
    rw [eq_top_iff]
    intro x _
    by_contra hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx O.zero_mem
    have hxinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have hne : (⟨x⁻¹, hxinv⟩ : O) ≠ 0 := by
      intro h
      apply hx0
      have := congrArg Subtype.val h
      simpa using this
    obtain ⟨y, hy⟩ := hF.mul_inv_cancel hne
    have hy' : x⁻¹ * (y : L) = 1 := by
      have := congrArg Subtype.val hy
      simpa using this
    have hyx : (y : L) = x := by
      have h1 : x * (x⁻¹ * (y : L)) = x := by rw [hy', mul_one]
      rwa [← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at h1
    exact hx (hyx ▸ y.2)
  haveI : IsLocalRing O := inferInstance
  haveI : ValuationRing O := inferInstance
  have htfae := IsDiscreteValuationRing.TFAE O hnf
  exact (htfae.out 1 2).mpr ‹ValuationRing O›

end KrullAkizukiDiscreteValuationRing

theorem solution
    {A K L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]
    (O : ValuationSubring L) (hA : ∀ a : A, algebraMap A L a ∈ O) (hO : O ≠ ⊤) :
    IsDiscreteValuationRing O :=
  KrullAkizukiDiscreteValuationRing.main (K := K) O hA hO
end S_ValuationSubring_isDiscreteValuationRing_of_algebraMap_mem_of_finite
end FermatProofs
end
section

set_option autoImplicit false

theorem ValuationSubring.isDiscreteValuationRing_of_algebraMap_mem_of_finite
    {A K L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]
    (O : ValuationSubring L) (hA : ∀ a : A, algebraMap A L a ∈ O) (hO : O ≠ ⊤) :
    IsDiscreteValuationRing O := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_isDiscreteValuationRing_of_algebraMap_mem_of_finite.solution
end
section
namespace FermatProofs.S_ValuationSubring_exists_intermediateField_le_isDiscreteValuationRing_henselianLocalRing_comap_of_finiteDimensional

set_option autoImplicit false

open scoped Pointwise

universe u

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    {Ω : Type u} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) (hAtop : A ≠ ⊤)
    (K' : IntermediateField K Ω) [FiniteDimensional K ↥K'] :
    ∃ Kh : IntermediateField K Ω, K' ≤ Kh ∧
      (∀ σ : Ω ≃ₐ[K] Ω, σ ∈ A.decompositionSubgroup K → (∀ x : Ω, x ∈ K' → σ x = x) →
        ∀ x : Ω, x ∈ Kh → σ x = x) ∧
      IsDiscreteValuationRing ↥(A.comap (algebraMap ↥Kh Ω)) ∧
      HenselianLocalRing ↥(A.comap (algebraMap ↥Kh Ω)) := by
  classical
  let H : Subgroup (Ω ≃ₐ[K] Ω) := A.decompositionSubgroup K ⊓ K'.fixingSubgroup
  let Kh : IntermediateField K Ω := IntermediateField.fixedField H ⊓ (separableClosure ↥K' Ω).restrictScalars K
  have hKh_mem : ∀ x : Ω, x ∈ Kh ↔ (∀ σ ∈ H, σ x = x) ∧ IsSeparable ↥K' x := by
    intro x
    show x ∈ IntermediateField.fixedField H ⊓ (separableClosure ↥K' Ω).restrictScalars K ↔ _
    rw [IntermediateField.mem_inf, IntermediateField.mem_fixedField_iff, IntermediateField.mem_restrictScalars,
      mem_separableClosure_iff]
  have hK'Kh : K' ≤ Kh := by
    intro x hx
    rw [hKh_mem]
    refine ⟨fun σ hσ => (IntermediateField.mem_fixingSubgroup_iff K' σ).mp hσ.2 x hx, ?_⟩
    exact isSeparable_algebraMap (⟨x, hx⟩ : ↥K')

  haveI hAlgK' : IsAlgClosure ↥K' Ω :=
    { isAlgClosed := IsAlgClosure.isAlgClosed K, isAlgebraic := Algebra.IsAlgebraic.tower_top (K := K) ↥K' }
  haveI hAlgKh : IsAlgClosure ↥Kh Ω :=
    { isAlgClosed := IsAlgClosure.isAlgClosed K, isAlgebraic := Algebra.IsAlgebraic.tower_top (K := K) ↥Kh }

  have hres : ∀ (L : IntermediateField K Ω) (σ : Ω ≃ₐ[↥L] Ω),
      σ ∈ A.decompositionSubgroup ↥L ↔ σ.restrictScalars K ∈ A.decompositionSubgroup K := by
    intro L σ
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
    have : σ.restrictScalars K • A = σ • A := by
      ext x
      rw [ValuationSubring.mem_smul_pointwise_iff_exists, ValuationSubring.mem_smul_pointwise_iff_exists]
      rfl
    rw [this]
  refine ⟨Kh, hK'Kh, ?_, ?_, ?_⟩

  · intro σ hσD hσK' x hx
    exact ((hKh_mem x).mp hx).1 σ ⟨hσD, (IntermediateField.mem_fixingSubgroup_iff K' σ).mpr hσK'⟩

  ·
    letI : Algebra R ↥K' := ((algebraMap K ↥K').comp (algebraMap R K)).toAlgebra
    haveI : IsScalarTower R K ↥K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hAK' : ∀ r : R, algebraMap R ↥K' r ∈ A.comap (algebraMap ↥K' Ω) := by
      intro r
      rw [ValuationSubring.mem_comap]
      show algebraMap ↥K' Ω (algebraMap K ↥K' (algebraMap R K r)) ∈ A
      rw [← IsScalarTower.algebraMap_apply]
      exact hA r
    have htop' : A.comap (algebraMap ↥K' Ω) ≠ ⊤ := by
      intro htop
      apply hAtop
      have hK'A : ∀ y : ↥K', algebraMap ↥K' Ω y ∈ A := fun y => by
        have : y ∈ A.comap (algebraMap ↥K' Ω) := by rw [htop]; exact ValuationSubring.mem_top y
        exact ValuationSubring.mem_comap.mp this
      ext x
      refine ⟨fun _ => ValuationSubring.mem_top x, fun _ => ?_⟩
      have hint : IsIntegral ↥K' x := (Algebra.IsAlgebraic.isAlgebraic (R := ↥K') x).isIntegral
      let φ : ↥K' →+* ↥A := (algebraMap ↥K' Ω).codRestrict A.toSubring hK'A
      have hint' : IsIntegral ↥A x := hint.map_of_comp_eq φ (RingHom.id Ω) (by ext y; rfl)
      obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ↥A) (K := Ω)).mp hint'
      rw [← hy]; exact y.2
    have hdvr' : IsDiscreteValuationRing ↥(A.comap (algebraMap ↥K' Ω)) :=
      ValuationSubring.isDiscreteValuationRing_of_algebraMap_mem_of_finite (A := R) (K := K) (L := ↥K')
        (A.comap (algebraMap ↥K' Ω)) hAK' htop'

    have hsep : ∀ x : Ω, x ∈ IntermediateField.extendScalars hK'Kh → IsSeparable ↥K' x := fun x hx =>
      ((hKh_mem x).mp ((IntermediateField.mem_extendScalars _).mp hx)).2
    have hfix : ∀ σ : Ω ≃ₐ[↥K'] Ω, σ ∈ A.decompositionSubgroup ↥K' →
        ∀ x : Ω, x ∈ IntermediateField.extendScalars hK'Kh → σ x = x := by
      intro σ hσ x hx
      have hσ' : σ.restrictScalars K ∈ H := by
        refine ⟨(hres K' σ).mp hσ, (IntermediateField.mem_fixingSubgroup_iff K' _).mpr (fun y hy => ?_)⟩
        show σ y = y
        exact σ.commutes (⟨y, hy⟩ : ↥K')
      have := ((hKh_mem x).mp ((IntermediateField.mem_extendScalars _).mp hx)).1 _ hσ'
      exact this
    exact ValuationSubring.isDiscreteValuationRing_comap_of_forall_isSeparable_of_forall_smul_eq (L := ↥K') A hdvr'
      (IntermediateField.extendScalars hK'Kh) hsep hfix

  · refine ValuationSubring.henselianLocalRing_comap_of_forall_comap_eq_imp_eq (K := ↥Kh) A hAtop (fun B hB => ?_)
    refine ValuationSubring.eq_of_comap_eq_of_forall_mem_decompositionSubgroup (L := ↥Kh) A (fun σ => ?_) B hB
    rw [hres Kh σ]
    refine ValuationSubring.mem_decompositionSubgroup_of_forall_mem_fixedField_inf_separableClosure_imp_eq A K'
      (σ.restrictScalars K) (fun x hx => ?_)
    show σ x = x
    exact σ.commutes (⟨x, hx⟩ : ↥Kh)
end S_ValuationSubring_exists_intermediateField_le_isDiscreteValuationRing_henselianLocalRing_comap_of_finiteDimensional
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ValuationSubring.exists_intermediateField_le_isDiscreteValuationRing_henselianLocalRing_comap_of_finiteDimensional
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    {Ω : Type u} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) (hAtop : A ≠ ⊤)
    (K' : IntermediateField K Ω) [FiniteDimensional K ↥K'] :
    ∃ Kh : IntermediateField K Ω, K' ≤ Kh ∧
      (∀ σ : Ω ≃ₐ[K] Ω, σ ∈ A.decompositionSubgroup K → (∀ x : Ω, x ∈ K' → σ x = x) →
        ∀ x : Ω, x ∈ Kh → σ x = x) ∧
      IsDiscreteValuationRing ↥(A.comap (algebraMap ↥Kh Ω)) ∧
      HenselianLocalRing ↥(A.comap (algebraMap ↥Kh Ω)) := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_exists_intermediateField_le_isDiscreteValuationRing_henselianLocalRing_comap_of_finiteDimensional.solution
end
