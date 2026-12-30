import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Adjoin.PowerBasis
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.PointRingEvaluation
open Polynomial nonZeroDivisors

abbrev Lc (A D : Type) [CommRing A] [CommRing D] [Algebra A D] : Type :=
  Localization (Algebra.algebraMapSubmonoid D A⁰)

section
variable {A D : Type} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D] [Algebra A D]

theorem lc_le (hinj : Function.Injective (algebraMap A D)) : Algebra.algebraMapSubmonoid D A⁰ ≤ D⁰ := by
  haveI : FaithfulSMul A D := (faithfulSMul_iff_algebraMap_injective A D).2 hinj
  exact algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul D le_rfl

theorem lc_domain (hinj : Function.Injective (algebraMap A D)) : IsDomain (Lc A D) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (Lc A D) (lc_le hinj)

theorem lc_isField (hinj : Function.Injective (algebraMap A D)) [Module.Finite A D] : IsField (Lc A D) := by
  haveI := lc_domain hinj
  haveI : IsArtinianRing (Lc A D) := IsArtinianRing.of_finite (FractionRing A) (Lc A D)
  exact IsArtinianRing.isField_of_isDomain (Lc A D)

theorem gen_smul {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) (hc : c ≠ 0) (x : L)
    (hx : IntermediateField.adjoin K {x} = ⊤) : IntermediateField.adjoin K {algebraMap K L c * x} = ⊤ := by
  rw [eq_top_iff, ← hx, IntermediateField.adjoin_simple_le_iff]
  have h1 : x = algebraMap K L c⁻¹ * (algebraMap K L c * x) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  have h2 : algebraMap K L c⁻¹ * (algebraMap K L c * x) ∈ IntermediateField.adjoin K {algebraMap K L c * x} :=
    IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self K _)
  rwa [← h1] at h2

theorem prim (hinj : Function.Injective (algebraMap A D)) [Module.Finite A D] [CharZero A] :
    ∃ (θ : D) (Φ : A[X]) (s : A), Φ.Monic ∧ Irreducible (Φ.map (algebraMap A (FractionRing A))) ∧
      aeval θ Φ = 0 ∧ s ≠ 0 ∧
      (∀ d : D, ∃ c : ℕ → A, algebraMap A D s * d =
        ∑ i ∈ Finset.range Φ.natDegree, algebraMap A D (c i) * θ ^ i) ∧
      ∀ (M : Type) [Field M] (κ : A →+* M), Function.Injective κ → ∀ r : M, Φ.eval₂ κ r = 0 →
        ∃ ψ : D →+* M, ψ.comp (algebraMap A D) = κ ∧ ψ θ = r := by
  letI : Field (Lc A D) := (lc_isField hinj).toField
  haveI : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (FractionRing A) (Lc A D)
  have hDL : Function.Injective (algebraMap D (Lc A D)) := IsLocalization.injective _ (lc_le hinj)
  have hAK : Function.Injective (algebraMap A (FractionRing A)) := IsFractionRing.injective _ _
  have hAL : Function.Injective (algebraMap A (Lc A D)) := by
    rw [IsScalarTower.algebraMap_eq A D (Lc A D)]; exact hDL.comp hinj
  obtain ⟨⟨d₀, y⟩, hd₀⟩ := IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid D A⁰) α
  dsimp only at hd₀
  obtain ⟨a₀, ha₀, hy⟩ := y.2
  have ha₀0 : a₀ ≠ 0 := nonZeroDivisors.ne_zero ha₀
  have hsc : ∀ a : A, algebraMap (FractionRing A) (Lc A D) (algebraMap A (FractionRing A) a) =
      algebraMap D (Lc A D) (algebraMap A D a) := fun a => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hθ₀α : algebraMap D (Lc A D) d₀ =
      algebraMap (FractionRing A) (Lc A D) (algebraMap A (FractionRing A) a₀) * α := by
    have := IsLocalization.mk'_spec (Lc A D) d₀ y
    rw [hd₀] at this
    rw [← this, hsc, mul_comm, hy]
  set θ₀ := algebraMap D (Lc A D) d₀ with hθ₀
  have hint₀ : IsIntegral (FractionRing A) θ₀ := Algebra.IsIntegral.isIntegral _
  have hgen₀ : IntermediateField.adjoin (FractionRing A) {θ₀} = ⊤ := by
    rw [hθ₀α]
    exact gen_smul _ (fun h => ha₀0 (hAK (by rw [h, map_zero]))) α hα
  obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec A⁰ (minpoly (FractionRing A) θ₀)
  set q := IsLocalization.integerNormalization A⁰ (minpoly (FractionRing A) θ₀) with hqdef
  have hb0 : algebraMap A (FractionRing A) b ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (hAK (by rw [h, map_zero]))
  have hm0 : minpoly (FractionRing A) θ₀ ≠ 0 := minpoly.ne_zero hint₀
  have hsm : b • minpoly (FractionRing A) θ₀ = algebraMap A (FractionRing A) b • minpoly (FractionRing A) θ₀ :=
    (algebraMap_smul (FractionRing A) b _).symm
  have hqmap : q.map (algebraMap A (FractionRing A)) ≠ 0 := by
    rw [hq, hsm]; exact smul_ne_zero hb0 hm0
  have hq0 : q ≠ 0 := fun h => hqmap (by rw [h, Polynomial.map_zero])
  have hdegq : q.natDegree = (minpoly (FractionRing A) θ₀).natDegree := by
    rw [← natDegree_map_eq_of_injective hAK q, hq, hsm, natDegree_smul _ hb0]
  set Φ := q.integralNormalization with hΦ
  have hΦm : Φ.Monic := monic_integralNormalization hq0
  have hΦd : Φ.natDegree = (minpoly (FractionRing A) θ₀).natDegree :=
    natDegree_integralNormalization.trans hdegq
  have hlc : algebraMap A (FractionRing A) q.leadingCoeff ≠ 0 := fun h =>
    leadingCoeff_ne_zero.2 hq0 (hAK (by rw [h, map_zero]))
  set θ : D := algebraMap A D q.leadingCoeff * d₀ with hθ
  have hθ' : algebraMap D (Lc A D) θ =
      algebraMap (FractionRing A) (Lc A D) (algebraMap A (FractionRing A) q.leadingCoeff) * θ₀ := by
    rw [hθ, map_mul, hsc]
  have hroot' : aeval (algebraMap D (Lc A D) θ) Φ = 0 := by
    have h1 : aeval θ₀ q = 0 :=
      IsLocalization.integerNormalization_aeval_eq_zero A⁰ _ (minpoly.aeval (FractionRing A) θ₀)
    have h2 := Polynomial.integralNormalization_aeval_eq_zero h1
      (fun x hx => hAL (by rw [hx, map_zero]))
    rw [hθ', hsc]
    convert h2 using 2
  have hroot : aeval θ Φ = 0 := hDL (by rw [map_zero, ← aeval_algebraMap_apply]; exact hroot')
  have hgen : IntermediateField.adjoin (FractionRing A) {algebraMap D (Lc A D) θ} = ⊤ := by
    rw [hθ']; exact gen_smul _ hlc θ₀ hgen₀
  have hint : IsIntegral (FractionRing A) (algebraMap D (Lc A D) θ) := Algebra.IsIntegral.isIntegral _
  have hf₀ : (minpoly (FractionRing A) θ₀).natDegree = Module.finrank (FractionRing A) (Lc A D) := by
    rw [← IntermediateField.adjoin.finrank hint₀, hgen₀, IntermediateField.finrank_top']
  have hf : (minpoly (FractionRing A) (algebraMap D (Lc A D) θ)).natDegree =
      Module.finrank (FractionRing A) (Lc A D) := by
    rw [← IntermediateField.adjoin.finrank hint, hgen, IntermediateField.finrank_top']
  have hmin : minpoly (FractionRing A) (algebraMap D (Lc A D) θ) = Φ.map (algebraMap A (FractionRing A)) :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hΦm.map _)
      (minpoly.dvd _ _ (by rw [aeval_map_algebraMap]; exact hroot'))
      (by simp only [hΦm.natDegree_map, hΦd, hf₀, hf, le_refl])).symm
  have hadj : Algebra.adjoin (FractionRing A) {algebraMap D (Lc A D) θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hgen,
      IntermediateField.top_toSubalgebra]
  set pb := PowerBasis.ofAdjoinEqTop hint hadj with hpb
  have hdim : pb.dim = Φ.natDegree := by
    rw [hpb, PowerBasis.ofAdjoinEqTop_dim, hmin, hΦm.natDegree_map]
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := D)
  have hrep : ∀ z : Lc A D, ∃ f : (FractionRing A)[X], f.natDegree < Φ.natDegree ∧
      z = aeval (algebraMap D (Lc A D) θ) f := fun z => by
    obtain ⟨f, hf, hz⟩ := pb.exists_eq_aeval z
    exact ⟨f, hdim ▸ hf, hz⟩
  choose Fz hFz hFze using hrep
  obtain ⟨b', hb'⟩ := IsLocalization.exist_integer_multiples A⁰ (S ×ˢ Finset.range Φ.natDegree)
    (fun x : D × ℕ => (Fz (algebraMap D (Lc A D) x.1)).coeff x.2)
  have key : ∀ g ∈ S, ∃ c : ℕ → A, algebraMap A D b' * g =
      ∑ i ∈ Finset.range Φ.natDegree, algebraMap A D (c i) * θ ^ i := by
    intro g hg
    have hc : ∀ i ∈ Finset.range Φ.natDegree, IsLocalization.IsInteger A
        ((b' : A) • (Fz (algebraMap D (Lc A D) g)).coeff i) := fun i hi =>
      hb' (g, i) (Finset.mem_product.2 ⟨hg, hi⟩)
    choose! c hc' using hc
    refine ⟨c, hDL ?_⟩
    rw [map_mul, hFze (algebraMap D (Lc A D) g), aeval_eq_sum_range' (hFz _), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e1 := hc' i hi
    rw [Algebra.smul_def] at e1
    simp only [hθ, map_mul, map_pow, Algebra.smul_def, ← hsc, e1]
    ring
  have hall : ∀ d : D, ∃ c : ℕ → A, algebraMap A D b' * d =
      ∑ i ∈ Finset.range Φ.natDegree, algebraMap A D (c i) * θ ^ i := fun d => by
    have hd : d ∈ Submodule.span A (S : Set D) := hS ▸ Submodule.mem_top
    induction hd using Submodule.span_induction with
    | mem x hx => exact key x hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx
      obtain ⟨c2, h2⟩ := hy
      exact ⟨c1 + c2, by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add, h1, h2]⟩
    | smul a x _ hx =>
      obtain ⟨c1, h1⟩ := hx
      refine ⟨fun i => a * c1 i, ?_⟩
      rw [Algebra.smul_def, mul_left_comm, h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
  refine ⟨θ, Φ, b', hΦm, hmin ▸ minpoly.irreducible hint, hroot, nonZeroDivisors.ne_zero b'.2, hall, ?_⟩
  · intro M _ κ hκ r hr
    letI : Algebra (FractionRing A) M := (IsFractionRing.lift hκ).toAlgebra
    have hcomp : (algebraMap (FractionRing A) M).comp (algebraMap A (FractionRing A)) = κ :=
      RingHom.ext fun a => IsFractionRing.lift_algebraMap hκ a
    have hy : aeval r (minpoly (FractionRing A) pb.gen) = 0 := by
      show aeval r (minpoly (FractionRing A) (algebraMap D (Lc A D) θ)) = 0
      rw [hmin, aeval_def, eval₂_map, hcomp]; exact hr
    refine ⟨(pb.lift r hy : Lc A D →+* M).comp (algebraMap D (Lc A D)), ?_, ?_⟩
    · ext a
      simp only [RingHom.comp_apply]
      rw [← hsc]
      simp only [AlgHom.coe_toRingHom, AlgHom.commutes]
      exact IsFractionRing.lift_algebraMap hκ a
    · show pb.lift r hy pb.gen = r
      exact pb.lift_gen r hy
end
end ArtinGaloisProofs.PointRingEvaluation
