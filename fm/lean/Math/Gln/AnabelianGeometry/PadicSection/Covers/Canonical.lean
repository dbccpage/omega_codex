import Gln.AnabelianGeometry.PadicSection.Covers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Divisors.AdeleMultiplication

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ ProPGrothendieck.MotivicMarkedExtensions.T1 AbsoluteGrothendieck.ClassGroupPTorsion.C KaehlerDifferential
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv LL IsRiemannGenus)
open scoped IntermediateField

namespace Canonical
variable {κ : Type} [Field κ] [IsAlgClosed κ] (C : CurvesPositiveChar.Fn κ)

theorem exists_derivation : ∃ (d : Derivation κ C.F C.F) (x : C.F), d x = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, D κ C.F x ≠ 0 := by
    by_contra! h
    have hspan := span_range_derivation κ C.F
    rw [Submodule.span_eq_bot.2 (Set.forall_mem_range.2 h)] at hspan
    have : Algebra.FormallyUnramified κ C.F :=
      ⟨(Submodule.subsingleton_iff C.F).1 (subsingleton_of_bot_eq_top hspan)⟩
    have := (CurvesPositiveChar.essFiniteType_and_trdeg_eq_one₂ (k := κ) (F := C.F)).1
    have := Algebra.FormallyUnramified.finite_of_free κ C.F
    obtain ⟨t, ht⟩ := exists_transcendental_functionField (k := κ) (F := C.F)
    exact ht (Algebra.IsAlgebraic.isAlgebraic t)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one C.F hx
  exact ⟨LinearMap.compDer φ (D κ C.F), x, hφ⟩

theorem isCurve : IsCurve κ C.F where
  finite := (exists_transcendental_functionField (k := κ) (F := C.F)).imp fun _ ht => ⟨ht, finiteDimensional_adjoin_of_transcendental₅ ht⟩
  const _ ha := (const_of_algebraic ha).imp fun _ => Eq.symm

variable {C} (p : ℕ) [Fact p.Prime] [CharP κ p] {d : Derivation κ C.F C.F} {x : C.F} (hx : d x = 1)
include p hx

theorem D_eq (f : C.F) : D κ C.F f = d f • D κ C.F x := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff C.F]
  intro φ
  rw [map_sub, map_smul, sub_eq_zero]
  exact ((CurvesPositiveChar.hs_holds p κ C d x hx).2.2.2.1 C.F).2 (.id κ C.F) (LinearMap.compDer φ (D κ C.F)) f

def coeff : Ω[C.F⁄κ] ≃ₗ[C.F] C.F :=
  .ofLinearMap d.liftKaehlerDifferential (.toSpanSingleton C.F _ (D κ C.F x)) (by ext; simp [hx])
    (LinearMap.ext_on_range (span_range_derivation κ C.F) fun f => by simpa using (D_eq p hx f).symm)

@[simp] theorem coeff_D (f : C.F) : coeff p hx (D κ C.F f) = d f :=
  d.liftKaehlerDifferential_comp_D f

theorem mem_regular_iff {K : Dv κ C.F} (hK : CurvesPositiveChar.IsDivisorOfDualForm d K) (ω : Ω[C.F⁄κ]) :
    ω ∈ regular κ C.F ↔ coeff p hx ω ∈ LL K := by
  simp only [regular, Submodule.mem_iInf]
  constructor
  · refine fun h => forall_or_left.1 fun V => ?_
    refine Submodule.span_induction (p := fun ω _ => coeff p hx ω = 0 ∨ -K V ≤ ord V (coeff p hx ω))
      ?_ (.inl (map_zero _)) (fun _ _ _ _ ha hb => ?_) (fun c η _ hη => ?_) (h V.1 ⟨V.2.2, V.2.1⟩)
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [map_smul, coeff_D]
      exact CurvesPositiveChar.rk_mul_ge V (.inr ((mem_iff_ord V a).1 ha)) (CurvesPositiveChar.rk_reg hK V hb) (zero_add _).ge
    · rw [map_add]
      exact ord_add_ge V ha hb
    · rw [← algebraMap_smul C.F, map_smul]
      exact CurvesPositiveChar.rk_mul_ge V (.inr (ord_const V c).ge) hη (zero_add _).ge
  · intro h w hw
    let V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ C.F := ⟨w, hw.mem, hw.ne⟩
    obtain ⟨u, hu⟩ := exists_isUnif_thm V
    obtain ⟨hdu, hV⟩ := hK V u hu
    refine Submodule.subset_span ⟨coeff p hx ω * (d u)⁻¹, ?_, u, w.mem_of_valuation_le_one _ hu.2.1.le,
      (coeff p hx).injective (by simp [hdu])⟩
    exact CurvesPositiveChar.rk_mem V (CurvesPositiveChar.rk_mul_ge V (Or.imp_right (· V) h) (.inr (ord_inv V _).ge) (by omega))

theorem genus_eq {g : ℕ} (hg : IsRiemannGenus κ C.F g) : genus κ C.F = g := by
  obtain ⟨⟨t, ht⟩, ⟨K, hK⟩, -⟩ := CurvesPositiveChar.hs_holds p κ C d x hx
  have hdim := CurvesPositiveChar.rk_holds p κ C d x hx g t K hg ht hK 0
  rw [riemannRochDim_zero, deg_zero, sub_zero, riemannRochDim_eq_finrank] at hdim
  have hreg : regular κ C.F = (RiemannRochSubmodule₅ K).comap ((coeff p hx).restrictScalars κ).toLinearMap :=
    Submodule.ext fun ω => (mem_regular_iff p hx hK ω).trans (mem_riemannRochSpace K _).symm
  have := finiteDimensional_riemannRochSpace₂ K
  rw [genus, hreg, (LinearEquiv.ofSubmodule' _ _).rank_eq, ← Module.finrank_eq_rank, Nat.cast_inj]
  omega

end Canonical

theorem coordinateStep : CoordinateStep := by
  intro κ R _ _ _ _ hR
  obtain ⟨t, ht, hfin⟩ := hR.finite
  let e := RatFunc.algEquivOfTranscendental t ht
  let φ := κ⟮t⟯.val.comp e.toAlgHom
  let alg := φ.toRingHom.toAlgebra
  have tower : IsScalarTower κ (RatFunc κ) R := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have fin : FiniteDimensional (RatFunc κ) R :=
    RingHom.Finite.comp (g := algebraMap κ⟮t⟯ R) (f := e.toAlgHom.toRingHom)
      (RingHom.finite_algebraMap.2 hfin) (.of_surjective _ e.surjective)
  exact ⟨alg, fin, tower, Canonical.exists_derivation { F := R }⟩

open Canonical in
theorem canonicalStep : CanonicalStep := by
  intro p _ κ _ _ _ C
  refine ⟨isCurve C, ?_, fun d x hx => ⟨fun h => ?_, D_eq p hx, fun K hK h => ?_⟩⟩
  · obtain ⟨d, x, hx⟩ := exists_derivation C
    obtain ⟨g, hg⟩ := riemann (k := κ) (F := C.F)
    lift g to ℕ using isGenus_nonneg hg
    exact ⟨g, genus_eq p hx hg, hg⟩
  · simpa [hx] using congrArg (coeff p hx) h
  · rw [mem_regular_iff p hx hK, map_smul, coeff_D, hx, smul_eq_mul, mul_one]

end MainClauses.AnabelianReciprocity.PadicSection.Covers
