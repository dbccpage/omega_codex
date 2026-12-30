import Gln.AnabelianGeometry.SectionConjecture.Hurwitz.CanonicalDivisors
import Gln.AnabelianGeometry.PadicSection.Basic.Genus
import Gln.AnabelianGeometry.PadicSection.Covers.Canonical

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open ProPGrothendieck.MotivicMarkedExtensions.T1 AbsoluteGrothendieck.ClassGroupPTorsion.C KaehlerDifferential
open SectionsAndComplements.FunctionField₂ (regular genus LSpace)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif dx)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped IntermediateField

namespace RiemannRoch
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def placeEquiv : SectionsAndComplements.FunctionField₂.Place k F ≃ Place k F where
  toFun w := ⟨w.1, w.2.mem, w.2.ne⟩
  invFun V := ⟨V.1, V.2.2, V.2.1⟩

def divisorEquiv : Dv k F ≃ (SectionsAndComplements.FunctionField₂.Place k F →₀ ℤ) := Finsupp.equivCongrLeft placeEquiv.symm

theorem divisorEquiv_apply (E : Dv k F) (w : SectionsAndComplements.FunctionField₂.Place k F) : divisorEquiv E w = E (placeEquiv w) :=
  rfl

theorem sum_divisorEquiv (E : Dv k F) : (divisorEquiv E).sum (fun _ n => n) = deg E :=
  Finsupp.sum_equivMapDomain _ _ _

variable [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F]

theorem exists_irreducible (V : Place k F) : ∃ u : V.1, IsUnif V u.1 ∧ Irreducible u := by
  obtain ⟨u, hu⟩ := exists_isUnif_thm V
  refine ⟨⟨u, V.1.mem_of_valuation_le_one _ hu.2.1.le⟩, hu,
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ (fun h => hu.1 (congrArg Subtype.val h))
      (le_antisymm (fun a ha => ?_) (Ideal.span_singleton_le_iff_mem _ |>.2
        ((V.1.valuation_lt_one_iff _).2 hu.2.1)))⟩
  obtain ⟨b, hb⟩ := (V.1.valuation_le_iff _ _).1 (hu.2.2 _ ((V.1.valuation_lt_one_iff _).1 ha))
  exact Ideal.mem_span_singleton'.2 ⟨b, Subtype.ext hb⟩

theorem isDiscreteValuationRing (V : Place k F) : IsDiscreteValuationRing V.1 := by
  obtain ⟨u, hu, hirr⟩ := exists_irreducible V
  refine .ofHasUnitMulPowIrreducibleFactorization ⟨u, hirr, fun {a} ha => ?_⟩
  obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_pow₃ V hu (a := a.1) (by simpa using ha) (V.1.valuation_le_one a)
  obtain ⟨b, hb⟩ := (V.1.valuation_eq_iff _ _).1 (hn.trans (map_pow _ _ _).symm)
  exact ⟨n, b, Subtype.ext ((mul_comm _ _).trans hb)⟩

theorem ord_eq (w : SectionsAndComplements.FunctionField₂.Place k F) (f : F) : SectionsAndComplements.FunctionField₂.ord w.1 f = ord (placeEquiv w) f := by
  change SectionsAndComplements.FunctionField₂.ord (placeEquiv w).1 f = _
  generalize placeEquiv w = V
  have := isDiscreteValuationRing V
  rw [SectionsAndComplements.FunctionField₂.ord, dif_pos this]
  obtain rfl | hf := eq_or_ne f 0
  · simp [ord_zero]
  obtain ⟨u, hu, hirr⟩ := exists_irreducible V
  obtain ⟨b, hb⟩ := (V.1.valuation_eq_iff _ _).1 ((ord_spec V hu hf).trans (map_zpow₀ _ _ _).symm)
  let m := IsDiscreteValuationRing.maximalIdeal V.1
  have h₁ : m.valuation F b.1.1 = 1 :=
    (m.valuation_eq_one_iff_notMem (K := F) (r := b.1)).2 fun h => h b.isUnit
  have h₂ : m.valuation F u.1 = .exp (-1) :=
    (m.valuation_of_algebraMap (K := F) u).trans
      (m.intValuation_singleton hirr.ne_zero hirr.maximalIdeal_eq)
  conv_lhs => rw [← hb, map_mul, map_zpow₀, h₁, h₂]
  simp

theorem lSpace_eq (E : Dv k F) : LSpace (divisorEquiv E) = RiemannRochSubmodule₅ E := by
  rw [LSpace, ← Submodule.span_insert_zero]
  refine congrArg _ (Set.ext fun f => or_congr_right (placeEquiv.forall_congr fun w => ?_))
  rw [ord_eq, divisorEquiv_apply]

variable (k F) in
structure Coordinate where
  x : F
  d : Derivation k F F
  coeff : Ω[F⁄k] ≃ₗ[F] F
  K : Dv k F
  d_x : d x = 1
  coeff_D (f : F) : coeff (D k F f) = d f
  isDivisor : CurvesPositiveChar.IsDivisorOfDualForm d K

variable (k F) in
theorem nonempty_coordinate : Nonempty (Coordinate k F) := by
  obtain _ | ⟨p, _, _⟩ := CharP.exists' k
  · obtain ⟨x, hx⟩ := exists_transcendental_functionField (k := k) (F := F)
    have := finiteDimensional_adjoin_of_transcendental₅ hx
    obtain ⟨e, he⟩ := Basic.exists_linearEquiv_kaehlerDifferential hx
    have hx₀ : dx k F x ≠ 0 := fun h => hx (AbsoluteGrothendieck.ResiduesAndForms.C.Res.isAlgebraic_of_dx_eq_zero h)
    refine ⟨x, (dx k F x)⁻¹ • dx k F, e.symm, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dw k (dx k F x), inv_mul_cancel₀ hx₀,
      fun f => (eq_inv_mul_iff_mul_eq₀ hx₀).2 ?_, fun V u hu =>
        ⟨mul_ne_zero (inv_ne_zero hx₀) (AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx_ne_zero_of_uniformiser V hu), ?_⟩⟩
    · have h : e.symm (D k F f) • D k F x = D k F f := by
        rw [← he, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
      simpa [mul_comm] using congrArg (dx k F).liftKaehlerDifferential h
    · rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.form_divisor_apply_eq_formOrder, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ordw_eq_ord_div_dx_uniformizer V hu, ← ord_inv, Derivation.smul_apply, smul_eq_mul,
        inv_mul_eq_div, inv_div]
  · let C : CurvesPositiveChar.Fn k := { F := F }
    obtain ⟨d, x, hx⟩ := Covers.Canonical.exists_derivation C
    obtain ⟨K, hK⟩ := (CurvesPositiveChar.hs_holds p k C d x hx).2.1
    exact ⟨x, d, Covers.Canonical.coeff p hx, K, hx, Covers.Canonical.coeff_D p hx, hK⟩

namespace Coordinate
variable (c : Coordinate k F)

omit [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] in
theorem eq_smul_iff {V : Place k F} {u : F} (hu : IsUnif V u) {ω : Ω[F⁄k]} {a : F} :
    ω = a • D k F u ↔ a = c.coeff ω * (c.d u)⁻¹ := by
  rw [← c.coeff.injective.eq_iff, map_smul, c.coeff_D, eq_mul_inv_iff_mul_eq₀ (c.isDivisor V u hu).1,
    smul_eq_mul, eq_comm]

theorem exists_eq_smul {V : Place k F} {u : F} (hu : IsUnif V u) {ω : Ω[F⁄k]}
    (h : c.coeff ω = 0 ∨ -c.K V ≤ ord V (c.coeff ω)) : ∃ a ∈ V.1, ω = a • D k F u := by
  have := (c.isDivisor V u hu).2
  exact ⟨_, CurvesPositiveChar.rk_mem V (CurvesPositiveChar.rk_mul_ge V h (.inr (ord_inv V (c.d u)).ge) (by omega)),
    (c.eq_smul_iff hu).2 rfl⟩

theorem regular_eq : regular k F = (RiemannRochSubmodule₅ c.K).comap (c.coeff.restrictScalars k).toLinearMap := by
  refine Submodule.ext fun ω => .trans ?_ (mem_riemannRochSpace c.K (c.coeff ω)).symm
  simp only [regular, Submodule.mem_iInf]
  refine ⟨fun h => forall_or_left.1 fun V => ?_, fun h w hw => ?_⟩
  · refine Submodule.span_induction (p := fun ω _ => c.coeff ω = 0 ∨ -c.K V ≤ ord V (c.coeff ω))
      ?_ (.inl (map_zero _)) (fun _ _ _ _ ha hb => ?_) (fun a η _ hη => ?_) (h V.1 ⟨V.2.2, V.2.1⟩)
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [map_smul, c.coeff_D]
      exact CurvesPositiveChar.rk_mul_ge V (.inr ((mem_iff_ord V a).1 ha)) (CurvesPositiveChar.rk_reg c.isDivisor V hb) (zero_add _).ge
    · rw [map_add]
      exact ord_add_ge V ha hb
    · rw [← algebraMap_smul F, map_smul]
      exact CurvesPositiveChar.rk_mul_ge V (.inr (ord_const V a).ge) hη (zero_add _).ge
  · obtain ⟨u, hu, -⟩ := exists_irreducible (placeEquiv ⟨w, hw⟩)
    obtain ⟨a, ha, hω⟩ := c.exists_eq_smul hu (h.imp_right (· _))
    exact Submodule.subset_span ⟨a, ha, u.1, u.2, hω⟩

theorem exists_genus : ∃ g : ℕ, IsRiemannGenus k F g ∧ genus k F = g ∧ deg c.K = 2 * (g : ℤ) - 2 := by
  obtain ⟨g, hg⟩ := riemann (k := k) (F := F)
  lift g to ℕ using isGenus_nonneg hg
  obtain ⟨_, h⟩ := CurvesPositiveChar.rk_res hg c.d_x c.isDivisor
  have h₀ := h.rr hg 0
  have h₁ := h.rr hg c.K
  rw [riemannRochDim_zero, deg_zero, sub_zero, riemannRochDim_eq_finrank] at h₀
  rw [sub_self, riemannRochDim_zero, riemannRochDim_eq_finrank] at h₁
  refine ⟨g, hg, ?_, by omega⟩
  have := finiteDimensional_riemannRochSpace₂ c.K
  rw [genus, c.regular_eq, (LinearEquiv.ofSubmodule' _ _).rank_eq, ← Module.finrank_eq_rank,
    Nat.cast_inj]
  omega

theorem le_ord_derivation (V : Place k F) {f : F} (hf : 2 ≤ ord V f) :
    c.d f = 0 ∨ 1 - c.K V ≤ ord V (c.d f) := by
  obtain ⟨u, hu₀, hu⟩ := exists_ord_eq V 1
  obtain ⟨b, rfl⟩ : ∃ b, f = u * b := ⟨f / u, (mul_div_cancel₀ f hu₀).symm⟩
  obtain rfl | hb := eq_or_ne b 0
  · simp
  rw [ord_mul V hu₀ hb] at hf
  rw [Derivation.leibniz]
  apply ord_add_ge V <;>
    exact CurvesPositiveChar.rk_mul_ge V (.inr le_rfl) (CurvesPositiveChar.rk_reg c.isDivisor V ((mem_iff_ord V _).2 (by omega)))
      (by omega)

end Coordinate
end RiemannRoch

open RiemannRoch

theorem riemannRoch : SectionsAndComplements.FunctionField₂.RiemannRochStatement := by
  intro k F _ _ _ _ hF
  obtain ⟨_, _, _, -⟩ := Covers.coordinateStep k F hF
  obtain ⟨c⟩ := nonempty_coordinate k F
  obtain ⟨g, hg, hgenus, -⟩ := c.exists_genus
  refine ⟨fun w => isDiscreteValuationRing (placeEquiv w), fun w _ => exists_value_thm (placeEquiv w),
    fun t ht => ⟨finiteDimensional_adjoin_of_transcendental₅ ht, divisorEquiv (poleDivisor₇ k t), fun w => ?_, ?_⟩,
    ⟨g, hgenus, divisorEquiv.surjective.forall.2 fun E => ?_⟩, fun f w hf => ?_⟩
  · rw [divisorEquiv_apply, poleDivisor_apply₅, ord_eq]
  · rw [sum_divisorEquiv, (finrank_eq_deg_poleDivisor₂ ht).2]
  · rw [lSpace_eq, sum_divisorEquiv, ← riemannRochDim_eq_finrank]
    exact ⟨finiteDimensional_riemannRochSpace₂ E, riemannRoch_of_two_mul_genus_sub_one_le_deg hg⟩
  · refine (divisorEquiv (dv k (c.d f) + c.K)).support.finite_toSet.subset fun v ⟨a, ha⟩ => ?_
    rw [ord_eq] at hf ha
    have h := c.le_ord_derivation _ ha
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at h
    have := h.resolve_left (c.isDivisor _ f (isUnif_of_ord _ hf)).1
    rw [Finset.mem_coe, Finsupp.mem_support_iff, divisorEquiv_apply, Finsupp.add_apply, principalDivisor_apply₂]
    omega

theorem canonicalDegree : SectionsAndComplements.FunctionField₂.Canon := by
  intro k F _ _ _ _ g hF hg
  obtain ⟨_, _, _, -⟩ := Covers.coordinateStep k F hF
  obtain ⟨c⟩ := nonempty_coordinate k F
  obtain ⟨g', -, hg', hdeg⟩ := c.exists_genus
  obtain rfl : g = g' := Nat.cast_injective (hg.symm.trans hg')
  choose u hu using fun w : SectionsAndComplements.FunctionField₂.Place k F => exists_isUnif_thm (placeEquiv w)
  have hK (w) := c.isDivisor _ _ (hu w)
  refine ⟨u, fun w => ⟨(ord_eq w _).trans (ord_unif _ (hu w)), fun h => (hK w).1 ?_,
    fun ω => ⟨_, (c.eq_smul_iff (hu w)).2 rfl⟩, fun b hb => c.exists_eq_smul (hu w) ?_⟩,
    fun ω hω => ⟨divisorEquiv (dv k (c.coeff ω) + c.K), fun w a ha => ?_, ?_⟩⟩
  · rw [← c.coeff_D, h, map_zero]
  · rw [c.coeff_D]
    exact CurvesPositiveChar.rk_reg c.isDivisor (placeEquiv w) hb
  · rw [(c.eq_smul_iff (hu w)).1 ha, ord_eq,
      ord_mul _ (c.coeff.map_ne_zero_iff.2 hω) (inv_ne_zero (hK w).1), ord_inv, ← (hK w).2,
      divisorEquiv_apply, Finsupp.add_apply, principalDivisor_apply₂]
  · rw [sum_divisorEquiv, deg_add, deg_principal_divisor_eq_zero₃, zero_add, hdeg]

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
