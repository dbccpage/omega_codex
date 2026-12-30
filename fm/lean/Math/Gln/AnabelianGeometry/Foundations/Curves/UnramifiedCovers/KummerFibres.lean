import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.KummerCoverStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.PlacesBelow
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Fibres
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.FreeAction

noncomputable section

namespace PadicSections
namespace G
namespace KummerCoverPlaceMap

open B V K

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

def res (hfd : FiniteDimensional F F') (W : HPlace k F') : HPlace k F :=
  Classical.choose (gLCovUnder k F F' hfd W)

theorem res_mem (hfd : FiniteDimensional F F') (W : HPlace k F') (a : F) :
    algebraMap F F' a ∈ W.1 ↔ a ∈ (res hfd W).1 :=
  ((Classical.choose_spec (gLCovUnder k F F' hfd W)) a).symm

theorem res_over (hfd : FiniteDimensional F F') (W : HPlace k F') :
    PlaceLiesOver₅ W (res hfd W) := by
  unfold PlaceLiesOver₅
  ext a
  rw [ValuationSubring.mem_comap, res_mem]

theorem res_eq (hfd : FiniteDimensional F F') (W : HPlace k F') (P : HPlace k F)
    (h : ∀ a : F, algebraMap F F' a ∈ W.1 ↔ a ∈ P.1) : res hfd W = P := by
  apply Subtype.ext
  ext a
  rw [← res_mem hfd W a]
  exact h a

theorem fib (hfd : FiniteDimensional F F') (hgal : IsGalois F F') (P : HPlace k F) :
    ∃ W : HPlace k F', res hfd W = P ∧
      ∀ P' : HPlace k F', res hfd P' = P ↔ ∃ τ : F' ≃ₐ[F] F', P' = HPlace.push (ConstantPreservingAut₄ τ) W := by
  obtain ⟨U, hU⟩ := S3SpecCut.pointExtensionExists_holds F F' P.1
  have hmemU : ∀ a : F, algebraMap F F' a ∈ U ↔ a ∈ P.1 := by
    intro a; rw [← hU, ValuationSubring.mem_comap]
  let W : HPlace k F' := ⟨U, fun a => by
      rw [IsScalarTower.algebraMap_apply k F F', hmemU]; exact P.2.1 a,
    fun h => P.2.2 (by
      apply eq_top_iff.2
      intro a _
      rw [← hmemU, h]; exact ValuationSubring.mem_top _)⟩
  have hW : res hfd W = P := res_eq hfd W P hmemU
  refine ⟨W, hW, fun P' => ⟨fun hP' => ?_, ?_⟩⟩
  · have htr : ∀ a : F, algebraMap F F' a ∈ W.1 ↔ algebraMap F F' a ∈ P'.1 := by
      intro a
      rw [res_mem hfd P' a, hP']
      exact hmemU a
    obtain ⟨σ, hσ⟩ := valuationSubringsConjugate_holds₂ F F' hgal W.1 P'.1 htr
    refine ⟨σ, ?_⟩
    apply Subtype.ext
    ext x
    rw [ClPerfFib_mem]
    have := hσ (σ.symm x)
    rwa [AlgEquiv.apply_symm_apply] at this
  · rintro ⟨τ, rfl⟩
    apply res_eq
    intro a
    rw [ClPerfFib_mem, AlgEquiv.commutes]
    exact hmemU a

theorem one_of (hfd : FiniteDimensional F F') (W : HPlace k F') {a : F}
    (ha : (res hfd W).1.valuation a = 1) : W.1.valuation (algebraMap F F' a) = 1 := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have h1 : algebraMap F F' a ∈ W.1 := (res_mem hfd W a).2 ((ValuationSubring.valuation_le_one_iff _ _).1 ha.le)
  have h2 : algebraMap F F' a⁻¹ ∈ W.1 := (res_mem hfd W _).2
    ((ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, ha, inv_one]))
  have a1 := (W.1.valuation_le_one_iff _).2 h1
  have a2 := (W.1.valuation_le_one_iff _).2 h2
  rw [map_inv₀, map_inv₀] at a2
  have hne : W.1.valuation (algebraMap F F' a) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 ha0
  exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 a2)

theorem unit (hfd : FiniteDimensional F F') (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    {n : ℕ} (hn : 1 ≤ n) {r : F'} {f : F} {D : HDiv k F} (hfD : IsDivOf k F f (n • D))
    (hr : r ^ n = algebraMap F F' f) (W : HPlace k F') :
    ∃ g : F, g ≠ 0 ∧ W.1.valuation (r / algebraMap F F' g) = 1 := by
  obtain ⟨t, ht⟩ := hU (res hfd W)
  have ht0 := Voc_unif_ne_zero _ ht
  have htne : t ≠ 0 := by rintro rfl; simp at ht0
  refine ⟨t ^ D (res hfd W), zpow_ne_zero _ htne, ?_⟩
  have hu : (res hfd W).1.valuation (f / (t ^ D (res hfd W)) ^ n) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, hfD _ t ht, Finsupp.smul_apply, nsmul_eq_mul,
      ← zpow_natCast, ← zpow_mul, mul_comm, div_self (zpow_ne_zero _ ht0)]
  have h1 := one_of hfd W hu
  rw [map_div₀, map_pow, ← hr, ← div_pow, map_pow] at h1
  exact value_eq_one_of_pow_eq_one _ n (by omega) h1

theorem root (hF' : IsFunField k F') {n : ℕ} (hn : 1 ≤ n) {r : F'} (hr0 : r ≠ 0) {f : F}
    (hr : r ^ n = algebraMap F F' f) (σ : F' ≃ₐ[F] F') :
    ∃ z : k, z ≠ 0 ∧ σ r = algebraMap k F' z * r := by
  have hρ : (σ r / r) ^ n = 1 := by
    rw [div_pow, ← map_pow, hr, AlgEquiv.commutes, div_self]
    rw [← hr]; exact pow_ne_zero _ hr0
  have halg : IsAlgebraic k (σ r / r) := by
    refine ⟨Polynomial.X ^ n - 1, ?_, ?_⟩
    · exact Polynomial.X_pow_sub_C_ne_zero (by omega) 1
    · simp [hρ]
  obtain ⟨z, hz⟩ := hF'.2.2 _ halg
  have hσ0 : σ r ≠ 0 := by simpa using hr0
  refine ⟨z, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hz
    exact div_ne_zero hσ0 hr0 hz.symm
  · rw [hz, div_mul_cancel₀ _ hr0]

theorem free_gen (hF : IsFunField k F) (hfd : FiniteDimensional F F') [IsAlgClosed k]
    {n : ℕ} (hn : 1 ≤ n) {r : F'} {f : F} {D : HDiv k F} (hf0 : f ≠ 0)
    (hfD : IsDivOf k F f (n • D)) (hr : r ^ n = algebraMap F F' f) (W : HPlace k F')
    (τ τ' : F' ≃ₐ[F] F')
    (heq : HPlace.push (ConstantPreservingAut₄ τ) W = HPlace.push (ConstantPreservingAut₄ τ') W) : τ r = τ' r := by
  have hF' : IsFunField k F' := isFunField_of_finiteDimensional₅ hF
  have hB := CBaseT_base k F hF
  have hB' := CBaseT_base k F' hF'
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hr
    exact hf0 ((algebraMap F F').injective (by rw [← hr, map_zero]))
  obtain ⟨g, -, hv⟩ := unit hfd hB.2.1 hn hfD hr W
  have hb := isValue_unitValueAtPlace W (hB'.2.2.2.2.2.1 W) hv
  have hb0 := unitValueAtPlace_ne_zero W (r / algebraMap F F' g)
  have hmove : ∀ σ : F' ≃ₐ[F] F', ∃ z : k, z ≠ 0 ∧ σ r = algebraMap k F' z * r ∧
      IsValueAtPlace (HPlace.push (ConstantPreservingAut₄ (k := k) σ) W)
        (algebraMap k F' z * (r / algebraMap F F' g)) (UnitValueAtPlace W (r / algebraMap F F' g)) := by
    intro σ
    obtain ⟨z, hz0, hz⟩ := root hF' hn hr0 hr σ
    refine ⟨z, hz0, hz, ?_⟩
    have h1 := isValue_push_of_constantsAut (ConstantPreservingAut₄ (k := k) σ) (RingEquiv.refl k) (constantPreservingAut_on_constants σ) hb
    have h2 : (ConstantPreservingAut₄ (k := k) σ).σ (r / algebraMap F F' g) =
        algebraMap k F' z * (r / algebraMap F F' g) := by
      show σ (r / algebraMap F F' g) = _
      rw [map_div₀, hz, AlgEquiv.commutes, mul_div_assoc]
    rw [h2] at h1
    exact h1
  obtain ⟨z, hz0, hzy, hz⟩ := hmove τ
  obtain ⟨z', -, hzy', hz'⟩ := hmove τ'
  rw [heq] at hz
  have hv1 := valuation_eq_one_of_value_ne_zero₆ hz hb0
  have hvy : (HPlace.push (ConstantPreservingAut₄ (k := k) τ') W).1.valuation (r / algebraMap F F' g) = 1 := by
    rw [map_mul, place_valuation_nonzero_const _ hz0, one_mul] at hv1; exact hv1
  have hzz : z = z' := by
    by_contra hne
    have h3 : (HPlace.push (ConstantPreservingAut₄ (k := k) τ') W).1.valuation
        (algebraMap k F' (z - z') * (r / algebraMap F F' g)) < 1 := by
      have e : algebraMap k F' (z - z') * (r / algebraMap F F' g) =
          (algebraMap k F' z * (r / algebraMap F F' g) -
            algebraMap k F' (UnitValueAtPlace W (r / algebraMap F F' g))) -
          (algebraMap k F' z' * (r / algebraMap F F' g) -
            algebraMap k F' (UnitValueAtPlace W (r / algebraMap F F' g))) := by
        rw [map_sub]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hz hz')
    rw [map_mul, place_valuation_nonzero_const _ (sub_ne_zero.2 hne), hvy, one_mul] at h3
    exact lt_irrefl _ h3
  rw [hzy, hzy', hzz]

theorem free (hF : IsFunField k F) (hfd : FiniteDimensional F F') [IsAlgClosed k]
    {n : ℕ} (hn : 1 ≤ n) (S : Finset F') (hS : IntermediateField.adjoin F (S : Set F') = ⊤)
    (hgen : ∀ r ∈ S, ∃ (f : F) (D : HDiv k F), f ≠ 0 ∧ IsDivOf k F f (n • D) ∧
      r ^ n = algebraMap F F' f) (W : HPlace k F') (τ τ' : F' ≃ₐ[F] F')
    (heq : HPlace.push (ConstantPreservingAut₄ τ) W = HPlace.push (ConstantPreservingAut₄ τ') W) : τ = τ' := by
  have hext : (τ : F' →ₐ[F] F').comp (IntermediateField.adjoin F (S : Set F')).val =
      (τ' : F' →ₐ[F] F').comp (IntermediateField.adjoin F (S : Set F')).val := by
    apply IntermediateField.adjoin_algHom_ext F
    intro x hx
    obtain ⟨f, D, hf0, hfD, hr⟩ := hgen x hx
    simpa using free_gen hF hfd hn hf0 hfD hr W τ τ' heq
  ext x
  have hx : x ∈ IntermediateField.adjoin F (S : Set F') := by rw [hS]; trivial
  exact AlgHom.congr_fun hext ⟨x, hx⟩

end KummerCoverPlaceMap
end G
end PadicSections
