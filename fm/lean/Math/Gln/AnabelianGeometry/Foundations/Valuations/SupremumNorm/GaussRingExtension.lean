import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.IntegralRoots
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem valuation_lt_one_iff_inv_notMem₇ {K : Type} [Field K] (A : ValuationSubring K) {z : K} (hz : z ≠ 0) :
    A.valuation z < 1 ↔ z⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)), not_le]

theorem valuation_eq_one_of_mem_of_inv_mem₁₉ {K : Type} [Field K] (A : ValuationSubring K) {z : K} (hz : z ≠ 0)
    (h1 : z ∈ A) (h2 : z⁻¹ ∈ A) : A.valuation z = 1 := by
  have a := (A.valuation_le_one_iff _).2 h1
  have c := (A.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at c
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz))).1 c)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem exists_valuationSubring_over_gaussRing (i : Fin M.n) : ∃ W : ValuationSubring (AlgebraicClosure Ω⟮M.t⟯),
    ∀ a : Ω⟮M.t⟯, algebraMap Ω⟮M.t⟯ (AlgebraicClosure Ω⟮M.t⟯) a ∈ W ↔ (a : F) ∈ M.V i := by
  set K := Ω⟮M.t⟯
  set L := AlgebraicClosure K
  set RK : ValuationSubring K := (M.V i).comap (algebraMap K F)
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap K L).comp RK.subtype)
  refine ⟨W, fun a => ⟨fun ha => ?_, fun ha => hW ⟨a, ha⟩⟩⟩
  by_contra haV
  have haR : a ∉ RK := haV
  have ha0 : a ≠ 0 := by rintro rfl; exact haR RK.zero_mem
  have hinv : a⁻¹ ∈ RK := (RK.mem_or_inv_mem a).resolve_left haR
  have hu : IsUnit (((algebraMap K L).comp RK.subtype).codRestrict W.toSubring hW ⟨a⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one (⟨algebraMap K L a, ha⟩ : W.toSubring) ?_
    apply Subtype.ext
    simp [ha0]
  obtain ⟨u, hu'⟩ := IsLocalHom.map_nonunit _ hu
  have h1 : ((u⁻¹ : RKˣ) : RK) * ⟨a⁻¹, hinv⟩ = 1 := by rw [← hu']; exact u.inv_mul
  have h2 : (((u⁻¹ : RKˣ) : RK) : K) = a := by
    have := congrArg Subtype.val h1
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    calc (((u⁻¹ : RKˣ) : RK) : K) = ((((u⁻¹ : RKˣ) : RK) : K) * a⁻¹) * a := by field_simp
      _ = a := by rw [this, one_mul]
  exact haR (h2 ▸ ((u⁻¹ : RKˣ) : RK).2)

theorem exists_comap_eq_gaussModel_valuationRing (i : Fin M.n) (W : ValuationSubring (AlgebraicClosure Ω⟮M.t⟯))
    (hW : ∀ a : Ω⟮M.t⟯, algebraMap Ω⟮M.t⟯ (AlgebraicClosure Ω⟮M.t⟯) a ∈ W ↔ (a : F) ∈ M.V i)
    (σ : F →ₐ[Ω⟮M.t⟯] AlgebraicClosure Ω⟮M.t⟯) : ∃ j, ∀ y : F, σ y ∈ W ↔ y ∈ M.V j := by
  set U := W.comap σ.toRingHom with hU
  have hσ : ∀ k : Ω⟮M.t⟯, σ (k : F) = algebraMap Ω⟮M.t⟯ (AlgebraicClosure Ω⟮M.t⟯) k :=
    fun k => σ.commutes k
  have hG : LiesOverGaussPoint₂ b M.t U := by
    constructor
    · intro c
      rw [ValuationSubring.mem_comap]
      show σ (algebraMap Ω F c) ∈ W ↔ _
      have : algebraMap Ω F c = ((algebraMap Ω Ω⟮M.t⟯ c : Ω⟮M.t⟯) : F) := rfl
      rw [this, hσ, hW, ← this]
      exact algebraMap_mem_valuationRing_iff M i
    · intro c hc
      have hv := (Gs_t_V M i).2 c hc
      have hne : M.t - algebraMap Ω F c ≠ 0 := by
        intro h; rw [h, map_zero] at hv; exact zero_ne_one hv
      set a : Ω⟮M.t⟯ := ⟨M.t - algebraMap Ω F c,
        sub_mem (mem_adjoin_simple_self Ω M.t) (IntermediateField.algebraMap_mem _ c)⟩ with ha
      have h1 : (a : F) ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 hv.le
      have h2 : ((a⁻¹ : Ω⟮M.t⟯) : F) ∈ M.V i := by
        rw [IntermediateField.coe_inv]
        exact ((M.V i).valuation_le_one_iff _).1 (by rw [map_inv₀]; rw [show (a : F) = _ from rfl, hv, inv_one])
      apply valuation_eq_one_of_mem_of_inv_mem₁₉ U hne
      · rw [ValuationSubring.mem_comap]
        show σ (a : F) ∈ W
        rw [hσ, hW]; exact h1
      · rw [ValuationSubring.mem_comap]
        show σ _ ∈ W
        have : (M.t - algebraMap Ω F c)⁻¹ = ((a⁻¹ : Ω⟮M.t⟯) : F) := by rw [IntermediateField.coe_inv]
        rw [this, hσ, hW]; exact h2
  obtain ⟨j, hj⟩ := (M.ff.2.2.2 U).1 hG
  refine ⟨j, fun y => ?_⟩
  rw [hj, ValuationSubring.mem_comap]; exact Iff.rfl

end
end PadicSections.G.LocalCurveModels
