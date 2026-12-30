import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.FibreSum
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.ValueMultiplicative
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WeilReciprocity.PowerResidues
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.Finite

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem valuation_lt_one_iff_mem_and_inv_not_mem₄ {F : Type} [Field F] (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ x ∈ A ∧ (x = 0 ∨ x⁻¹ ∉ A) := by
  constructor
  · intro h
    refine ⟨(A.valuation_le_one_iff x).1 h.le, ?_⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      intro hi
      have h1 : A.valuation x⁻¹ ≤ 1 := (A.valuation_le_one_iff _).2 hi
      have h2 : A.valuation x * A.valuation x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx, map_one]
      have h3 : (1 : A.ValueGroup) ≤ A.valuation x := by
        calc (1 : A.ValueGroup) = A.valuation x * A.valuation x⁻¹ := h2.symm
          _ ≤ A.valuation x := mul_le_of_le_one_right' h1
      exact absurd h (not_lt.2 h3)
  · rintro ⟨hx, h0⟩
    have hle : A.valuation x ≤ 1 := (A.valuation_le_one_iff x).2 hx
    refine lt_of_le_of_ne hle ?_
    intro h1
    rcases h0 with h0 | h0
    · rw [h0, map_zero] at h1
      exact zero_ne_one h1
    · apply h0
      apply (A.valuation_le_one_iff _).1
      rw [map_inv₀, h1, inv_one]

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem constantReduction_mem {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp) (c : κ) :
    algebraMap κ F c ∈ u ↔ c ∈ w := by
  rw [← hR.1, ValuationSubring.mem_comap]

theorem constantReduction_vlt {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp) (c : κ) :
    u.valuation (algebraMap κ F c) < 1 ↔ w.valuation c < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_not_mem₄, valuation_lt_one_iff_mem_and_inv_not_mem₄, constantReduction_mem hR, ← map_inv₀, constantReduction_mem hR,
    map_eq_zero_iff _ (algebraMap κ F).injective]

theorem constantReduction_rd0 {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp) (x : u)
    (hx : u.valuation (x : F) < 1) : rd x = 0 := by
  by_contra hne
  haveI := hR.2.1
  have hu : IsUnit x := isUnit_of_map_unit rd x (isUnit_iff_ne_zero.2 hne)
  rw [(u.valuation_eq_one_iff x).1 hu] at hx
  exact lt_irrefl _ hx

theorem constantReduction_ne_zero {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp) (x : u)
    (hx : u.valuation (x : F) = 1) : rd x ≠ 0 :=
  ((u.valuation_eq_one_iff x).2 hx).map rd |>.ne_zero

theorem kw_of_rd {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a)) (μ : k) :
    algebraMap k κ μ ∈ w := by
  obtain ⟨h, -⟩ := hR.2.2.1 (algebraMap k L μ)
  rw [hcomp] at h
  exact (constantReduction_mem hR _).1 h

theorem constantReduction_k0 {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a)) (μ : k)
    (h : w.valuation (algebraMap k κ μ) < 1) : μ = 0 := by
  rcases ((valuation_lt_one_iff_mem_and_inv_not_mem₄ w _).1 h).2 with h0 | h0
  · exact (map_eq_zero_iff _ (algebraMap k κ).injective).1 h0
  · exact absurd (by rw [← map_inv₀]; exact kw_of_rd hR hcomp μ⁻¹) h0

theorem valuation_place_const_eq_one (x : B.HPlace κ F) {a : κ} (ha : a ≠ 0) :
    x.1.valuation (algebraMap κ F a) = 1 := by
  have h1 := (x.1.valuation_le_one_iff _).2 (x.2.1 a)
  have h2 := (x.1.valuation_le_one_iff _).2 (x.2.1 a⁻¹)
  have h3 : x.1.valuation (algebraMap κ F a) * x.1.valuation (algebraMap κ F a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : x.1.ValueGroup) = _ := h3.symm
    _ ≤ _ := mul_le_of_le_one_right' h2

end

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem exists_const_of_forall_mem_place (hL : B.IsFunField k L) (l : L) (h : ∀ y : B.HPlace k L, l ∈ y.1) :
    ∃ μ : k, l = algebraMap k L μ := by
  have hmem : l ∈ B.LSp (0 : B.HDiv k L) := Submodule.subset_span (fun V t _ => by
    simpa using (V.1.valuation_le_one_iff l).2 (h V))
  have h1 : (1 : L) ∈ B.LSp (0 : B.HDiv k L) := Submodule.subset_span (fun V t _ => by simp)
  have hr := PrincipalDivisorDegreeZero₃.finrank_riemannRochSpace_zero₃ hL
  have hne : (⟨1, h1⟩ : B.LSp (0 : B.HDiv k L)) ≠ 0 := by
    intro h0
    have := congrArg Subtype.val h0
    simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hr ⟨l, hmem⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

theorem nonempty_place_of_isFunField (hL : B.IsFunField k L) : Nonempty (B.HPlace k L) := by
  by_contra hne
  obtain ⟨s, hs, -⟩ := hL.2.1
  obtain ⟨μ, hμ⟩ := exists_const_of_forall_mem_place hL s (fun y => (hne ⟨y⟩).elim)
  exact hs (hμ ▸ isAlgebraic_algebraMap μ)

theorem constantReduction_fib {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp) (y : B.HPlace k L) :
    ∃ x, rp x = y := by
  by_contra hne
  push_neg at hne
  apply y.2.2
  ext l
  simp only [ValuationSubring.mem_top, iff_true]
  obtain ⟨hl, hrd⟩ := hR.2.2.1 l
  have := (hR.2.2.2.2.2.2 ⟨_, hl⟩ y (fun x hx => absurd hx (hne x))).1
  rwa [hrd] at this

theorem valuation_eq_of_functionDivisor_eq (hF : B.IsFunField κ F) {G g : F} (hG : G ≠ 0) (hg : g ≠ 0) (x : B.HPlace κ F)
    (h : dvF κ G x = dvF κ g x) : x.1.valuation G = x.1.valuation g := by
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF x
  rw [isDivOf_functionDivisor_of_ne_zero hF hG x t ht, isDivOf_functionDivisor_of_ne_zero hF hg x t ht, h]

theorem constantReduction_auxiliaryFunction {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {ϖ : κ}
    (hϖ : w.valuation ϖ < 1) (z : u) :
    u.valuation (1 + algebraMap κ F ϖ * z) = 1 := by
  apply Valuation.map_one_add_of_lt
  rw [map_mul]
  calc u.valuation (algebraMap κ F ϖ) * u.valuation (z : F) ≤ u.valuation (algebraMap κ F ϖ) :=
        mul_le_of_le_one_right' ((u.valuation_le_one_iff _).2 z.2)
    _ < 1 := (constantReduction_vlt hR ϖ).2 hϖ

theorem constantReduction_auxiliaryFunction_ne {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {ϖ : κ}
    (hϖ : w.valuation ϖ < 1) (z : u) : (1 + algebraMap κ F ϖ * z) ≠ 0 := by
  intro h
  have := constantReduction_auxiliaryFunction hR hϖ z
  rw [h, map_zero] at this
  exact zero_ne_one this

end
