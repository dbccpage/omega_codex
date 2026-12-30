import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Monogenic.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.LocalDerivation
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.MinpolyDerivative

namespace PadicSections
namespace V

open B Polynomial

def MonogenicLemmaAtZeros : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ x : F, O.dd (k := k) x ≠ 0 →
  ∀ t : HPlace k F → F, (∀ V : HPlace k F, V.1.valuation x < 1 → IsUnif V (t V)) →
  ∀ c : HPlace k F → k,
  (∀ V W : HPlace k F, V.1.valuation x < 1 → W.1.valuation x < 1 → c V = c W → V = W) →
  ∀ M : ℕ,
    {V : HPlace k F | V.1.valuation x < 1}.Finite ∧
      FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
      ∃ θ : F, (∀ V : HPlace k F, V.1.valuation x < 1 → V.1.valuation θ ≤ 1 ∧
          V.1.valuation (θ - algebraMap k F (c V) - t V) ≤ V.1.valuation (t V) ^ M) ∧
        IntermediateField.adjoin (IntermediateField.adjoin k {x}) {θ} = ⊤ ∧
        ∀ g : F, (∀ V : HPlace k F, V.1.valuation x < 1 → V.1.valuation g ≤ 1) →
          ∃ a : ℕ → IntermediateField.adjoin k {x}, (∀ j, IsRatFuncRegularAtZero (k := k) x (a j : F)) ∧
            g = ∑ j ∈ Finset.range (Module.finrank (IntermediateField.adjoin k {x}) F),
              (a j : F) * θ ^ j

theorem monogenicLemmaAtZeros_of_laurentExpansion (hB : CurveBasicProperties.{0}) (hE : LaurentExpansionExists) : MonogenicLemmaAtZeros :=
  fun _ _ _ _ _ _ hF x hx t ht c hc M => monogenic_lemma_at_zeros hB hE hF x hx t ht c hc M

theorem finite_of_differential_ne_zero (hB : CurveBasicProperties.{0}) {k F : Type} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunField k F) {x : F} (hx : O.dd (k := k) x ≠ 0) :
    {V : HPlace k F | V.1.valuation x < 1}.Finite := by
  obtain ⟨-, hunif, hdiv, -⟩ := hB k F hF
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (by simp [O.dd])
  obtain ⟨Dx, hDx⟩ := hdiv x hx0
  refine Dx.support.finite_toSet.subset fun V hV => ?_
  obtain ⟨tV, htV⟩ := hunif V
  have := (valuation_lt_one_iff_exponent_pos htV (hDx V tV htV)).1 hV
  rw [Finset.mem_coe, Finsupp.mem_support_iff]; omega

theorem exists_injOn_of_finite_places {k F : Type} [Field k] [Infinite k] [Field F] [Algebra k F]
    {S : Set (HPlace k F)} (hS : S.Finite) :
    ∃ c : HPlace k F → k, ∀ V W, V ∈ S → W ∈ S → c V = c W → V = W := by
  classical
  have := hS.to_subtype
  let e : S ↪ k :=
    (Finite.equivFin S).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding k))
  refine ⟨fun V => if hV : V ∈ S then e ⟨V, hV⟩ else 0, fun V W hV hW hVW => ?_⟩
  simp only [dif_pos hV, dif_pos hW] at hVW
  exact congrArg Subtype.val (e.injective hVW)

theorem local_trace_regular_of_monogenic (hB : CurveBasicProperties.{0}) (hE : LaurentExpansionExists) (hD : ExpansionOfDerivative)
    (hM : MonogenicLemmaAtZeros) : TraceRegularAtZero := by
  intro k F _ _ _ _ hF x h hx hreg
  classical
  have hunif := (hB k F hF).2.1
  let t : HPlace k F → F := fun V => Classical.choose (hunif V)
  have ht : ∀ V, IsUnif V (t V) := fun V => Classical.choose_spec (hunif V)
  obtain ⟨c, hc⟩ := exists_injOn_of_finite_places (finite_of_differential_ne_zero hB hF hx)
  obtain ⟨-, hfd, θ, hθ, hadj, hrep⟩ := hM k F hF x hx t (fun V _ => ht V) c hc 2
  by_cases hsep : Algebra.IsSeparable (IntermediateField.adjoin k {x}) F
  swap
  · refine ⟨0, 1, by simp, ?_⟩
    simp only [TraceToAdjoin, Algebra.trace_eq_zero_of_not_isSeparable hsep, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, mul_zero, map_zero]
  obtain ⟨ψ, hψ⟩ := exists_dual_of_differential_ne_zero hx
  let δ : Derivation k F F := ψ.compDer (KaehlerDifferential.D k F)
  have hδ : ∀ a b : F, ψ (a • O.dd (k := k) b) = a * δ b := fun a b => by
    rw [map_smul, smul_eq_mul]; rfl
  have hδx : δ x = 1 := by
    have := hδ 1 x; rw [one_smul, hψ, one_mul] at this; exact this.symm
  obtain ⟨α, hαL, hαeq⟩ := hrep (θ ^ Module.finrank (IntermediateField.adjoin k {x}) F)
    fun V hV => by rw [map_pow]; exact pow_le_one₀ zero_le (hθ V hV).1
  have hmin := minpoly_eq_X_pow_sub_sum_of_pow_eq _ θ hadj α hαeq
  have hder := aeval_derivative_mul_derivation_eq_sum _ θ _ α hαeq δ
  rw [← hmin] at hder
  have hfd0 : aeval θ (derivative (minpoly (IntermediateField.adjoin k {x}) θ)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable _ θ).aeval_derivative_ne_zero (minpoly.aeval _ θ)
  have hb : ∀ V : HPlace k F, V.1.valuation x < 1 → V.1.valuation
      (h * aeval θ (derivative (minpoly (IntermediateField.adjoin k {x}) θ))) ≤ 1 := by
    intro V hV
    obtain ⟨φ, hφ⟩ := hE k F hF V (t V) (ht V)
    obtain ⟨w, hw1, hw2⟩ := hD k F hF V (t V) φ hφ θ
    have hwu := valuation_derivative_eq_one_of_approx hφ (hθ V hV).2 hw2
    obtain ⟨u, hu1, hu2⟩ := hreg V (t V) (ht V) hV
    have e1 : h = u * δ (t V) := by
      have := congrArg ψ hu1; rwa [hδ, hδ, hδx, mul_one] at this
    have e2 : δ θ = w * δ (t V) := (congrArg ψ hw1).trans (hδ _ _)
    have e3 : w * (h * aeval θ (derivative (minpoly (IntermediateField.adjoin k {x}) θ))) =
        u * ∑ j ∈ Finset.range (Module.finrank (IntermediateField.adjoin k {x}) F),
          θ ^ j * δ (α j : F) := by
      rw [← hder, e1, e2]; ring
    have hP : V.1.valuation (∑ j ∈ Finset.range (Module.finrank (IntermediateField.adjoin k {x}) F),
        θ ^ j * δ (α j : F)) ≤ 1 := by
      rw [V.1.valuation_le_one_iff]
      exact sum_mem fun j _ => mul_mem (pow_mem ((V.1.valuation_le_one_iff _).1 (hθ V hV).1) _)
        ((V.1.valuation_le_one_iff _).1 (derivation_regular_of_memLocalRingAtZero V hV δ hδx (hαL j)))
    have e4 := congrArg V.1.valuation e3
    rw [map_mul, map_mul, hwu, one_mul] at e4
    rw [map_mul, e4, map_mul]; exact mul_le_one' hu2 hP
  obtain ⟨β, hβL, hβeq⟩ := hrep _ hb
  have hh : h = (∑ j ∈ Finset.range (Module.finrank (IntermediateField.adjoin k {x}) F),
      algebraMap (IntermediateField.adjoin k {x}) F (β j) * θ ^ j) /
        aeval θ (derivative (minpoly (IntermediateField.adjoin k {x}) θ)) := by
    rw [eq_div_iff hfd0]; exact hβeq
  have htr := trace_sum_div_derivative_minpoly θ hadj β
  obtain ⟨p, q, hq, hpq⟩ := hβL (Module.finrank (IntermediateField.adjoin k {x}) F - 1)
  refine ⟨p, q, hq, ?_⟩
  unfold TraceToAdjoin
  rw [hh, htr]; exact hpq

theorem local_trace_regular_of_laurent_expansion : LocalTraceOfLaurentExpansion := fun hB hE hD => local_trace_regular_of_monogenic hB hE hD (monogenicLemmaAtZeros_of_laurentExpansion hB hE)

end V
end PadicSections
