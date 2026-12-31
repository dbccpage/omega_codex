import Gln.ArtinConjecture.GaloisFields.Analysis.SpectralTheorem.BoundedMeasurable
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory BoundedContinuousFunction Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CommutingSpectralTheorem

variable {ι : Type} [Countable ι] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

structure Calc (T : ι → H →L[ℂ] H) (μ : H → Measure (ι → ℂ))
    (hat : ((ι → ℂ) →ᵇ ℂ) → H →L[ℂ] H) : Prop where
  fin : ∀ w, IsFiniteMeasure (μ w)
  supp : ∀ w, ∀ᵐ x ∂μ w, ∀ i, ‖x i‖ ≤ ‖T i‖
  int : ∀ (g : (ι → ℂ) →ᵇ ℂ) w, ∫ x, g x ∂μ w = ⟪w, hat g w⟫_ℂ
  one : hat 1 = 1
  mul : ∀ g g', hat (g * g') = hat g * hat g'
  hstar : ∀ g, hat (star g) = star (hat g)
  comm : ∀ A : H →L[ℂ] H, (∀ i, Commute A (T i) ∧ Commute A (star (T i))) → ∀ g, Commute A (hat g)
  gen : ∀ i (g : (ι → ℂ) →ᵇ ℂ), (∀ x : ι → ℂ, ‖x i‖ ≤ ‖T i‖ → g x = x i) → hat g = T i

def SL (h : (ι → ℂ) → ℂ) (a b : H) : List (ℂ × ((ι → ℂ) → ℂ) × H) :=
  [(1/4, h, b + a), (I/4, h, b + I • a), (-1/4, h, b - a), (-I/4, h, b - I • a)]

theorem pol (X : H →L[ℂ] H) (a b : H) :
    1/4 * ⟪b + a, X (b + a)⟫_ℂ + (I/4 * ⟪b + I • a, X (b + I • a)⟫_ℂ +
      (-1/4 * ⟪b - a, X (b - a)⟫_ℂ + -I/4 * ⟪b - I • a, X (b - I • a)⟫_ℂ)) = ⟪a, X b⟫_ℂ := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, conj_I]
  ring_nf
  simp only [I_sq]
  ring

theorem isBoundedMeasurableFun_of_mem_sesquilinearList {h : (ι → ℂ) → ℂ} (hh : IsBoundedMeasurableFun h) (a b : H) : ∀ t ∈ SL h a b, IsBoundedMeasurableFun t.2.1 := by
  intro t ht
  simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> exact hh

theorem isBoundedMeasurableFun_one : IsBoundedMeasurableFun (1 : (ι → ℂ) → ℂ) := ⟨measurable_const, 1, fun _ => by simp⟩

theorem coe_one' : ((1 : (ι → ℂ) →ᵇ ℂ) : (ι → ℂ) → ℂ) = 1 := rfl

variable {T : ι → H →L[ℂ] H} {μ : H → Measure (ι → ℂ)} {hat : ((ι → ℂ) →ᵇ ℂ) → H →L[ℂ] H}

theorem K1 (hC : Calc T μ hat) (g₀ g : (ι → ℂ) →ᵇ ℂ) (a b : H) :
    E μ (SL (⇑g₀) a b) (⇑g) = ⟪a, hat (g₀ * g) b⟫_ℂ := by
  have h := fun w => hC.int (g₀ * g) w
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply] at h
  simp only [E, SL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h]
  exact pol _ a b

theorem K1' (hC : Calc T μ hat) (g : (ι → ℂ) →ᵇ ℂ) (a b : H) :
    E μ (SL 1 a b) (⇑g) = ⟪a, hat g b⟫_ℂ := by
  rw [← coe_one', K1 hC, one_mul]

def sf (μ : H → Measure (ι → ℂ)) (f : (ι → ℂ) → ℂ) (a b : H) : ℂ := E μ (SL 1 a b) f


theorem tr (hC : Calc T μ hat) {L L' : List (ℂ × ((ι → ℂ) → ℂ) × H)} (hL : ∀ t ∈ L, IsBoundedMeasurableFun t.2.1)
    (hL' : ∀ t ∈ L', IsBoundedMeasurableFun t.2.1) (h : ∀ g : (ι → ℂ) →ᵇ ℂ, E μ L ⇑g = E μ L' ⇑g)
    (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) : E μ L f = E μ L' f := by
  haveI := hC.fin; exact E_transfer μ L L' hL hL' h f hf

theorem isBoundedMeasurableFun_of_mem_append {L L' : List (ℂ × ((ι → ℂ) → ℂ) × H)} (hL : ∀ t ∈ L, IsBoundedMeasurableFun t.2.1)
    (hL' : ∀ t ∈ L', IsBoundedMeasurableFun t.2.1) : ∀ t ∈ L ++ L', IsBoundedMeasurableFun t.2.1 := by
  intro t ht; rcases List.mem_append.1 ht with ht | ht
  · exact hL t ht
  · exact hL' t ht

theorem isBoundedMeasurableFun_of_mem_map_mul (c : ℂ) {L : List (ℂ × ((ι → ℂ) → ℂ) × H)} (hL : ∀ t ∈ L, IsBoundedMeasurableFun t.2.1) :
    ∀ t ∈ L.map (fun t => (c * t.1, t.2)), IsBoundedMeasurableFun t.2.1 := by
  intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht; exact hL s hs

theorem isBoundedMeasurableFun_of_mem_map_conj {L : List (ℂ × ((ι → ℂ) → ℂ) × H)} (hL : ∀ t ∈ L, IsBoundedMeasurableFun t.2.1) :
    ∀ t ∈ L.map (fun t => (conj t.1, (fun x => conj (t.2.1 x)), t.2.2)), IsBoundedMeasurableFun t.2.1 := by
  intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
  obtain ⟨h1, B, hB⟩ := hL s hs
  exact ⟨Complex.continuous_conj.measurable.comp h1, B, fun x => by simpa using hB x⟩

theorem sesquilinearForm_add_right (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (a b b' : H) :
    sf μ f a (b + b') = sf μ f a b + sf μ f a b' := by
  unfold sf; rw [← E_append]
  refine tr hC (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _) (isBoundedMeasurableFun_of_mem_append (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _) (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _)) (fun g => ?_) f hf
  rw [E_append, K1' hC, K1' hC, K1' hC, map_add, inner_add_right]

theorem sesquilinearForm_add_left (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (a a' b : H) :
    sf μ f (a + a') b = sf μ f a b + sf μ f a' b := by
  unfold sf; rw [← E_append]
  refine tr hC (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _) (isBoundedMeasurableFun_of_mem_append (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _) (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _)) (fun g => ?_) f hf
  rw [E_append, K1' hC, K1' hC, K1' hC, inner_add_left]

theorem sesquilinearForm_smul_right (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (c : ℂ) (a b : H) :
    sf μ f a (c • b) = c * sf μ f a b := by
  unfold sf; rw [← E_scale]
  refine tr hC (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _) (isBoundedMeasurableFun_of_mem_map_mul c (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _)) (fun g => ?_) f hf
  rw [E_scale, K1' hC, K1' hC, map_smul, inner_smul_right]

theorem sesquilinearForm_smul_left (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (c : ℂ) (a b : H) :
    sf μ f (c • a) b = conj c * sf μ f a b := by
  unfold sf; rw [← E_scale]
  refine tr hC (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _) (isBoundedMeasurableFun_of_mem_map_mul _ (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _)) (fun g => ?_) f hf
  rw [E_scale, K1' hC, K1' hC, inner_smul_left]

theorem sesquilinearForm_self_eq_integral (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (w : H) :
    sf μ f w w = ∫ x, f x ∂μ w := by
  have h1 : ∀ F : (ι → ℂ) → ℂ, E μ [((1 : ℂ), (1 : (ι → ℂ) → ℂ), w)] F = ∫ x, F x ∂μ w := by
    intro F; simp [E]
  unfold sf; rw [← h1]
  refine tr hC (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _) (by simpa using isBoundedMeasurableFun_one) (fun g => ?_) f hf
  rw [h1, K1' hC, hC.int]

theorem sesquilinearForm_star_eq_conj (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (a b : H) :
    sf μ (star f) a b = conj (sf μ f b a) := by
  have hsf : IsBoundedMeasurableFun (star f) := ⟨Complex.continuous_conj.measurable.comp hf.1,
    by obtain ⟨B, hB⟩ := hf.2; exact ⟨B, fun x => by simpa using hB x⟩⟩
  have key := tr hC (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one a b) (isBoundedMeasurableFun_of_mem_map_conj (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one b a)) (fun g => by
    rw [E_conj, K1' hC]
    have : (fun x => conj (g x)) = ⇑(star g) := by ext x; simp
    rw [this, K1' hC, hC.hstar, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]) (star f) hsf
  unfold sf; rw [key, E_conj]
  congr 2; ext x; simp

theorem sesquilinearForm_adjoint_of_commute (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (A : H →L[ℂ] H)
    (hA : ∀ i, Commute A (T i) ∧ Commute A (star (T i))) (a b : H) :
    sf μ f a (A b) = sf μ f (ContinuousLinearMap.adjoint A a) b := by
  unfold sf
  refine tr hC (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _) (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _) (fun g => ?_) f hf
  rw [K1' hC, K1' hC, ContinuousLinearMap.adjoint_inner_left]
  have := congrArg (fun X : H →L[ℂ] H => X b) (hC.comm A hA g).eq
  simp only [ContinuousLinearMap.mul_apply] at this
  rw [this]

theorem shuffle (h f : (ι → ℂ) → ℂ) (a b : H) : sf μ (h * f) a b = E μ (SL h a b) f := by
  simp only [sf, E, SL, List.map_cons, List.map_nil, Pi.mul_apply, Pi.one_apply, one_mul]

theorem sesquilinearForm_mul_eq_adjoint (hC : Calc T μ hat) (g₀ : (ι → ℂ) →ᵇ ℂ) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (a b : H) :
    sf μ (⇑g₀ * f) a b = sf μ f (ContinuousLinearMap.adjoint (hat g₀) a) b := by
  rw [shuffle]; unfold sf
  refine tr hC (isBoundedMeasurableFun_of_mem_sesquilinearList (isBoundedMeasurableFun_boundedContinuous g₀) _ _) (isBoundedMeasurableFun_of_mem_sesquilinearList isBoundedMeasurableFun_one _ _) (fun g => ?_) f hf
  rw [K1 hC, K1' hC, hC.mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.adjoint_inner_left]

end ArtinGaloisProofs.CommutingSpectralTheorem
