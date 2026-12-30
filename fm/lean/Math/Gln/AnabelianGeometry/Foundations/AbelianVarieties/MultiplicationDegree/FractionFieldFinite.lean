import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.FractionField

noncomputable section

open Classical Polynomial

namespace PadicSections.G.FractionFieldFiniteDim

open PadicSections.G.GradedPolynomialSubring PadicSections.G.PolynomialSubringIntegrality PadicSections.G.PolynomialSubringFractions

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (E1 : IntermediateField F Ω)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem fd_frac {r : ℕ} (ye : Fin (r + 1) → E1) (hy0 : ye 0 = 1)
    (hE0 : IntermediateField.adjoin F (Set.range fun i => (ye i : Ω)) ≤ E1)
    (hfin : IntermediateField.relfinrank (IntermediateField.adjoin F (Set.range fun i => (ye i : Ω)))
      E1 ≠ 0) :
    letI := FractionRing.liftAlgebra (PS E1 ye) (FractionRing E1[X])
    FiniteDimensional (FractionRing (PS E1 ye)) (FractionRing E1[X]) := by
  letI := FractionRing.liftAlgebra (PS E1 ye) (FractionRing E1[X])
  letI : Module (FractionRing (PS E1 ye)) (FractionRing E1[X]) := Algebra.toModule
  set E0 := IntermediateField.adjoin F (Set.range fun i => (ye i : Ω)) with hyp131
  set ι := algebraMap (FractionRing (PS E1 ye)) (FractionRing E1[X])
  set j := algebraMap E1[X] (FractionRing E1[X])
  have hPS := range_lift E1 ye
  have hX : j X ∈ ι.fieldRange := hPS X (X_mem_monomialSubalgebra E1 ye hy0)
  have hC0 := c_div_mem E1 ye hy0 hE0
  have hrk : Module.finrank E0 (IntermediateField.extendScalars hE0) ≠ 0 := by
    rwa [← IntermediateField.relfinrank_eq_finrank_of_le hE0]
  have : FiniteDimensional E0 (IntermediateField.extendScalars hE0) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hrk)
  have : Module.Free E0 (IntermediateField.extendScalars hE0) := Module.Free.of_divisionRing _ _
  let bs := Module.finBasis E0 (IntermediateField.extendScalars hE0)
  have hbE : ∀ i, ((bs i : IntermediateField.extendScalars hE0) : Ω) ∈ E1 := fun i =>
    (IntermediateField.mem_extendScalars hE0).1 (bs i).2
  let gens : Fin (Module.finrank E0 (IntermediateField.extendScalars hE0)) → FractionRing E1[X] :=
    fun i => j (C (⟨(bs i : Ω), hbE i⟩ : E1))
  set W := Submodule.span (FractionRing (PS E1 ye)) (Set.range gens) with hW
  have hq : ∀ q : E1, ∃ μ : Fin (Module.finrank E0 (IntermediateField.extendScalars hE0)) → E0,
      q = ∑ i, (⟨(μ i : Ω), hE0 (μ i).2⟩ : E1) * ⟨(bs i : Ω), hbE i⟩ := by
    intro q
    have hq' : (q : Ω) ∈ IntermediateField.extendScalars hE0 :=
      (IntermediateField.mem_extendScalars hE0).2 q.2
    refine ⟨bs.repr ⟨q, hq'⟩, ?_⟩
    have hsum := bs.sum_repr ⟨q, hq'⟩
    apply Subtype.ext
    have := congrArg (fun z : IntermediateField.extendScalars hE0 => (z : Ω)) hsum
    simp only [AddSubmonoidClass.coe_finsetSum] at this
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    first | rfl | simp [Algebra.smul_def] | simp
  have hmono : ∀ (q : E1) (n : ℕ), j (C q * X ^ n) ∈ W := by
    intro q n
    obtain ⟨μ, hμ⟩ := hq q
    rw [hμ, map_sum, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [map_mul, map_mul, map_mul, map_pow, mul_right_comm]
    obtain ⟨κ, hκ⟩ := mul_mem (hC0 (μ i : Ω) (μ i).2) (pow_mem hX n)
    have e : j (C (⟨(μ i : Ω), hE0 (μ i).2⟩ : E1)) * j X ^ n * gens i = ι κ * gens i := by
      rw [hκ]
    have hs0 := W.smul_mem κ (Submodule.subset_span ⟨i, rfl⟩ : gens i ∈ W)
    have hs : ι κ * gens i ∈ W := by
      first | (rw [Algebra.smul_def] at hs0; exact hs0) | (erw [Algebra.smul_def] at hs0; exact hs0) | exact hs0
    show j (C (⟨(μ i : Ω), hE0 (μ i).2⟩ : E1)) * j X ^ n * gens i ∈ W
    rw [e]
    exact hs
  have hall : ∀ Q : E1[X], j Q ∈ W := by
    intro Q
    rw [Q.as_sum_range_C_mul_X_pow, map_sum]
    exact Submodule.sum_mem _ (fun n _ => hmono _ n)
  have hone : (1 : FractionRing E1[X]) ∈ W := by simpa using hall 1
  have hmul : ∀ x y, x ∈ W → y ∈ W → x * y ∈ W := by
    have hWW : W * W ≤ W := by
      rw [hW, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      simp only [gens, ← map_mul]
      have hab := hmono (⟨(bs a : Ω), hbE a⟩ * ⟨(bs b : Ω), hbE b⟩) 0
      rw [pow_zero, mul_one] at hab
      exact hab
    exact fun x y hx hy => hWW (Submodule.mul_mem_mul hx hy)
  let Wsub : Subalgebra (FractionRing (PS E1 ye)) (FractionRing E1[X]) := Submodule.toSubalgebra W hone hmul
  have hfg : (Subalgebra.toSubmodule Wsub).FG := Submodule.fg_span (Set.finite_range gens)
  have hinv : ∀ x ∈ W, x⁻¹ ∈ W := by
    intro x hx
    have hint : IsIntegral (FractionRing (PS E1 ye)) x := IsIntegral.of_mem_of_fg Wsub hfg x hx
    exact Subalgebra.inv_mem_of_algebraic (A := Wsub) (x := ⟨x, hx⟩) hint.isAlgebraic
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := E1[X]) z
    rw [div_eq_mul_inv]
    exact hmul _ _ (hall a) (hinv _ (hall b))
  exact ⟨by rw [← htop]; exact Submodule.fg_span (Set.finite_range gens)⟩

end PadicSections.G.FractionFieldFiniteDim
