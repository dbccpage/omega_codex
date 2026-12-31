import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ConstantReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Prolongation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Basis

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k}
theorem algebraMap_ratFunc_C_eq_const (M : CoordinatisedFunctionField K) (a : K) : algebraMap (RatFunc K) M.F (RatFunc.C a) = M.κ a := by
  rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
theorem algebraMap_ratFunc_scaled_coord (M : CoordinatisedFunctionField K) (c ρ : K) : algebraMap (RatFunc K) M.F ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) = (M.x - M.κ c) / M.κ ρ := by
  rw [map_div₀, map_sub, algebraMap_ratFunc_C_eq_const, algebraMap_ratFunc_C_eq_const]; rfl
theorem gaussReduction_or_inv_reduces_zero (h : IsResidueMap₂ O π) (c : K) {ρ : K} (hρ : ρ ≠ 0) (u : RatFunc K) : (∃ u', G0 O π c ρ u u') ∨ G0 O π c ρ u⁻¹ 0 := by
  by_cases hu : u = 0
  · exact Or.inl ⟨0, hu ▸ h.g0_zero⟩
  obtain ⟨a, ha, u', h0, hg⟩ := h.g0_scale c hρ hu
  have ha' : (RatFunc.C a : RatFunc K) ≠ 0 := (map_ne_zero _).2 ha
  by_cases hi : a⁻¹ ∈ O
  · left
    have := h.g0_mul (h.g0_C hi) hg
    rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ ha', one_mul] at this
    exact ⟨_, this⟩
  · right
    have hm := (O.mem_or_inv_mem a).resolve_right hi
    have h1 : π a = 0 := by
      by_contra e
      exact hi (h.inv hm e).1
    have := h.g0_mul (h.g0_C hm) (h.g0_inv hρ hg h0)
    rwa [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha', one_mul, h1, map_zero, zero_mul] at this
def gaussValuationSubring₂ (h : IsResidueMap₂ O π) (c : K) {ρ : K} (hρ : ρ ≠ 0) : ValuationSubring (RatFunc K) where
  carrier := {u | ∃ u', G0 O π c ρ u u'}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, h.g0_mul a b⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, h.g0_add a b⟩
  neg_mem' := fun ⟨_, a⟩ => ⟨_, h.g0_neg a⟩
  one_mem' := ⟨_, by simpa using h.g0_C (c := c) (ρ := ρ) O.one_mem⟩
  zero_mem' := ⟨_, h.g0_zero⟩
  mem_or_inv_mem' u := (gaussReduction_or_inv_reduces_zero h c hρ u).imp id fun e => ⟨_, e⟩
theorem exists_gaussValuation_extension (h : IsResidueMap₂ O π) (M : CoordinatisedFunctionField K) (c : K) {ρ : K} (hρ : ρ ≠ 0) : ∃ S, IsGaussValuation₂ O M c ρ S := by
  obtain ⟨S, hS⟩ := exists_valuationSubring_prolongation (algebraMap (RatFunc K) M.F) (gaussValuationSubring₂ h c hρ)
  refine ⟨S, fun a => ?_, fun a ha => ?_⟩
  · rw [← algebraMap_ratFunc_C_eq_const, hS]
    exact ⟨fun ⟨_, e⟩ => h.g0_C_mem hρ e, fun e => ⟨_, h.g0_C e⟩⟩
  · have g := h.g0_poly (c := c) (ρ := ρ) (Polynomial.X - Polynomial.C ⟨a, ha⟩)
    have n0 : algebraMap (Polynomial k) (RatFunc k) ((Polynomial.X - Polynomial.C (⟨a, ha⟩ : O)).map h.hom) ≠ 0 := by
      apply RatFunc.algebraMap_ne_zero
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact Polynomial.X_sub_C_ne_zero _
    have g' := h.g0_inv hρ g n0
    have n1 : Polynomial.aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ : RatFunc K) ((Polynomial.X - Polynomial.C (⟨a, ha⟩ : O)).map (algebraMap O K)) ≠ 0 :=
      fun e => n0 (h.g0_uniq hρ (e ▸ g) h.g0_zero)
    have m1 := (hS _).2 ⟨_, g⟩
    have m2 := (hS _).2 ⟨_, g'⟩
    have n2 := (map_ne_zero (algebraMap (RatFunc K) M.F)).2 n1
    rw [map_inv₀] at m2
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_sub, algebraMap_ratFunc_scaled_coord,
      ← IsScalarTower.algebraMap_apply] at m1 m2 n2
    rw [← S.valuation_le_one_iff] at m1 m2
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 n2))] at m2
    exact le_antisymm m1 m2
theorem algebraMap_mem_R_and_r_eq_of_G0 {M : CoordinatisedFunctionField K} {I : Type} {c ρ : I → K} (Φ : Fa O π M c ρ) (v : Φ.V) {u : RatFunc K} {u' : RatFunc k}
    (g : G0 O π (c (Φ.i v)) (ρ (Φ.i v)) u u') :
    algebraMap (RatFunc K) M.F u ∈ Φ.R v ∧ Φ.r v (algebraMap _ _ u) = algebraMap (RatFunc k) _ u' := by
  obtain ⟨A, B, A', B', hc, hB, e1, e2⟩ := g
  obtain ⟨a1, a2⟩ := aeval_mem_and_residue_aeval Φ v (scaledCoord_mem_valuationSubring Φ v) A fun i => (hc i).1
  obtain ⟨b1, b2⟩ := aeval_mem_and_residue_aeval Φ v (scaledCoord_mem_valuationSubring Φ v) B fun i => (hc i).2.1
  have a3 := a2 A' fun i => (hc i).2.2.1
  have b3 := b2 B' fun i => (hc i).2.2.2
  rw [Φ.tx, ← algebraMap_polynomial_eq_aeval_x] at a3 b3
  have n0 := (map_ne_zero (algebraMap (RatFunc k) (Φ.F v).F)).2 (RatFunc.algebraMap_ne_zero hB)
  obtain ⟨d1, d2⟩ := (Φ.rs v).div a1 b1 (b3 ▸ n0)
  have n1 : Polynomial.aeval ((M.x - M.κ (c (Φ.i v))) / M.κ (ρ (Φ.i v))) B ≠ 0 := fun e => n0 (by rw [← b3, e, (Φ.rs v).zero])
  have e3 := congrArg (algebraMap (RatFunc K) M.F) e1
  rw [map_mul, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply, algebraMap_ratFunc_scaled_coord] at e3
  rw [eq_div_of_mul_eq n1 e3]
  refine ⟨d1, ?_⟩
  rw [d2, a3, b3, ← e2, map_mul, mul_div_cancel_right₀ _ n0]
end
theorem ga1_of_gb1_gb2 : GaussValueGroup → GaussValuationApproximation → GaussValueGroupApproximation := by
  intro H1 H2 K _ _ _ k _ _ _ O π h M I c ρ Φ hρ
  have p2 := fun v => (H1 K k O π h M _ _ _ (Φ.ga v)).2
  refine ⟨fun j => ?_, p2, fun j g => ?_, fun v u u' => ⟨algebraMap_mem_R_and_r_eq_of_G0 Φ v, fun ⟨m, e⟩ => ?_⟩⟩
  · obtain ⟨S, hS⟩ := exists_gaussValuation_extension h M (c j) (hρ j)
    obtain ⟨v, hv, -⟩ := Φ.all j S hS
    exact ⟨v, hv.1⟩
  · choose G hG using fun v => (Φ.rs v).sur (g v)
    obtain ⟨f, hf⟩ := H2 K k O π h M {v // Φ.i v = j} (fun v => Φ.R v.1)
      (fun v w e => Subtype.ext ((Φ.all _ _ (Φ.ga w.1)).unique ⟨v.2.trans w.2.symm, e⟩ ⟨rfl, rfl⟩))
      (fun v => ⟨(Φ.ga v.1).1, p2 v.1⟩) (fun v => G v.1) fun v => (hG v.1).1
    refine ⟨f, fun v hv => ⟨(hf ⟨v, hv⟩).1, ?_⟩⟩
    rw [← (hG v).2]
    exact ((Φ.rs v).eq_iff (hf ⟨v, hv⟩).1 (hG v).1).2 (hf ⟨v, hv⟩).2
  · by_cases hu : u = 0
    · subst hu
      rw [map_zero, (Φ.rs v).zero, eq_comm, map_eq_zero] at e
      exact e ▸ h.g0_zero
    rcases gaussReduction_or_inv_reduces_zero h (c (Φ.i v)) (hρ (Φ.i v)) u with ⟨w, g⟩ | g
    · have := (algebraMap_mem_R_and_r_eq_of_G0 Φ v g).2
      rw [e] at this
      exact (algebraMap (RatFunc k) (Φ.F v).F).injective this ▸ g
    · obtain ⟨m', e'⟩ := algebraMap_mem_R_and_r_eq_of_G0 Φ v g
      have := (Φ.rs v).mul _ m _ m'
      rw [← map_mul, mul_inv_cancel₀ hu, map_one, (Φ.rs v).one, e', map_zero, mul_zero] at this
      exact absurd this one_ne_zero
end ProPGrothendieck.NodalCurveReduction
