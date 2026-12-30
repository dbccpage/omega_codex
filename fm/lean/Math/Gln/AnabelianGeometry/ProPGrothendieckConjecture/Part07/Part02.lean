import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open Polynomial
open scoped Pointwise

def CJ' : Prop := ∀ (F : Type) [Field F] [CharZero F] (Ω : Type) [Field Ω] [Algebra F Ω]
  [IsAlgClosure F Ω],
  (∀ V W : ValuationSubring Ω, (∀ a : F, algebraMap F Ω a ∈ V ↔ algebraMap F Ω a ∈ W) →
    ∃ g : Ω ≃ₐ[F] Ω, ∀ x : Ω, g x ∈ W ↔ x ∈ V) ∧
  (∀ (V : ValuationSubring Ω) (g : Ω ≃ₐ[F] Ω), (∀ x : Ω, g x ∈ V ↔ x ∈ V) →
    ∀ x : Ω, V.valuation (g x) = V.valuation x)

example : CJ' ↔ PlaceExtensionsConjugate :=
  ⟨fun h F Ω _ _ _ _ _ V W => ⟨fun e => (h F Ω).1 V W fun a => SetLike.ext_iff.1 e a, (h F Ω).2 V⟩,
   fun h F _ _ Ω _ _ _ => ⟨fun V W e => (h F Ω V W).1 (SetLike.ext e), fun V => (h F Ω V V).2⟩⟩

section
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

theorem valuation_map_le_map_of_mapsTo (V : ValuationSubring Ω) (g : Ω ≃ₐ[F] Ω) (h : ∀ x, x ∈ V → g x ∈ V) (a b : Ω)
    (hab : V.valuation a ≤ V.valuation b) : V.valuation (g a) ≤ V.valuation (g b) := by
  obtain ⟨c, rfl⟩ := (V.valuation_le_iff a b).1 hab
  exact (V.valuation_le_iff _ _).2 ⟨⟨g c, h c c.2⟩, by simp⟩

theorem valuation_map_eq_of_stabilizes₂ [Algebra.IsAlgebraic F Ω] (V : ValuationSubring Ω) (g : Ω ≃ₐ[F] Ω)
    (h : ∀ x, g x ∈ V ↔ x ∈ V) (x : Ω) : V.valuation (g x) = V.valuation x := by
  have lt : ∀ a b, V.valuation a < V.valuation b → V.valuation (g a) < V.valuation (g b) := by
    intro a b hab
    by_contra hn
    have := valuation_map_le_map_of_mapsTo V g.symm (fun y hy => (h _).1 (by simpa using hy)) _ _ (not_lt.1 hn)
    simp only [AlgEquiv.symm_apply_apply] at this
    exact absurd hab (not_lt.2 this)
  have ninj : ¬ Function.Injective fun k : ℕ => V.valuation ((g ^ k) x) := by
    intro hi
    have hi' : Function.Injective fun k : ℕ => (g ^ k) x := Function.Injective.of_comp
      (f := V.valuation) hi
    obtain ⟨p, p0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
    refine Set.infinite_of_injective_forall_mem hi' (s := p.rootSet Ω) (fun k => ?_)
      (p.rootSet_finite Ω)
    rw [mem_rootSet_of_ne p0, aeval_algEquiv, AlgHom.comp_apply, hp, map_zero]
  have st : ∀ (k : ℕ) y, (g ^ (k + 1)) y = g ((g ^ k) y) := fun k y => by
    rw [pow_succ', AlgEquiv.mul_apply]
  rcases lt_trichotomy (V.valuation (g x)) (V.valuation x) with hx | hx | hx
  · refine absurd (strictAnti_nat_of_succ_lt fun k => ?_).injective ninj
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [st (k + 1), st k]; rw [st k] at ih; exact lt _ _ ih
  · exact hx
  · refine absurd (strictMono_nat_of_lt_succ fun k => ?_).injective ninj
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [st (k + 1), st k]; rw [st k] at ih; exact lt _ _ ih

theorem coeff_divX_iterate₂ (q : Polynomial Ω) (k i : ℕ) : (divX^[k] q).coeff i = q.coeff (i + k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', coeff_divX, ih]; congr 1; omega

theorem eval_divX_iterate_succ_mul (q : Polynomial Ω) (x : Ω) (k : ℕ) :
    (divX^[k + 1] q).eval x * x = (divX^[k] q).eval x - q.coeff k := by
  have := congrArg (eval x) (divX_mul_X_add (divX^[k] q))
  rw [eval_add, eval_mul, eval_X, eval_C, coeff_divX_iterate₂, zero_add] at this
  rw [Function.iterate_succ_apply', ← this]; ring

theorem eval_divX_iterate_mem_of_root₂ (q : Polynomial Ω) (x : Ω) (hq : q.eval x = 0) (U : ValuationSubring Ω)
    (hU : ∀ i, q.coeff i ∈ U) (k : ℕ) : (divX^[k] q).eval x ∈ U := by
  by_cases hx : x ∈ U
  · rw [eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (by rw [coeff_divX_iterate₂]; exact hU _) (pow_mem hx _)
  · have x0 : x ≠ 0 := fun e => hx (e ▸ zero_mem U)
    have hi := (U.mem_or_inv_mem x).resolve_left hx
    induction k with
    | zero => simp [hq]
    | succ k ih =>
      rw [eq_mul_inv_iff_mul_eq₀ x0 |>.2 (eval_divX_iterate_succ_mul q x k)]
      exact mul_mem (sub_mem ih (hU k)) hi

def cjB (Ω : Type) [Field Ω] [Algebra F Ω] (A : ValuationSubring F) : Subring Ω :=
  ⨅ U : {U : ValuationSubring Ω // U.comap (algebraMap F Ω) = A}, U.1.toSubring

theorem mem_iInf_valuationSubring_over_iff {A : ValuationSubring F} {x : Ω} : x ∈ cjB Ω A ↔
    ∀ U : ValuationSubring Ω, U.comap (algebraMap F Ω) = A → x ∈ U := by
  simp [cjB, Subring.mem_iInf]

theorem exists_denom_mul_mem_iInf_valuationSubring_over [Algebra.IsAlgebraic F Ω] {A : ValuationSubring F} (V : ValuationSubring Ω)
    (x : Ω) (hx : x ∈ V) :
    ∃ s ∈ cjB Ω A, ¬ V.valuation s < 1 ∧ s * x ∈ cjB Ω A := by
  obtain ⟨p, p0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (fun i => A.valuation (p.coeff i))
    (support_nonempty.2 p0)
  have j0 : p.coeff j ≠ 0 := mem_support_iff.1 hj
  have hA : ∀ i, (p.coeff j)⁻¹ * p.coeff i ∈ A := by
    intro i
    by_cases hi : i ∈ p.support
    · obtain ⟨c, hc⟩ := (A.valuation_le_iff _ _).1 (hm i hi)
      rw [← hc, mul_comm, mul_inv_cancel_right₀ j0]; exact c.2
    · rw [notMem_support_iff.1 hi, mul_zero]; exact zero_mem A
  set q : Polynomial Ω := (C (p.coeff j)⁻¹ * p).map (algebraMap F Ω) with hqd
  have hq : q.eval x = 0 := by rw [hqd, eval_map_algebraMap, map_mul, hp, mul_zero]
  have hc : ∀ i, q.coeff i ∈ cjB Ω A := fun i => mem_iInf_valuationSubring_over_iff.2 fun U hU => by
    rw [hqd, coeff_map, coeff_C_mul, ← ValuationSubring.mem_comap, hU]; exact hA i
  have hs : ∀ k, (divX^[k] q).eval x ∈ cjB Ω A := fun k => mem_iInf_valuationSubring_over_iff.2 fun U hU =>
    eval_divX_iterate_mem_of_root₂ q x hq U (fun i => mem_iInf_valuationSubring_over_iff.1 (hc i) U hU) k
  by_contra hn
  have h1 : ∀ k, V.valuation ((divX^[k] q).eval x) < 1 := by
    rintro (_ | k)
    · simp [hq]
    · by_contra h
      exact hn ⟨_, hs _, h, by rw [eval_divX_iterate_succ_mul]; exact sub_mem (hs _) (hc _)⟩
  have e : (1 : Ω) = (divX^[j] q).eval x - (divX^[j + 1] q).eval x * x := by
    rw [eval_divX_iterate_succ_mul, hqd, coeff_map, coeff_C_mul, inv_mul_cancel₀ j0, map_one]; ring
  have : V.valuation ((divX^[j + 1] q).eval x * x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff x).2 hx)) (h1 _)
  have := V.valuation.map_sub_lt (h1 j) this
  rw [← e, map_one] at this
  exact lt_irrefl _ this

theorem map_mem_iInf_valuationSubring_over {A : ValuationSubring F} (g : Ω ≃ₐ[F] Ω) {x : Ω} (hx : x ∈ cjB Ω A) :
    g x ∈ cjB Ω A := mem_iInf_valuationSubring_over_iff.2 fun U hU =>
  mem_iInf_valuationSubring_over_iff.1 hx (U.comap (g : Ω →+* Ω)) (by
    rw [← hU]; ext a; simp [ValuationSubring.mem_comap])

theorem map_mem_valuationSubring_of_valuation_lt_one_imp [Algebra.IsAlgebraic F Ω] {A : ValuationSubring F} (V W : ValuationSubring Ω)
    (hW : W.comap (algebraMap F Ω) = A) (g : Ω ≃ₐ[F] Ω)
    (h : ∀ b ∈ cjB Ω A, W.valuation (g b) < 1 → V.valuation b < 1) (x : Ω) (hx : x ∈ V) :
    g x ∈ W := by
  obtain ⟨s, hs, h1, h2⟩ := exists_denom_mul_mem_iInf_valuationSubring_over (A := A) V x hx
  have h3 : W.valuation (g s) = 1 := le_antisymm
    ((W.valuation_le_one_iff _).2 (mem_iInf_valuationSubring_over_iff.1 (map_mem_iInf_valuationSubring_over g hs) W hW)) (not_lt.1 fun e => h1 (h s hs e))
  have h4 := (W.valuation_le_one_iff _).2 (mem_iInf_valuationSubring_over_iff.1 (map_mem_iInf_valuationSubring_over g h2) W hW)
  rwa [map_mul, map_mul, h3, one_mul, ValuationSubring.valuation_le_one_iff] at h4

def cjP {A : ValuationSubring F} (V : ValuationSubring Ω) (hV : V.comap (algebraMap F Ω) = A) :
    Ideal (cjB Ω A) :=
  (IsLocalRing.maximalIdeal V).comap
    (Subring.inclusion (S := cjB Ω A) (T := V.toSubring) fun _ hx => mem_iInf_valuationSubring_over_iff.1 hx V hV)

theorem mem_centerIdeal_iff_valuation_lt_one {A : ValuationSubring F} (V : ValuationSubring Ω)
    (hV : V.comap (algebraMap F Ω) = A) (b : cjB Ω A) : b ∈ cjP V hV ↔ V.valuation b < 1 :=
  V.valuation_lt_one_iff ⟨b, mem_iInf_valuationSubring_over_iff.1 b.2 V hV⟩

theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ (V : ValuationSubring Ω) (x : Ω) : V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le,
      one_lt_inv₀ (by simpa [pos_iff_ne_zero] using hx)]
    simp [hx]

theorem exists_algEquiv_conj_valuationSubring_of_comap_eq₂ [IsGalois F Ω] (V W : ValuationSubring Ω)
    (e : V.comap (algebraMap F Ω) = W.comap (algebraMap F Ω)) :
    ∃ g : Ω ≃ₐ[F] Ω, ∀ x, g x ∈ W ↔ x ∈ V := by
  set A := W.comap (algebraMap F Ω) with hA
  have hW : W.comap (algebraMap F Ω) = A := rfl
  have : IsInvariantSubring (Ω ≃ₐ[F] Ω) (cjB Ω A) := ⟨fun g _ hx => map_mem_iInf_valuationSubring_over g hx⟩
  let _ : TopologicalSpace (cjB Ω A) := ⊥
  have : DiscreteTopology (cjB Ω A) := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[F] Ω) (cjB Ω A) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have := stabilizer_isOpen_of_isIntegral (K := F) (x : Ω)
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  have : (cjP V e).IsPrime := Ideal.comap_isPrime _ _
  have : (cjP W hW).IsPrime := Ideal.comap_isPrime _ _
  have : Algebra.IsInvariant (FixedPoints.subring (cjB Ω A) (Ω ≃ₐ[F] Ω)) (cjB Ω A)
    (Ω ≃ₐ[F] Ω) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := FixedPoints.subring (cjB Ω A) (Ω ≃ₐ[F] Ω)) (G := Ω ≃ₐ[F] Ω) (cjP V e) (cjP W hW) (by
      ext ⟨b, hb⟩
      change b ∈ cjP V e ↔ b ∈ cjP W hW
      obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (b : Ω)).2
        fun g => congrArg Subtype.val (hb g)
      rw [mem_centerIdeal_iff_valuation_lt_one, mem_centerIdeal_iff_valuation_lt_one, valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← ha, ← map_inv₀, ← ValuationSubring.mem_comap,
        ← ValuationSubring.mem_comap, e])
  have key : ∀ b ∈ cjB Ω A, W.valuation (g b) < 1 ↔ V.valuation b < 1 := by
    intro b hb
    have := Ideal.smul_mem_pointwise_smul_iff (a := g) (S := cjP V e) (x := ⟨b, hb⟩)
    rw [← hg, mem_centerIdeal_iff_valuation_lt_one, mem_centerIdeal_iff_valuation_lt_one] at this
    exact this
  refine ⟨g, fun x => ⟨fun hx => ?_, map_mem_valuationSubring_of_valuation_lt_one_imp V W hW g (fun b hb => (key b hb).1) x⟩⟩
  have := map_mem_valuationSubring_of_valuation_lt_one_imp W V e g.symm
    (fun b hb h => by simpa using (key _ (map_mem_iInf_valuationSubring_over g.symm hb)).2 h) _ hx
  simpa using this
end

theorem cj : PlaceExtensionsConjugate := fun F Ω _ _ _ _ _ V W =>
  have : IsGalois F Ω := {}
  ⟨exists_algEquiv_conj_valuationSubring_of_comap_eq₂ V W, valuation_map_eq_of_stabilizes₂ V⟩

theorem trivialPlace_algebraicClosure_rat_example : ∃ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ x,
    g x ∈ (⊤ : ValuationSubring (AlgebraicClosure ℚ)) ↔
      x ∈ (⊤ : ValuationSubring (AlgebraicClosure ℚ)) :=
  haveI : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
    convert AlgebraicClosure.instIsAlgClosure ℚ <;> rfl
  (cj ℚ (AlgebraicClosure ℚ) ⊤ ⊤).1 rfl

end FinitelyGeneratedFields
end ProPGrothendieck
