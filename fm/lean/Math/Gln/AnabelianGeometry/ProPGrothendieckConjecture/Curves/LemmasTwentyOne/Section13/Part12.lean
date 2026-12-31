import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part02
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem ex_emb {k F Ω : Type} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {x : F} {z : Ω} (t : Transcendental k x) (t' : Transcendental k z) (al : Algebra.IsAlgebraic k⟮x⟯ F) :
    ∃ ι : F →ₐ[k] Ω, ι x = z := by
  let φ : k⟮x⟯ →ₐ[k] Ω := k⟮z⟯.val.comp ((RatFunc.algEquivOfTranscendental x t).symm.trans (RatFunc.algEquivOfTranscendental z t')).toAlgHom
  let _ : Algebra k⟮x⟯ Ω := φ.toRingHom.toAlgebra
  have : IsScalarTower k k⟮x⟯ Ω := .of_algebraMap_eq fun c => (φ.commutes c).symm
  let ι : F →ₐ[k⟮x⟯] Ω := IsAlgClosed.lift
  refine ⟨ι.restrictScalars k, (ι.commutes (AdjoinSimple.gen k x)).trans ?_⟩
  show (RatFunc.algEquivOfTranscendental z t' ((RatFunc.algEquivOfTranscendental x t).symm (AdjoinSimple.gen k x)) : Ω) = z
  rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]
theorem exists_unit_root_quadratic {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {v : AbsoluteValue Ω ℝ} (na : IsNonarchimedean v) {B C : Ω} (b : v B < 1) (c : v C < 1) : ∃ u, v u = 1 ∧ u * u - (1 - B) * u + C = 0 := by
  obtain ⟨u, e⟩ := exists_quadratic_eq_zero (a := (1 : Ω)) (b := B - 1) (c := C) one_ne_zero (IsAlgClosed.exists_eq_mul_self _)
  have e : u * u - (1 - B) * u + C = 0 := by linear_combination e
  obtain ⟨y, e', s, m⟩ := vieta_formula_quadratic e
  have key : ∀ u y : Ω, u + y = 1 - B → u * y = C → 1 ≤ v u → v u = 1 := fun u y s m o => by
    rw [← m, map_mul] at c
    have l : v y < 1 := (le_mul_of_one_le_left (v.nonneg _) o).trans_lt c
    refine o.antisymm' ?_
    rw [show u = 1 + -(B + y) by linear_combination s]
    exact (na _ _).trans (max_le (map_one v).le ((v.map_neg _).trans_le ((na _ _).trans (max_le b.le l.le))))
  by_cases o : 1 ≤ v u
  · exact ⟨u, key u y s m o, e⟩
  refine ⟨y, key y u (add_comm u y ▸ s) (mul_comm u y ▸ m) (not_lt.1 fun l => ?_), e'⟩
  have := (na (u + y) B).trans_lt (max_lt ((na _ _).trans_lt (max_lt (not_le.1 o) l)) b)
  simp [s] at this
theorem ex_of : M.CirclesExist := by
  intro p _ F _ _
  let Ω := AlgebraicClosure (RatFunc (Qb p))
  let t : Ω := algebraMap (RatFunc (Qb p)) Ω RatFunc.X
  have tt : Transcendental (Qb p) t := (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) Ω).injective).2 RatFunc.transcendental_X
  have m : ∀ a, algebraMap (RatFunc (Qb p)) Ω a ∈ (Qb p)⟮t⟯ := fun a => (adjoin_simple_le_iff (K := (Qb p)⟮t⟯.comap (IsScalarTower.toAlgHom _ (RatFunc (Qb p)) Ω))).2 (mem_adjoin_simple_self _ t) (RatFunc.adjoin_X.ge trivial)
  obtain ⟨v, na, vc, v1, v2⟩ := CurveTowers.M.cm_abs tt ⟨fun z => ((Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) z).map_of_comp_eq ((algebraMap _ Ω).codRestrict (Qb p)⟮t⟯ m) (.id Ω) rfl).isAlgebraic⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) Ω).injective
  have gs : ∀ c : Qb p, v (t + algebraMap _ Ω c) = max 1 ‖c‖ := fun c => by
    by_cases o : ‖c‖ = 1
    · refine ((na _ _).trans_eq (by rw [v1, vc])).antisymm (not_lt.1 fun l => ?_)
      exact (v2 (X + C c) (by simpa [o] using l) 1).ne (by rw [Polynomial.coeff_add, coeff_X_one, coeff_C_succ, add_zero, norm_one])
    · rw [(CompatibilityTheory.IsNonarchimedean.add_eq_max_of_ne na) (by rw [v1, vc]; exact Ne.symm o), v1, vc]
  clear_value t
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, v, na, vc, fun f x y ϖ ρ on tx al h0 h1 hb hc hd => ?_⟩
  have r0 : 0 ≤ ρ := le_trans (by positivity) hb.le
  obtain ⟨s, hs⟩ : ∃ s, s = algebraMap _ Ω ϖ * t := ⟨_, rfl⟩
  have vs : v s = ‖ϖ‖ := by rw [hs, map_mul, vc, v1, mul_one]
  have n0 := norm_ne_zero_iff.2 h0
  have s0 : s ≠ 0 := fun e => n0 (by rw [← vs, e, map_zero])
  obtain ⟨u, u1, u2⟩ := exists_unit_root_quadratic na (B := algebraMap _ Ω f.b * s ^ 2) (C := algebraMap _ Ω f.c * s ^ 4) (by rw [map_mul, map_pow, vc, vs]; exact hb.trans_le h1)
    (by rw [map_mul, map_pow, vc, vs]; exact hc.trans_le (pow_le_one₀ r0 h1))
  obtain ⟨z, rfl⟩ : ∃ z, u = z * s ^ 2 := ⟨u / s ^ 2, (div_mul_cancel₀ _ (pow_ne_zero 2 s0)).symm⟩
  have z0 : z ≠ 0 := fun e => by simp [e] at u1
  have ez : s ^ 2 * (z ^ 2 + algebraMap _ Ω f.b * z + algebraMap _ Ω f.c) = z := mul_left_cancel₀ (pow_ne_zero 2 s0) (by linear_combination u2)
  obtain ⟨ι, rfl⟩ := ex_emb tx (z := z) (fun a => tt (by
    have a := mem_algebraicClosure_iff.2 a
    have b := (algebraicClosure (Qb p) Ω).algebraMap_mem
    have := div_mem (div_mem a (add_mem (add_mem (pow_mem a 2) (mul_mem (b f.b) a)) (b f.c))) (pow_mem (b ϖ) 2)
    rw [← eq_div_of_mul_eq (fun e => z0 (by rw [← ez, e, mul_zero])) ez, hs, mul_pow, mul_div_cancel_left₀ _ (by simpa using h0)] at this
    exact .of_pow two_pos (mem_algebraicClosure_iff.1 this))) al
  have a1 : algebraMap _ F f.a = 1 := on.1
  have ey : y ^ 2 = x * (x ^ 2 + algebraMap _ F f.b * x + algebraMap _ F f.c) := by
    rw [on.2.2]
    simp only [Cubic.toPoly, Cubic.map, a1, hd, map_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
    ring
  have ey := congrArg ι ey
  simp only [map_mul, map_add, map_pow, AlgHom.commutes] at ey
  have e : (s * ι y) ^ 2 = ι x ^ 2 := by linear_combination s ^ 2 * ey + ι x * ez
  have y0 : ι y ≠ 0 := fun o => z0 (by simpa [o] using e.symm)
  have w0 : algebraMap _ Ω ϖ ≠ 0 := by simpa using h0
  refine ⟨ι, smul_inv_smul₀ h0 _, fun c => show v (ι _) = _ from ?_, show v (ι x) * _ = 1 by rwa [map_mul, map_pow, vs] at u1, h1, hb, hc, hd⟩
  rw [map_sub, ι.commutes, Algebra.smul_def, map_mul, ι.commutes, map_div₀, map_neg, map_inv₀]
  obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 e
  · rw [← e, hs, neg_div, mul_div_cancel_right₀ _ y0, mul_neg, inv_mul_cancel_left₀ w0, ← neg_add', v.map_neg, gs]
  · rw [← e, hs, mul_div_cancel_right₀ _ y0, inv_mul_cancel_left₀ w0, sub_eq_add_neg, ← map_neg, gs, norm_neg]
end ProPGrothendieck.CurveTowers.U
