import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.Statement
import Gln.AbcConjecture.Foundations.HarderNarasimhan.DirectSum
import Gln.AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ba

theorem diag (Q : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ j in atTop, Q k j) :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ᶠ j in atTop, Q (b j) j := by
  classical
  refine ⟨fun j => Nat.findGreatest (fun k => Q k j) j, tendsto_atTop.2 fun k => ?_, ?_⟩
  · filter_upwards [h k, eventually_ge_atTop k] with j a b using Nat.le_findGreatest b a
  · filter_upwards [h 0] with j a using Nat.findGreatest_spec (P := fun k => Q k j) (Nat.zero_le j) a

open Classical MvPolynomial in
theorem count {V R F : Type} [Fintype V] [Fintype R] [DecidableEq R] [Field F] (T : ℕ) (c : R × R → V)
    (hc : Function.Injective c) (hT : ∀ a ≤ T, ∀ b ≤ T, (a : F) = b → a = b) :
    ((Finset.univ.filter fun s : Mon V T => (Matrix.of fun r r' => ptM F s (c (r, r'))).det = 0).card : ℝ) * (T + 1) ≤
      card R * (T + 1) ^ card V := by
  let e := equivFin V
  let p : MvPolynomial (Fin (card V)) F := (Matrix.of fun r r' => X (e (c (r, r')))).det
  have ev : ∀ x, eval x p = (Matrix.of fun r r' => x (e (c (r, r')))).det := fun x => by
    rw [RingHom.map_det]; congr 1; ext; simp
  have p0 : p ≠ 0 := fun h => by
    have := ev fun i => if ∃ r, e (c (r, r)) = i then 1 else 0
    rw [h, map_zero] at this
    refine zero_ne_one (this.trans (Eq.trans (congrArg _ ?_) Matrix.det_one))
    ext r r'
    simp [hc.eq_iff, Matrix.one_apply]
  have dg : p.totalDegree ≤ card R := by
    simp only [p, Matrix.det_apply']
    refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
    rw [← map_intCast (C : F →+* _), totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    simp
  let S : Finset F := (Finset.range (T + 1)).image Nat.cast
  have hS : S.card = T + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun a ha b hb => hT a (by simpa [Nat.lt_succ_iff] using ha) b (by simpa [Nat.lt_succ_iff] using hb)
  have le : ∀ (s : Mon V T) v, s.1 v ≤ T := fun s v => (Finsupp.le_degree v s.1).trans s.2
  have sz := schwartz_zippel_totalDegree p0 S
  rw [hS, div_le_div_iff₀ (by positivity) (by positivity)] at sz
  have h1 : (Finset.univ.filter fun s : Mon V T => (Matrix.of fun r r' => ptM F s (c (r, r'))).det = 0).card ≤
      ((Fintype.piFinset fun _ => S).filter fun f => eval f p = 0).card := by
    refine Finset.card_le_card_of_injOn (fun s i => ptM F s (e.symm i)) (fun s hs => ?_) fun s _ s' _ h => ?_
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Fintype.mem_piFinset] at hs ⊢
      refine ⟨fun i => Finset.mem_image.2 ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le (le s _)), rfl⟩, ?_⟩
      rw [ev]; simpa using hs
    · refine Subtype.ext (Finsupp.ext fun v => hT _ (le s v) _ (le s' v) ?_)
      simpa [ptM] using congrFun h (e v)
  have sz' : ((Fintype.piFinset fun _ => S).filter fun f => eval f p = 0).card * (T + 1) ≤
      p.totalDegree * (T + 1) ^ card V := by exact_mod_cast sz
  exact_mod_cast (Nat.mul_le_mul_right _ h1).trans (sz'.trans (Nat.mul_le_mul_right _ dg))

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem directSum_const_map_of_isUnit {t : Matrix ι ι K} (h : IsUnit t) (U : M.Sub Unit) :
    (HarderNarasimhan.directSumSub fun _ : ι => U).map t = HarderNarasimhan.directSumSub fun _ => U := by
  have e : (HarderNarasimhan.directSumSub fun _ : ι => U) = PP.Sub.pow ι U := PP.Sub.ext fun x => by rw [HarderNarasimhan.mem_directSumSub, PP.Sub.mem_pow]
  rw [e]
  exact PP.Sub.map_pow (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h)) U
theorem d1_conj {e t : Matrix ι ι K} (he : IsUnit e) (ht : IsUnit t) (D D' : M.Sub ι) :
    ValLat.d1 (D.map (e * t * e⁻¹) : M.Sub ι) D' ≤ ValLat.d1 (D.comap e : M.Sub ι) (D'.comap (e * t)) := by
  have h₁ := (isUnit_iff_isUnit_det _).1 he
  have h₂ := (isUnit_iff_isUnit_det _).1 (he.mul ht)
  refine le_trans (le_of_eq ?_) (FiniteLengthSystem.d1_map (e * t) _ _)
  rw [← PP.Sub.map_eq_comap (nonsing_inv_mul _ h₁) (mul_nonsing_inv _ h₁),
    ← PP.Sub.map_eq_comap (nonsing_inv_mul _ h₂) (mul_nonsing_inv _ h₂), PP.Sub.map_map, PP.Sub.map_map,
    mul_nonsing_inv _ h₂, PP.Sub.map_one]

theorem rpow_le {P₀ T : ℕ → ℕ} (h : Tendsto P₀ atTop atTop)
    (hT : Tendsto (fun j => Real.log (T j) / Real.log (P₀ j)) atTop (𝓝 1)) :
    Tendsto T atTop atTop ∧ ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ P : ℕ, P₀ j < P → P ≤ 2 * P₀ j → (P : ℝ) ^ (1 - ε) ≤ T j := by
  have hL : Tendsto (fun j => Real.log (P₀ j)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)
  have t : Tendsto T atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono' _ ?_ (hT.pos_mul_atTop one_pos hL)
    filter_upwards [hL.eventually_gt_atTop 0] with j a
    rw [div_mul_cancel₀ _ a.ne']
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine ⟨t, fun ε hε => ?_⟩
  wlog l : ε ≤ 1 generalizing ε
  · filter_upwards [this 1 one_pos le_rfl] with j a P b c
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (x := P) (by exact_mod_cast (by omega : 1 ≤ P)) (show 1 - ε ≤ 1 - 1 by linarith)) (a P b c)
  filter_upwards [hL.eventually_ge_atTop (2 / ε), hT.eventually (lt_mem_nhds (show 1 - ε / 2 < 1 by linarith)),
    t.eventually_gt_atTop 0] with j a b c P d d'
  have p0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have q0 : (0 : ℝ) < P₀ j := by exact_mod_cast (by omega : 0 < P₀ j)
  have L0 : 0 < Real.log (P₀ j) := lt_of_lt_of_le (by positivity) a
  rw [Real.rpow_def_of_pos p0, ← Real.le_log_iff_exp_le (by exact_mod_cast c)]
  rw [lt_div_iff₀ L0] at b
  rw [div_le_iff₀ hε] at a
  have : Real.log P ≤ 1 + Real.log (P₀ j) := by
    have := Real.log_le_log p0 (show (P : ℝ) ≤ 2 * P₀ j by exact_mod_cast d')
    rw [Real.log_mul two_ne_zero q0.ne'] at this
    linarith [Real.log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_right this (sub_nonneg.2 l)]

end Ba
end HeightLimitLattices
