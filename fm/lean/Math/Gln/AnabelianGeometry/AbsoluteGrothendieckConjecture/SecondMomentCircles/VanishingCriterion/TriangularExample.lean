import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.PlaneExample

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def triangularEigenformMap (v v' t : ℤ_[p]) : Module.End ℤ_[p] (Lat p (Fin 2)) where
  toFun x := ![v' * x 0, t * x 0 + v * x 1]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by funext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

@[simp] theorem triangularEigenformMap_apply_zero (v v' t : ℤ_[p]) (x : Lat p (Fin 2)) : triangularEigenformMap v v' t x 0 = v' * x 0 := rfl
@[simp] theorem T_1 (v v' t : ℤ_[p]) (x : Lat p (Fin 2)) :
    triangularEigenformMap v v' t x 1 = t * x 0 + v * x 1 := rfl

theorem preservesCongruences_triangularEigenformMap (v v' t : ℤ_[p]) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) :
    preservesCongruences (fun x => triangularEigenformMap (p := p) v v' t x) := by
  intro n x y
  constructor
  · intro h i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, triangularEigenformMap_apply_zero]
      rw [← mul_sub, norm_mul, hv', one_mul]; exact h 0
    · simp only [Fin.mk_one, Fin.isValue, T_1]
      rw [show t * x 0 + v * x 1 - (t * y 0 + v * y 1) = t * (x 0 - y 0) + v * (x 1 - y 1) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one t)).trans (h 0)
      · rw [norm_mul, hv, one_mul]; exact h 1
  · intro h
    have h0 : ‖x 0 - y 0‖ ≤ InvPrimePow₂ p n := by
      have := h 0
      simp only [Fin.isValue, triangularEigenformMap_apply_zero] at this
      rwa [← mul_sub, norm_mul, hv', one_mul] at this
    intro i
    fin_cases i
    · exact h0
    · have := h 1
      simp only [Fin.isValue, T_1] at this
      have e : v * (x 1 - y 1) = (t * x 0 + v * x 1 - (t * y 0 + v * y 1)) + (-t) * (x 0 - y 0) := by
        ring
      have h1 : ‖v * (x 1 - y 1)‖ ≤ InvPrimePow₂ p n := by
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this ?_)
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans h0
      rwa [norm_mul, hv, one_mul] at h1

theorem sum_ite_fst_eq_one_eq_sq (hr : 1 < p ^ 2) :
    ∑ a : Fin 2 → Fin (p ^ 2), (if ((a 0 : Fin (p ^ 2)) : ℕ) = 1 then (1 : ℂ_[p]) else 0) =
      (p : ℂ_[p]) ^ 2 := by
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin (p ^ 2))
    (fun a => if ((a 0 : Fin (p ^ 2)) : ℕ) = 1 then (1 : ℂ_[p]) else 0)
    (fun x => if (x.1 : ℕ) = 1 then (1 : ℂ_[p]) else 0) (fun a => rfl)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨1, hr⟩ : Fin (p ^ 2))]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    intro h; exact hb (Fin.ext h)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem L4C_Inst : SharpMassBoundExample p := by
  classical
  intro K κ hκ hK
  have hr : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.out.one_lt
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set u' : ℤ_[p] := wzγ with hu'
  set u : ℤ_[p] := wzγ + (p : ℤ_[p]) ^ K with hu
  have hpK : (p : ℤ_[p]) ^ K ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hne : u ≠ u' := by intro h; apply hpK; linear_combination h
  have hU : u ∈ U2 p := by
    show ‖wzγ + (p : ℤ_[p]) ^ K - 1‖ ≤ _
    have e : wzγ + (p : ℤ_[p]) ^ K - 1 = (p : ℤ_[p]) ^ 2 * (1 + (p : ℤ_[p]) ^ (K - 2)) := by
      rw [mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' (by omega : 2 ≤ K)]; ring
    rw [e, norm_mul, PadicInt.norm_p_pow]
    calc (p : ℝ) ^ (-(2 : ℕ) : ℤ) * ‖1 + (p : ℤ_[p]) ^ (K - 2)‖ ≤ (p : ℝ) ^ (-(2 : ℕ) : ℤ) * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
      _ = _ := by rw [mul_one]; rfl
  have hU' : u' ∈ U2 p := gamma_mem_U2
  have hK' : (p : ℤ_[p]) ^ K = (p : ℤ_[p]) ^ κ * (p : ℤ_[p]) ^ (K - κ) := by
    rw [← pow_add, Nat.add_sub_cancel' hK.le]
  let Φ := triangularEigenformMap (p := p) u u' ((p : ℤ_[p]) ^ (K - κ))
  let s : Lat p (Fin 2) →ₗ[ℤ_[p]] ℤ_[p] :=
    LinearMap.proj 0 + ((p : ℤ_[p]) ^ κ) • LinearMap.proj 1
  let s' : Lat p (Fin 2) →ₗ[ℤ_[p]] ℤ_[p] := LinearMap.proj 0
  let F : LocallyConstant (Lat p (Fin 2)) ℂ_[p] :=
    ⟨fun x => if padicDigits 2 (x 0) = 1 then 1 else 0,
      ((isLocallyConstant_padicDigits 2).comp_continuous (continuous_apply 0)).comp
        (fun a => if a = 1 then (1 : ℂ_[p]) else 0)⟩
  have hFlev : Lev p F 2 := by
    intro x y h
    show (if padicDigits 2 (x 0) = 1 then (1 : ℂ_[p]) else 0) = if padicDigits 2 (y 0) = 1 then 1 else 0
    rw [(padicDigits_eq_iff 2 (x 0) (y 0)).2 (h 0)]
  have hdg1 : padicDigits (p := p) 2 1 = 1 := by
    have := padicDigits_natCast_of_lt (p := p) 2 1 hr; simpa using this
  have hiff : ∀ z : ℤ_[p], padicDigits 2 z = 1 ↔ ‖z - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun z => by
    have := padicDigits_eq_iff (p := p) 2 z 1
    rw [hdg1] at this
    simpa using this
  refine ⟨haarDistribution, Φ, {u, u'}, u, u', s, s', ?_, ?_, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, fun x => ?_, fun x => rfl,
    fun x => ?_, ⟨0, fun n a f hf => ?_⟩, fun ψ h0 hm => H_char ψ h0 hm,
    fun f S hS => H_rat f (rat_ind f S hS),
    haarDistribution_invariant _ (preservesCongruences_triangularEigenformMap _ _ _ (norm_U2 _ hU) (norm_U2 _ hU')),
    fun b hb => haarDistribution_invariant _ (iso_scale (fun _ => b) (fun _ => norm_U2 b hb)), F, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hU
    · rw [Finset.mem_singleton.1 hv]; exact hU'
  · rw [Finset.prod_pair hne]
    ext x i
    fin_cases i <;> simp [Φ, Module.End.mul_apply, Module.algebraMap_end_apply] <;> ring
  · rw [hu, hu', add_sub_cancel_left, PadicInt.norm_p_pow]
  · simp only [s, Φ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_proj,
      Function.eval, smul_eq_mul, triangularEigenformMap_apply_zero, T_1]
    rw [hu, hK']; ring
  · simp only [s, s', LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_proj,
      Function.eval, smul_eq_mul, add_sub_cancel_left, norm_mul, PadicInt.norm_p_pow]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  · have := norm_haarDistribution_le f n (cell_lev f n a hf) (forall_norm_indicator_le_one f _ hf)
    simpa [Fintype.card_fin, mul_comm] using this
  · intro x
    constructor
    · intro hx
      show (if padicDigits 2 (x 0) = 1 then (1 : ℂ_[p]) else 0) = 1
      rw [if_pos ((hiff (x 0)).2 hx)]
    · intro hx
      show (if padicDigits 2 (x 0) = 1 then (1 : ℂ_[p]) else 0) = 0
      rw [if_neg]
      intro h
      apply hx
      exact (hiff (x 0)).1 h
  · rw [haarDistribution_eq_levelAverage F 2 hFlev, levelAverage]
    have hsum : ∑ a : Fin 2 → Fin (p ^ 2), F (latticeResidueLift 2 a) =
        ∑ a : Fin 2 → Fin (p ^ 2), (if ((a 0 : Fin (p ^ 2)) : ℕ) = 1 then (1 : ℂ_[p]) else 0) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      show (if padicDigits 2 (((a 0 : ℕ) : ℤ_[p])) = 1 then (1 : ℂ_[p]) else 0) = _
      rw [padicDigits_natCast_of_lt 2 _ (a 0).2]
    rw [hsum, sum_ite_fst_eq_one_eq_sq hr, norm_mul, norm_inv, norm_pow, norm_pow, padicComplex_norm_prime₃]
    simp only [Fintype.card_fin]
    rw [show 2 * 2 = 2 + 2 by rfl, pow_add, mul_inv, mul_assoc, inv_pow, inv_inv]
    rw [mul_inv_cancel₀ (pow_ne_zero _ hp0.ne'), mul_one]

theorem sharpMassBound_counterexample : SharpMassBoundFailsWithoutFreeness p := by
  intro K κ N hκ hK hN
  obtain ⟨μ, Φ, S, u, u', s, s', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, f, hf,
    hμf⟩ := L4C_Inst (p := p) K κ hκ hK
  refine ⟨μ, Φ, S, u, u', s, s', h1, h2, h3, h4, h5, h6, h7, h8, fun g => by simp, h9, h10, h11,
    h12, h13, f, hf, ?_⟩
  rw [hμf]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hc : Nat.card (Multiplicative (ZMod (p ^ N))) = p ^ N := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [hc, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, ← div_eq_mul_inv,
    div_lt_iff₀ (by positivity), ← pow_add]
  exact pow_lt_pow_right₀ hp1 (by omega)

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
