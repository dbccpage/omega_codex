import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.LogarithmicDerivative

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n} {p : ℕ} [Fact p.Prime]

theorem padicComplex_norm_algebraMap₃ (x : ℚ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] x‖ = ‖x‖ := norm_algebraMap' _ x

theorem padicComplex_norm_prime₁₂ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), padicComplex_norm_algebraMap₃, Padic.norm_p]

theorem inv_prime_lt_one₅ : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem nonpos_of_le_mul_inv_prime_pow {a D : ℝ} (h : ∀ ν : ℕ, a ≤ D * (p : ℝ)⁻¹ ^ ν) : a ≤ 0 := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_prime_lt_one₅ (p := p))).const_mul D
  rw [mul_zero] at this
  exact ge_of_tendsto' this h

theorem exists_linear_near (z : (Fin n → ℚ) → ℂ_[p]) {C : ℝ}
    (h : ∀ x y, ‖z (x + y) - z x - z y‖ ≤ C) :
    ∃ t : Fin n → ℂ_[p], ∀ x, ‖z x - ∑ a, t a * (x a : ℂ_[p])‖ ≤ C := by
  have p0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hm : ∀ (a : ℕ) x, ‖z ((a : ℚ) • x) - a * z x‖ ≤ C := by
    intro a x
    induction a with
    | zero => simpa using h 0 0
    | succ a ih =>
      have e : z (((a + 1 : ℕ) : ℚ) • x) - ((a + 1 : ℕ) : ℂ_[p]) * z x
          = (z ((a : ℚ) • x + x) - z ((a : ℚ) • x) - z x) + (z ((a : ℚ) • x) - a * z x) := by
        push_cast; rw [add_smul, one_smul]; ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h _ _) ih)
  let u : (Fin n → ℚ) → ℕ → ℂ_[p] := fun x ν => (p : ℂ_[p]) ^ ν * z (((p : ℚ) ^ ν)⁻¹ • x)
  have cau : ∀ x, CauchySeq (u x) := fun x => by
    refine cauchySeq_of_le_geometric (p : ℝ)⁻¹ C inv_prime_lt_one₅ fun ν => ?_
    have k := hm p (((p : ℚ) ^ (ν + 1))⁻¹ • x)
    rw [smul_smul, show (p : ℚ) * ((p : ℚ) ^ (ν + 1))⁻¹ = ((p : ℚ) ^ ν)⁻¹ by field_simp; ring] at k
    have e : u x ν - u x (ν + 1) = (p : ℂ_[p]) ^ ν *
        (z (((p : ℚ) ^ ν)⁻¹ • x) - p * z (((p : ℚ) ^ (ν + 1))⁻¹ • x)) := by
      simp only [u]; ring
    rw [dist_eq_norm, e, norm_mul, norm_pow, padicComplex_norm_prime₁₂, mul_comm]
    exact mul_le_mul_of_nonneg_right k (by positivity)
  choose f hf using fun x => cauchySeq_tendsto_of_complete (cau x)
  have near : ∀ x, ‖z x - f x‖ ≤ C := fun x => by
    refine le_of_tendsto' ((hf x).const_sub (z x)).norm fun ν => ?_
    have k := hm (p ^ ν) (((p : ℚ) ^ ν)⁻¹ • x)
    push_cast at k
    rwa [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ p0), one_smul] at k
  have add : ∀ x y, f (x + y) = f x + f y := fun x y => by
    have t1 := (((hf (x + y)).sub (hf x)).sub (hf y)).norm
    have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_prime_lt_one₅ (p := p))).const_mul C
    rw [mul_zero] at t2
    have := le_of_tendsto_of_tendsto' t1 t2 fun ν => by
      simp only [u]
      rw [← mul_sub, ← mul_sub, smul_add, norm_mul, norm_pow, padicComplex_norm_prime₁₂, mul_comm]
      exact mul_le_mul_of_nonneg_right (h _ _) (by positivity)
    rw [norm_le_zero_iff] at this
    linear_combination this
  let L := AddMonoidHom.mk' f add
  refine ⟨fun a => L fun j => if a = j then 1 else 0, fun x => ?_⟩
  have e : f x = ∑ a, (L fun j => if a = j then 1 else 0) * (x a : ℂ_[p]) := by
    change L x = _
    conv_lhs => rw [pi_eq_sum_univ x, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := map_ratCast_smul L ℚ ℂ_[p] (x a) fun j => if a = j then 1 else 0
    rw [Rat.cast_id, smul_eq_mul, mul_comm] at this
    exact this
  rw [← e]
  exact near x

theorem exists_common_denominator_ratVector (x : Fin n → ℚ) : ∃ (N : ℕ) (m : Fin n → ℤ), N ≠ 0 ∧ (fun i => (x i : ℂ)) = rq N m := by
  classical
  refine ⟨∏ i, (x i).den, fun i => (x i).num * (∏ j ∈ Finset.univ.erase i, (x j).den : ℕ),
    Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_ne_zero, funext fun i => ?_⟩
  have h0 : ((∏ j ∈ Finset.univ.erase i, (x j).den : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_ne_zero)
  simp only [rq]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
    mul_div_mul_right _ _ h0, Rat.cast_def]

theorem thetaSystem_padic_norm_two_sided_bound (T : ThetaSystem₂ X g ι) (κ : ℂ ≃+* ℂ_[p]) : ∃ A : ℝ, ∀ (N : ℕ) m, N ≠ 0 →
    ‖fun i => κ (T.Y i (rq N m) 0)‖ ≤ A ∧ 1 ≤ A * ‖fun i => κ (T.Y i (rq N m) 0)‖ := by
  obtain ⟨j, hj⟩ := T.nz 0
  obtain ⟨A, hA, h⟩ := exists_duplication_norm_comparison (fun x i => κ (T.Y i x 0)) (fun x => x + x)
    (fun i q => κ (T.Nu i q)) (fun i a b c d => κ (T.B i j a b c d / T.Y j 0 0))
    (fun x i => by
      have := congrArg κ (T.null i x 0)
      simpa using this)
    (fun x i => by
      have := T.fe i j x x 0 0
      simp only [sub_self, add_zero] at this
      rw [← eq_div_iff hj] at this
      rw [this]
      simp only [Finset.sum_div, map_sum, ← map_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg κ ?_
      ring)
  refine ⟨A, fun N m hN => ?_⟩
  refine two_sided_bound_of_finite_range_of_pow_four (fun m : Fin n → ℤ => ‖fun i => κ (T.Y i (rq N m) 0)‖) (fun m => m + m) hA ?_ ?_
    (fun m => by rw [rationalVector_add_numerator]; exact h _) m
  · haveI : NeZero (8 * N ^ 2) := ⟨mul_ne_zero (by norm_num) (pow_ne_zero 2 hN)⟩
    refine (Set.finite_range fun c : Fin n → ZMod (8 * N ^ 2) =>
      ‖fun i => κ (T.Y i (rq N fun a => ((c a).val : ℤ)) 0)‖).subset ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨fun a => (m a : ZMod (8 * N ^ 2)), ?_⟩
    have e : (fun a => (((m a : ZMod (8 * N ^ 2))).val : ℤ))
        = m + (8 * N ^ 2) • fun a => -(m a / ((8 * N ^ 2 : ℕ) : ℤ)) := by
      funext a
      rw [ZMod.val_intCast, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Int.emod_def]
      ring
    simp only [e, T.periodic hN]
  · intro m
    obtain ⟨i, hi⟩ := T.nz (rq N m)
    refine norm_pos_iff.2 fun e => hi ?_
    simpa using congrFun e i

theorem ThetaSystem₂.exists_lin (T : ThetaSystem₂ X g ι) (κ : ℂ ≃+* ℂ_[p]) : ∃ t C, T.Lin κ t C := by
  haveI : Nonempty ι := ⟨T.o⟩
  obtain ⟨A, hA⟩ := thetaSystem_padic_norm_two_sided_bound T κ
  let c : (Fin n → ℚ) → Fin n → ℂ := fun x i => x i
  have ca : ∀ x x', c (x + x') = c x + c x' := fun x x' => by funext i; simp [c]
  have cs : ∀ x x', c (x - x') = c x - c x' := fun x x' => by funext i; simp [c]
  have hA' : ∀ x, ‖fun i => κ (T.Y i (c x) 0)‖ ≤ A ∧ 1 ≤ A * ‖fun i => κ (T.Y i (c x) 0)‖ := fun x => by
    obtain ⟨N, m, hN, e⟩ := exists_common_denominator_ratVector x
    simp only [c, e]
    exact hA N m hN
  have key : ∀ k, ∃ (t : Fin n → ℂ_[p]) (C : ℝ), ∀ x i,
      ‖κ (pd k (T.Y i (c x)) 0) - (∑ a, t a * (x a : ℂ_[p])) * κ (T.Y i (c x) 0)‖ ≤ C := fun k => by
    obtain ⟨z, C, h₁, h₂⟩ := exists_quasi_additive_logDerivative (fun x i => κ (T.Y i (c x) 0))
      (fun x i => κ (pd k (T.Y i (c x)) 0)) (fun i j a b => κ (T.W k i j a b))
      (fun i j a b r s => κ (T.B i j a b r s)) hA'
      (fun x i j => by simpa using congrArg κ (T.wr k i j (c x) 0))
      (fun x x' i j => by
        rw [ca, cs]; simpa using congrArg κ (T.fe i j (c x) (c x') 0 0))
      (fun x x' i j => by
        rw [ca, cs]; simpa [map_ofNat] using congrArg κ (T.partialDeriv_additionFormula k i j (c x) (c x')))
    obtain ⟨t, ht⟩ := exists_linear_near z h₁
    refine ⟨t, C + C * A, fun x i => ?_⟩
    have e : κ (pd k (T.Y i (c x)) 0) - (∑ a, t a * (x a : ℂ_[p])) * κ (T.Y i (c x) 0)
        = (κ (pd k (T.Y i (c x)) 0) - z x * κ (T.Y i (c x) 0))
          + (z x - ∑ a, t a * (x a : ℂ_[p])) * κ (T.Y i (c x) 0) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (h₂ x i) ?_)
    rw [norm_mul]
    exact mul_le_mul (ht x) ((norm_le_pi_norm (fun i => κ (T.Y i (c x) 0)) i).trans (hA' x).1)
      (norm_nonneg _) ((norm_nonneg _).trans (ht x))
  choose t C h using key
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨of fun k a => κ.symm (t k a), max A D, fun N m hN => ⟨?_, fun i => ⟨?_, fun k => ?_⟩⟩⟩
  · obtain ⟨j, hj⟩ := exists_pi_norm_eq_norm_apply fun i => κ (T.Y i (rq N m) 0)
    refine ⟨j, (hA N m hN).2.trans ?_⟩
    rw [hj]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · exact ((norm_le_pi_norm (fun i => κ (T.Y i (rq N m) 0)) i).trans (hA N m hN).1).trans
      (le_max_left _ _)
  · have k1 := h k (fun a => (m a : ℚ) / N) i
    have e : c (fun a => (m a : ℚ) / N) = rq N m := by funext a; simp [c, rq]
    rw [e] at k1
    refine le_trans (le_of_eq ?_) ((k1.trans (hD ⟨k, rfl⟩)).trans (le_max_right _ _))
    simp [mulVec, dotProduct, rq]

theorem ThetaSystem₂.Lin.equiv {T : ThetaSystem₂ X g ι} {κ : ℂ ≃+* ℂ_[p]} {t C} (h : T.Lin κ t C) {γ : ℂ ≃ₐ[K] ℂ}
    (iso : ∀ x, ‖κ (γ x)‖ = ‖κ x‖) {R : Mat ℚ_[p] n} (hR : Lim X p γ R) :
    t.map (fun x => κ (γ x)) = t.map κ * R.map (algebraMap ℚ_[p] ℂ_[p]) := by
  obtain ⟨R₀, rfl, hR⟩ := hR
  ext k a
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine nonpos_of_le_mul_inv_prime_pow (p := p) (D := C * (C + C) + ∑ b, ‖κ (t k b)‖) fun ν => ?_
  have hN : p ^ ν ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have p0 : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨U, hU, law⟩ := T.law γ _ hN
  obtain ⟨⟨j, hj⟩, h₂⟩ := h _ (U *ᵥ Pi.single a 1) hN
  have h₂ := (h₂ j).2 k
  have h₁ := ((h _ (Pi.single a 1) hN).2 j).2 k
  have C0 : 0 ≤ C := (norm_nonneg _).trans h₁
  rw [← iso, map_sub, map_mul, T.law_deriv γ hN law, law] at h₁
  rw [map_sub, map_mul] at h₁ h₂
  have e₁ : κ (γ ((t *ᵥ rq (p ^ ν) (Pi.single a 1)) k)) = κ (γ (t k a)) / (p : ℂ_[p]) ^ ν := by
    have : (t *ᵥ rq (p ^ ν) (Pi.single a 1)) k = t k a / (p : ℂ) ^ ν := by
      simp only [mulVec, dotProduct, rq]
      rw [Finset.sum_eq_single a]
      · simp [div_eq_mul_inv]
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · simp
    simp [this]
  have e₂ : κ ((t *ᵥ rq (p ^ ν) (U *ᵥ Pi.single a 1)) k)
      = (∑ b, κ (t k b) * (U b a : ℂ_[p])) / (p : ℂ_[p]) ^ ν := by
    rw [mulVec_single_one]
    simp [mulVec, dotProduct, rq, Finset.sum_div, mul_div_assoc]
  rw [e₁] at h₁
  rw [e₂] at h₂
  set y := κ (T.Y j (rq (p ^ ν) (U *ᵥ Pi.single a 1)) 0)
  set δ := (κ (γ (t k a)) - ∑ b, κ (t k b) * (U b a : ℂ_[p])) / (p : ℂ_[p]) ^ ν with hδ
  have h₃ : ‖δ‖ * ‖y‖ ≤ C + C := by
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add h₂ h₁))
    rw [← norm_mul, hδ]; congr 1; ring
  have h₄ : ‖δ‖ ≤ C * (C + C) := by nlinarith [norm_nonneg δ, norm_nonneg y]
  have h₅ : ∀ b, ‖(U b a : ℂ_[p]) - algebraMap ℚ_[p] ℂ_[p] (R₀ b a)‖ ≤ (p : ℝ)⁻¹ ^ ν := fun b => by
    have m : (U b a : ℤ_[p]) - R₀ b a ∈ Ideal.span {(p : ℤ_[p]) ^ ν} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_intCast, sub_eq_zero]
      exact congrFun (congrFun (hU.trans (hR ν).symm) b) a
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, _root_.zpow_neg, zpow_natCast, ← inv_pow] at m
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, padicComplex_norm_algebraMap₃]
    refine le_trans (le_of_eq ?_) m
    rw [PadicInt.norm_def]; push_cast; rfl
  have e : (t.map fun x => κ (γ x)) k a
      - (t.map κ * (R₀.map ((↑) : ℤ_[p] → ℚ_[p])).map (algebraMap ℚ_[p] ℂ_[p])) k a
      = δ * (p : ℂ_[p]) ^ ν
        + ∑ b, κ (t k b) * ((U b a : ℂ_[p]) - algebraMap ℚ_[p] ℂ_[p] (R₀ b a)) := by
    rw [hδ, div_mul_cancel₀ _ (pow_ne_zero _ p0)]
    simp only [_root_.mul_sub, Finset.sum_sub_distrib]
    rw [sub_add_sub_cancel, Matrix.mul_apply]
    rfl
  rw [e, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le_of_le _ fun b _ => ?_))
  · rw [norm_mul, norm_pow, padicComplex_norm_prime₁₂]
    exact mul_le_mul_of_nonneg_right h₄ (by positivity)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h₅ b) (norm_nonneg _)

end MumfordTateTateForms
