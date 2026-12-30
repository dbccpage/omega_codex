import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.FixedVector
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Growth
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Scalar

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

open Topology

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {V : Family p Φ.group}
  {θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}

open IsUltrametricDist in
theorem norm_pow_sub_one_eq {x : PadicAlgCl p} (hx : ‖x - 1‖ < (p : ℝ)⁻¹) (j : ℕ) :
    ‖x ^ j - 1‖ = ‖(j : ℚ_[p])‖ * ‖x - 1‖ := by
  have hp : p.Prime := Fact.out
  have hx₁ : ‖x‖ ≤ 1 := by
    simpa [hx.le.trans p.cast_inv_le_one] using norm_add_one_le_max_norm_one (x - 1)
  have le {a b : ℕ} : ‖(x ^ a) ^ b - 1‖ ≤ ‖x - 1‖ := by
    rw [← pow_mul, ← geom_sum_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) <| norm_sum_le_of_forall_le_of_nonneg zero_le_one
      fun i _ => norm_pow x i ▸ pow_le_one₀ (norm_nonneg x) hx₁
  induction j using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul q j hq ih =>
    have hpq : (p : ℝ)⁻¹ ≤ ‖(q : ℚ_[p])‖ := by
      obtain rfl | hne := eq_or_ne p q
      · exact Padic.norm_p.ge
      · exact Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp hq).2 hne) ▸ p.cast_inv_le_one
    have cast : ‖(q : PadicAlgCl p)‖ = ‖(q : ℚ_[p])‖ := by rw [← PadicAlgCl.norm_extends, map_natCast]
    have lt : ‖∑ i ∈ Finset.range q, ((x ^ j) ^ i - 1)‖ < ‖(q : PadicAlgCl p)‖ :=
      (norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ => le).trans_lt (cast ▸ hx.trans_le hpq)
    have sum : ‖∑ i ∈ Finset.range q, (x ^ j) ^ i‖ = ‖(q : ℚ_[p])‖ := by
      simpa [cast] using (norm_add_eq_max_of_norm_ne_norm lt.ne).trans (max_eq_right lt.le)
    rw [pow_mul', ← geom_sum_mul, norm_mul, sum, ih, Nat.cast_mul, norm_mul, mul_assoc]

theorem IsTwist.exists_norm_memberTrace_sub_le (hV : IsTwist ρ Φ V) (h : Setting ρ Φ)
    (hθ : IsOpen (θ.ker : Set Φ.kernel)) {v : Φ.kernel →ₜ* Multiplicative ℤ_[p]} (hv : v ≠ 1) {e : Φ.group}
    (he : e ∈ fixer v) {ε : ℝ} (hε : 0 < ε) : ∃ j : ℕ, 0 < j ∧
      ‖memberTrace V θ 1 (e ^ j) - memberTrace (homologyTrace p) θ 1 (e ^ j)‖ ≤ ε * ‖(j : ℚ_[p])‖ := by
  obtain ⟨N, _, hN, hNθ⟩ := exists_normal_le hθ
  have := Subgroup.quotient_finite_of_isOpen _ hN.isOpen
  have := Fintype.ofFinite (Φ.kernel ⧸ N.subgroupOf Φ.kernel)
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (‖(N.relIndex Φ.kernel : PadicAlgCl p)⁻¹‖ *
    ∑ x : Φ.kernel ⧸ N.subgroupOf Φ.kernel, ‖(θ x.out).trace‖)
  obtain ⟨j, hj, hjδ⟩ := growthStep h V hV v hv e he N hN δ hδ
  refine ⟨j, hj, le_trans ?_ (mul_le_mul_of_nonneg_right hδε.le (norm_nonneg _))⟩
  rw [hV.memberTrace_eq_pairing hN hNθ, (isIntegralOn_homologyTrace h).memberTrace_eq_pairing hN hNθ]
  simp only [pairing, finsum_eq_sum_of_fintype, mul_one, ← mul_sub, ← Finset.sum_sub_distrib, mul_assoc,
    Finset.sum_mul]
  exact norm_mul_le_of_le le_rfl (norm_sum_le_of_le _ fun x _ => norm_mul_le_of_le le_rfl (hjδ _ x.out.2))

theorem orderStep (h : Setting ρ Φ) : OrderStep ρ Φ := by
  intro V hV n θ hθ a ha
  have : NeZero n := .of_gt hθ.one_lt
  have hW := isIntegralOn_homologyTrace h
  obtain ⟨ω, hω⟩ := scalarStep h V hV n θ hθ
  refine ⟨ω ⟨a, ha⟩, ?_, hω ⟨a, ha⟩⟩
  set s := memberTrace V θ 1
  set t := memberTrace (homologyTrace p) θ 1
  have ratio (b : intertwiners θ) (hb : b.1.1 ∈ fixer θ) : s b.1.1 = ω b * t b.1.1 := by
    obtain ⟨z, hz⟩ := Burnside.exists_eq_smul_one (a := b.1.2.1) hθ.span <|
      Set.forall_mem_range.2 fun x => by rw [← b.2 x, hb x]
    have := hω b
    rw [hz, memberTrace_smul, memberTrace_smul, mul_left_comm] at this
    exact mul_left_cancel₀ (left_ne_zero_of_smul (hz ▸ b.1.2.ne_zero)) this
  have ht₁ : 0 < ‖t 1‖ := by
    obtain ⟨r, -, hr⟩ := hθ.irreducible
    rw [norm_pos_iff, show t 1 = _ from hr 1, map_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_ne_zero]
    exact mul_ne_zero (by have := h.genus; omega) (NeZero.ne n)
  have hs₁ : s 1 = t 1 := by simpa using ratio 1 (one_mem _)
  have hs : Continuous s := hV.continuous_memberTrace hθ.isOpen 1
  have ht : Continuous t := hW.continuous_memberTrace hθ.isOpen 1
  obtain ⟨U, hU⟩ : ∃ U : OpenNormalSubgroup Φ.group, ∀ c ∈ U,
      c ∈ fixer θ ∧ ‖t 1‖ / 2 < ‖t c‖ ∧ ‖s c - t c‖ < (p : ℝ)⁻¹ * ‖t c‖ :=
    FixedVector.exists_subgroup <| ((isOpen_fixer hθ.isOpen).eventually_mem (one_mem _)).and <|
      (continuousAt_const.eventually_lt ht.norm.continuousAt (half_lt_self ht₁)).and <|
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [hs₁, ht₁, NeZero.pos p])
  have norm (b : intertwiners θ) (hb : b.1.1 ∈ U) : ‖s b.1.1 - t b.1.1‖ = ‖ω b - 1‖ * ‖t b.1.1‖ := by
    rw [ratio b (hU _ hb).1, ← sub_one_mul, norm_mul]
  have eq_one (b : intertwiners θ) (hb : b.1.1 ∈ U) (v : Φ.kernel →ₜ* Multiplicative ℤ_[p]) (hv : v ≠ 1)
      (hbv : b.1.1 ∈ fixer v) : ω b = 1 := by
    by_contra hne
    have pos := norm_sub_pos_iff.2 hne
    obtain ⟨j, hj, hle⟩ := hV.exists_norm_memberTrace_sub_le h hθ.isOpen hv hbv (mul_pos pos (half_pos ht₁))
    have hj : 0 < ‖(j : ℚ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hj.ne')
    have hbj : (b ^ j).1.1 ∈ U := pow_mem hb j
    replace hle := (norm _ hbj).ge.trans hle
    rw [map_pow, norm_pow_sub_one_eq (lt_of_mul_lt_mul_right (norm b hb ▸ (hU _ hb).2.2) (norm_nonneg _))]
      at hle
    linarith [mul_lt_mul_of_pos_left (hU _ hbj).2.1 (mul_pos hj pos)]
  obtain ⟨k, hk, b, hb, hba⟩ := exists_pow_mem_of_fixer h U
    (Z := ω.ker.map ((MonoidHom.fst _ _).comp (intertwiners θ).subtype))
    (fun c hc v hv hcv => ⟨fixerToIntertwiners θ ⟨c, (hU c hc).1⟩, eq_one _ hc v hv hcv, rfl⟩) a.1
  have one : (b⁻¹ * ⟨a, ha⟩ ^ k).1.1 = 1 := inv_mul_eq_one.2 hba
  have := ratio _ (one ▸ one_mem _)
  rw [one, hs₁, map_mul, show ω b⁻¹ = 1 from ω.ker.inv_mem hb, one_mul, map_pow] at this
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk.bot_lt, (right_eq_mul₀ (norm_pos_iff.1 ht₁)).1 this⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
