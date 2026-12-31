import Gln.AnabelianGeometry.TeichmullerForms.Siegel.RiemannRelations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology Series

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

variable {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ}

namespace Series
variable {Q N : ℕ} [NeZero Q]

theorem sum_testFunction_option (hQ : Q = p ^ N) {ε : ℚ_[p]} (hε : ‖ε‖ = 1) (a a' : ℚ_[p])
    (b x : Option (Fin Q) → ℚ_[p]) :
    ∑ j : ZMod Q, testFunction ψ (·.elim (a + ε * (j.val / Q)) fun _ => a' - ε * (j.val / Q)) b x =
      if ‖Q * (x none - a)‖ ≤ 1 ∧ ∀ i, ‖x (some i) + x none - (a + a')‖ ≤ 1 then ψ (x ⬝ᵥ b) else 0 := by
  have h0 : (Q : ℚ_[p]) ≠ 0 := NeZero.ne _
  have h1 : ε ≠ 0 := by rintro rfl; simp at hε
  have hn (t : ℚ_[p]) : ‖t‖ = ‖t / ε‖ := by simp [hε]
  rw [ite_and, hn, ← sum_residues hQ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ite_and, show (Q * (x none - a) / ε - j.val) / Q = (x none - (a + ε * (j.val / Q))) / ε by
    field_simp; ring, ← hn]
  refine if_congr (Option.forall.trans (and_congr_right fun h => forall_congr' fun i => ?_)) rfl rfl
  exact (integral_congr (integral_of_eq h (by simp only [Option.elim]; ring))).symm

theorem schroeter (hψ : IsUnramifiedChar ψ) {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n)
    (hQ : Q = p ^ N) (a b a' b' : n → ℚ_[p]) :
    ∑ j : n → ZMod Q, withChar ψ (standardTheta ψ ((Q : ℂ) • τ)) (fun i => a' i - (j i).val / Q)
        ((Q : ℚ_[p]) • b') * withChar ψ (standardTheta ψ τ) (fun i => a i + (j i).val / Q) b ^ Q =
      ∑ j : n → ZMod Q, withChar ψ (standardTheta ψ ((Q : ℂ) • τ)) (fun i => a i + (j i).val / Q)
        ((Q : ℚ_[p]) • b) * withChar ψ (standardTheta ψ τ) (fun i => a' i - (j i).val / Q) b' ^ Q := by
  have h0 : (Q : ℚ_[p]) ≠ 0 := NeZero.ne _
  have := relation_of_reflection (ι := Option (Fin Q)) (K := ZMod Q) (L := ZMod Q) hψ hτ
    (·.elim Q fun _ => 1) (by simp [Option.forall, NeZero.pos]) (·.elim (-1) fun _ => 1) hQ
    (by simp [two_mul]) (fun _ _ => 1)
    (fun m j => (·.elim (a' m + -1 * (j.val / Q)) fun _ => a m - -1 * (j.val / Q)))
    (fun m _ => (·.elim (Q * b' m) fun _ => b m)) (fun _ _ => 1)
    (fun m j => (·.elim (a m + 1 * (j.val / Q)) fun _ => a' m - 1 * (j.val / Q)))
    (fun m _ => (·.elim (Q * b m) fun _ => b' m)) fun m x => ?_
  · simpa [← sub_eq_add_neg, Pi.smul_def] using this
  simp only [one_mul (M := ℂ)]
  rw [sum_testFunction_option hQ (by simp), sum_testFunction_option hQ (by simp)]
  simp only [dotProduct, Fintype.sum_option, Option.elim, Int.cast_neg, Int.cast_one, Nat.cast_one, one_mul,
    neg_mul, sub_neg_eq_add, sub_add_add_cancel, add_comm (a' m), ← Finset.sum_mul,
    Finset.sum_sub_distrib, Fin.sum_const, nsmul_eq_mul]
  refine if_congr (and_congr_left fun h => ?_) (congrArg ψ (by field_simp; ring)) rfl
  rw [← norm_neg]
  refine (integral_congr (integral_of_eq (integral_sum h) ?_)).symm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Fin.sum_const, nsmul_eq_mul]
  field_simp
  ring

variable {K : Type} [Field K] {ι : K →+* ℂ} {ψ : ℚ_[p] → K} {ϑ : (n ⊕ n → ℚ_[p]) → K}
variable {M F : Type*} [CommMonoid M] [FunLike F K M] [MonoidHomClass F K M]

theorem exists_sum_eq (h : IsThetaNull (ι ∘ ψ) (ι ∘ ϑ)) (v : F) (hv : ∀ x, IsOfFinOrder x → v x = 1) {l : ℕ}
    (hQ : Q = p ^ (2 * l)) (y z : n ⊕ n → ℚ_[p]) : ∃ f : (n → ZMod Q × ZMod Q) → K,
      v Q ^ Fintype.card n * (v (ϑ z) * v (ϑ y) ^ Q) = v (∑ k, f k) ∧ ∀ k, ∃ t, ‖t‖ ≤ 1 ∧
        v (f k) = v (ϑ ((p ^ l : ℚ_[p]) • y + (p ^ l : ℚ_[p])⁻¹ • t)) *
          v (ϑ ((p ^ l : ℚ_[p])⁻¹ • z + (Q : ℚ_[p])⁻¹ • -t)) ^ Q := by
  replace hv (t : ℚ_[p]) : v (ψ t) = 1 := hv _ <|
    (Function.Injective.isOfFinOrder_iff (f := ι.toMonoidHom) ι.injective).1 (h.isUnramifiedChar.isOfFinOrder t)
  have H := h.riemann_reflection (ι := Option (Fin Q)) (·.elim (-p ^ l) fun _ => 1) hQ
    (by simp [hQ]; ring) (fun i m => -i.elim z (fun _ => y) (.inr m)) fun i m => i.elim z (fun _ => y) (.inl m)
  rw [← map_natCast ι Q] at H
  simp only [withChar, Function.comp_apply, ← map_mul ι, ← map_prod ι, ← map_sum ι, ← map_pow ι] at H
  have hy (y : n ⊕ n → ℚ_[p]) : Sum.elim (fun m => y (.inl m)) (-fun m => -y (.inr m)) = y := by
    ext (m | m) <;> simp
  refine ⟨_, .trans (by simp [hv, hy]) (congrArg v (ι.injective H)), fun k =>
    ⟨Sum.elim (fun m => (k m).2.val) fun m => -(k m).1.val, ?_, ?_⟩⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (Sum.forall.2 ⟨fun m => integral_natCast _, fun m => ?_⟩)
    exact (norm_neg _).trans_le (integral_natCast _)
  have h0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have hQ' : (Q : ℚ_[p]) = (p ^ l) ^ 2 := by rw [hQ]; push_cast; ring
  simp only [map_mul, map_prod, hv, Finset.prod_const_one, one_mul, Fintype.prod_option,
    Fintype.sum_option, Option.elim, Fin.prod_const, Fin.sum_const, map_pow, nsmul_eq_mul, hQ']
  refine congrArg₂ (fun s t => v (ϑ s) * v (ϑ t) ^ Q) ?_ ?_ <;> ext (m | m) <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] <;>
    push_cast <;> field_simp <;> ring

omit [DecidableEq n] in
theorem finite_image_closedBall {X : Type*} {f : (n → ℚ_[p]) → X} (hf : IsLocallyConstant f)
    (r : ℝ) : (f '' Metric.closedBall 0 r).Finite := by
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : n → ℚ_[p]) r)
  rw [Set.image_eq_range]
  exact (hf.comp_continuous continuous_subtype_val).range_finite

theorem exists_max_sum_eq [LinearOrder M] (h : IsThetaNull (ι ∘ ψ) (ι ∘ ϑ)) (v : F)
    (hv : ∀ x, IsOfFinOrder x → v x = 1) {j l : ℕ} (hQ : Q = p ^ (2 * l)) (y : n ⊕ n → ℚ_[p])
    {z : n ⊕ n → ℚ_[p]} (hz : ‖z‖ ≤ p ^ (j + l)) : ∃ x, v (ϑ y) ≤ v (ϑ x) ∧ v (ϑ z) ≤ v (ϑ x) ∧
      ∃ f : (n → ZMod Q × ZMod Q) → K,
        v p ^ (2 * l * Fintype.card n) * v (ϑ x) ^ (Q - 1) * v (ϑ z) * v (ϑ x) = v (∑ k, f k) ∧
        ∀ k, ∃ w w', v (f k) = v (ϑ w) * v (ϑ w') ^ Q ∧ v (ϑ w) ≤ v (ϑ x) ∧ ‖w'‖ ≤ p ^ (j + 2 * l) := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (NeZero.pos p)
  obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ := Set.exists_max_image _ v
    (finite_image_closedBall ((Weyl.locallyConstant h).desc ϑ ι ι.injective) (max ‖y‖ (p ^ (j + l))))
    ⟨_, y, by simp, rfl⟩
  simp only [Set.forall_mem_image, mem_closedBall_zero_iff] at hx hmax
  obtain ⟨f, hf, hk⟩ := exists_sum_eq h v hv hQ x z
  refine ⟨x, hmax (le_max_left _ _), hmax (le_max_of_le_right hz), f, ?_, fun k => ?_⟩
  · rw [← hf, ← pow_sub_one_mul (NeZero.ne Q) (v (ϑ x)), show v Q = v p ^ (2 * l) by simp [hQ], ← pow_mul]
    ac_rfl
  have hinv (k : ℕ) (t : n ⊕ n → ℚ_[p]) : ‖(p ^ k : ℚ_[p])⁻¹ • t‖ = p ^ k * ‖t‖ := by simp [norm_smul]
  have hle {t : n ⊕ n → ℚ_[p]} (ht : ‖t‖ ≤ 1) (k : ℕ) : ‖(p ^ k : ℚ_[p])⁻¹ • t‖ ≤ p ^ (j + k) := by
    rw [hinv]
    exact (mul_le_of_le_one_right (by positivity) ht).trans (pow_le_pow_right₀ hp (by omega))
  obtain ⟨t, ht, hk⟩ := hk k
  refine ⟨_, _, hk, hmax ?_, ?_⟩ <;> refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_smul, ← Nat.cast_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (integral_natCast _)).trans hx
  · exact le_max_of_le_right (hle ht l)
  · rw [hinv]
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by ring)
  · rw [hQ, Nat.cast_pow]
    exact hle (by rwa [norm_neg]) _

theorem pow_mul_le_mul (h : IsThetaNull (ι ∘ ψ) (ι ∘ ϑ)) (v : AbsoluteValue K ℝ) {j l : ℕ} {m C : ℝ}
    (hQ : Q = p ^ (2 * l))
    (hC : ∀ (f : (n → ZMod Q × ZMod Q) → K) (B : ℝ), (∀ k, v (f k) ≤ B) → v (∑ k, f k) ≤ C * B)
    (hm : ∀ w, ‖w‖ ≤ p ^ (j + 2 * l) → v (ϑ w) ≤ m) (y : n ⊕ n → ℚ_[p]) {z : n ⊕ n → ℚ_[p]}
    (hz : ‖z‖ ≤ p ^ (j + l)) :
    v p ^ (2 * l * Fintype.card n) * v (ϑ y) ^ (Q - 1) * v (ϑ z) ≤ C * m ^ Q := by
  have hm0 : 0 ≤ m := (v.nonneg _).trans (hm 0 (by simp))
  rcases (v.nonneg (ϑ z)).eq_or_lt with hz0 | hz0
  · simpa [← hz0] using hC 0 (m ^ Q) fun _ => by simpa using pow_nonneg hm0 Q
  obtain ⟨x, hy, hz, f, hf, hk⟩ := exists_max_sum_eq h v
    (fun _ hx => (v.toMonoidHom.isOfFinOrder hx).eq_one (v.nonneg _)) hQ y hz
  have H := hf.trans_le <| hC f (v (ϑ x) * m ^ Q) fun k => by
    obtain ⟨w, w', hk, hw, hw'⟩ := hk k
    grw [hk, hw, hm w' hw']
  grw [hy]
  exact le_of_mul_le_mul_right (by linarith) (hz0.trans_le hz)

end Series

theorem IsThetaNull.schroeter (h : IsThetaNull ψ ϑ) (a b a' b' : n → ℚ_[p]) :
    ∑ j : n → ZMod (p ^ 2), withChar ψ (descend ψ ϑ) (fun i => a i + (j i).val / p ^ 2) b ^ p ^ 2 *
        withChar ψ ϑ (fun i => a' i - (j i).val / p ^ 2) ((p : ℚ_[p]) ^ 2 • b') =
      ∑ j : n → ZMod (p ^ 2), withChar ψ ϑ (fun i => a i + (j i).val / p ^ 2) ((p : ℚ_[p]) ^ 2 • b) *
        withChar ψ (descend ψ ϑ) (fun i => a' i - (j i).val / p ^ 2) b' ^ p ^ 2 := by
  have hψ := h.isUnramifiedChar
  refine standard_induction ϑ h (isClosed_eq ?_ ?_) fun τ hτ κ => ?_
  iterate 2 simp only [descend, withChar]; fun_prop
  have H := congrArg (κ ^ p ^ 2 * κ * ·) (Series.schroeter (Q := p ^ 2) hψ (inv_sq_smul_mem (p := p) hτ) rfl a b a' b')
  simp only [Nat.cast_pow, smul_inv_smul₀ (NeZero.ne ((p : ℂ) ^ 2)), Finset.mul_sum] at H
  simp only [descend_smul, withChar_smul, descend_standardTheta hψ hτ, mul_pow]
  exact (Finset.sum_congr rfl fun _ _ => by ring).trans (H.trans (Finset.sum_congr rfl fun _ _ => by ring))

theorem IsThetaNull.pow_mul_le {K : Type} [Field K] {ι : K →+* ℂ} {ψ : ℚ_[p] → K} {ϑ : (n ⊕ n → ℚ_[p]) → K}
    (h : IsThetaNull (ι ∘ ψ) (ι ∘ ϑ)) (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) {j l : ℕ} {m : ℝ}
    (hm : ∀ w, ‖w‖ ≤ p ^ (j + 2 * l) → v (ϑ w) ≤ m) (y : n ⊕ n → ℚ_[p]) {z : n ⊕ n → ℚ_[p]}
    (hz : ‖z‖ ≤ p ^ (j + l)) :
    v p ^ (2 * l * Fintype.card n) * v (ϑ y) ^ (p ^ (2 * l) - 1) * v (ϑ z) ≤ m ^ p ^ (2 * l) := by
  refine (pow_mul_le_mul h v rfl (fun f B hf => ?_) hm y hz).trans_eq (one_mul _)
  rw [one_mul]
  exact Finset.sum_induction_nonempty f (v · ≤ B) (fun a b ha hb => (hv a b).trans (max_le ha hb))
    Finset.univ_nonempty fun k _ => hf k

theorem IsThetaNull.valuation_pow_mul_le {K : Type} [Field K] {ι : K →+* ℂ} {ψ : ℚ_[p] → K}
    {ϑ : (n ⊕ n → ℚ_[p]) → K} (h : IsThetaNull (ι ∘ ψ) (ι ∘ ϑ)) {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {j l : ℕ} {m : Γ}
    (hm : ∀ w, ‖w‖ ≤ p ^ (j + 2 * l) → v (ϑ w) ≤ m) (y : n ⊕ n → ℚ_[p]) {z : n ⊕ n → ℚ_[p]}
    (hz : ‖z‖ ≤ p ^ (j + l)) :
    v p ^ (2 * l * Fintype.card n) * v (ϑ y) ^ (p ^ (2 * l) - 1) * v (ϑ z) ≤ m ^ p ^ (2 * l) := by
  by_cases hz0 : v (ϑ z) = 0
  · simp [hz0]
  obtain ⟨x, hy, hz, f, hf, hk⟩ := exists_max_sum_eq h v
    (fun _ hx => ((v : K →* Γ).isOfFinOrder hx).eq_one') rfl y hz
  grw [hy]
  refine le_of_mul_le_mul_right (hf.trans_le (v.map_sum_le fun k _ => ?_)) ((zero_lt_iff.2 hz0).trans_le hz)
  obtain ⟨w, w', hk, hw, hw'⟩ := hk k
  grw [hk, hw, hm w' hw', mul_comm]

theorem IsThetaNull.exists_finset_mem_valuationSubring (h : IsThetaNull ψ ϑ) :
    ∃ S : Finset ℂ, ∀ O : ValuationSubring ℂ, (S : Set ℂ) ⊆ O → ∀ y, ϑ y ∈ O := by
  by_cases h0 : ∀ z, ϑ z = 0
  · exact ⟨∅, by simp [h0]⟩
  obtain ⟨z, hz⟩ := not_forall.1 h0
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖z‖ (Nat.one_lt_cast.2 hp)
  refine ⟨((finite_image_closedBall (Weyl.locallyConstant h) (p ^ (j + 2))).insert
    (p ^ (2 * Fintype.card n) * ϑ z)⁻¹).toFinset, fun O hO y => ?_⟩
  rw [Set.Finite.coe_toFinset, Set.insert_subset_iff] at hO
  have H := IsThetaNull.valuation_pow_mul_le (ι := .id ℂ) (ψ := ψ) (ϑ := ϑ) (j := j) (l := 1) h O.valuation
    (fun w hw => (O.valuation_le_one_iff _).2 (hO.2 ⟨w, by simpa using hw, rfl⟩)) y
    (hj.le.trans (pow_le_pow_right₀ (Nat.one_le_cast.2 hp.le) j.le_succ))
  rw [mul_right_comm, one_pow, ← map_pow, ← map_mul] at H
  have := mul_le_one' ((O.valuation_le_one_iff _).2 hO.1) H
  rwa [map_inv₀, inv_mul_cancel_left₀ (by simp [hz, NeZero.ne p]),
    pow_le_one_iff (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by simp) hp)), O.valuation_le_one_iff] at this

variable (p n) in
theorem bound : Bound p n := fun K _ ι v ψ ϑ h j m hm y z hz => by
  refine ⟨pow_mul_le_mul (l := 1) (Q := p ^ 2) h v rfl (fun f B hf => ?_) hm y hz,
    fun hv => h.pow_mul_le (l := 1) v hv hm y hz⟩
  refine (v.sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hf k).trans_eq ?_)
  simp [← pow_add, pow_mul]

end MainClauses.AnabelianReciprocity.Forms.Siegel
