import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)} {F : IntermediateField K (Qb p)}
theorem div_mul_mul_div_eq_rearrange {L : Type} [Field L] {a b c w x y u v : L} (h : a * b * c ≠ 0) : x / (y * u * v / w) = w / (a * b * c) * (c * x / y) * (b / v * (a / u)) := by
  simp only [div_eq_mul_inv, mul_inv (y * u * v), mul_inv (y * u), mul_inv y, inv_inv]
  linear_combination (w * x * y⁻¹ * v⁻¹ * u⁻¹) * (mul_inv_cancel₀ h).symm
theorem loneTermRamifies_holds : LoneTermRamifies := by
  intro p _ K E ϖ F₁ F₂ τ d c M l N γ ω A y z Y B ba df le rk ht hω pd cd mA my hB g0 g1 vA vB vz vy lg N0 nB hY
  obtain ⟨l0, key⟩ := nonneg_and_not_norm_div_pow_sub_one_lt ba df
  have := df.1
  have hp : p.Prime := Fact.out
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.one_lt
  have d1 : 1 < d := (Nat.one_le_pow _ _ hp.pos).trans_lt cd
  have pd' : ¬ p ∣ d := fun h => pd (h.mul_right _)
  have td := pow_apply_eq_self_of_finrank_eq_mul τ (by omega) le rk ht
  have tm : ∀ i : ℕ, ∀ a ∈ F₂, (τ ^ i) a ∈ F₂ := fun i => by
    induction i with
    | zero => simp
    | succ i ih => exact fun a m => by rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (ht a m).1
  obtain ⟨o1, o2⟩ := norm_primitiveRoot_sub_one_eq_one hω pd' d1
  have o0 : ω ≠ 0 := hω.ne_zero (by omega)
  have oK : ω ∈ F₂ := F₂.algebraMap_mem ⟨ω, ba.2.2.1 _ (Te_of_pow_eq_one pd' hω.pow_eq_one)⟩
  have tw : ∀ σ : Qb p ≃ₐ[K] Qb p, σ ϖ = ϖ := fun σ => σ.commutes ⟨ϖ, ba.2.2.2.1⟩
  have nd := padicAlgCl_norm_natCast_eq_one pd'
  simp only [ValuationAtLeast₂, neg_neg, neg_zero, Real.rpow_zero, not_le] at vA vB vz vy nB
  have c1 : (1 : ℝ) ≤ p ^ c := one_le_pow₀ p1.le
  have r0 : 0 < (p : ℝ) ^ (-l) := by positivity
  have r1 : (p : ℝ) ^ (-l) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos p1.le (by linarith)
  have r2 : ((p : ℝ) ^ (-l)) ^ p ^ c = p ^ (-(p ^ c * l)) := by rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; push_cast; ring
  have r3 : ‖(p : Qb p)‖ < ((p : ℝ) ^ (-l)) ^ p ^ c := by rw [r2, norm_natCast_prime_eq_rpow_neg_one, Real.rpow_lt_rpow_left_iff p1]; linarith
  replace vy := vy.trans_lt (((Real.rpow_lt_rpow_left_iff p1).2 (neg_lt_neg lg)).trans_eq r2.symm)
  replace nB : (p : ℝ) ^ (N / p) < ((p : ℝ) ^ (-l)) ^ p ^ c * ‖B 1‖ := by
    rwa [r2, Real.rpow_neg (by positivity), lt_inv_mul_iff₀ (by positivity), ← Real.rpow_add (by positivity), add_comm]
  have s1 : 1 < (p : ℝ) ^ (N / p) := Real.one_lt_rpow p1 (by positivity)
  have s2 : ((p : ℝ) ^ (N / p)) ^ p = p ^ N := by rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity)]
  have s3 : ‖(p : Qb p)‖ * ((p : ℝ) ^ (N / p)) ^ p < 1 := by
    rw [s2, norm_natCast_prime_eq_rpow_neg_one, ← Real.rpow_add (by positivity)]; exact Real.rpow_lt_one_of_one_lt_of_neg p1 (by linarith)
  replace key := key (by nlinarith)
  rw [← s2] at vA
  clear r2 s2
  generalize (p : ℝ) ^ (N / p) = s at *
  generalize (p : ℝ) ^ (-l) = ρ at *
  have s0 : 0 ≤ s := by linarith
  have vY : ‖Y‖ ≤ s := not_lt.1 fun h => by
    have a : ‖-Y‖ < ‖Y ^ p‖ := by rw [norm_neg, norm_pow]; exact lt_self_pow₀ (s1.trans h) hp.one_lt
    have := padicAlgCl_norm_sub_le_max.trans (max_le ((norm_algEquiv_apply_padicAlgCl τ A).trans_le vA) vA)
    rw [← hY, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm a.ne', max_eq_left a.le, norm_pow] at this
    exact (pow_lt_pow_left₀ h s0 hp.ne_zero).not_ge this
  by_contra! H
  have : IsAlgClosure K (Qb p) := ⟨inferInstance, inferInstance⟩
  have mY : Y ∈ F₂ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F₂]
    intro ⟨σ, hσ⟩
    have f : ∀ a ∈ F₂, σ a = a := fun a m => hσ ⟨a, m⟩
    refine sub_eq_zero.1 (by_contra fun (e : σ Y - Y ≠ 0) => H σ f ?_)
    have a := norm_add_pow_pow_sub_le_mul (padicAlgCl_norm_sub_le_max.trans (max_le ((norm_algEquiv_apply_padicAlgCl σ Y).trans_le vY) vY)) vY 1
    have b : σ Y ^ p - σ Y = Y ^ p - Y := by rw [← map_pow, ← map_sub, hY, f _ (sub_mem (ht A mA).1 mA)]
    rw [pow_one, show (σ Y - Y + Y) ^ p - (σ Y - Y) ^ p - Y ^ p = (1 - (σ Y - Y) ^ (p - 1)) * (σ Y - Y) by
      rw [sub_mul, pow_sub_one_mul hp.ne_zero, sub_add_cancel]; linear_combination b, norm_mul, ← mul_assoc, mul_le_mul_iff_left₀ (norm_pos_iff.2 e), norm_sub_rev] at a
    have := norm_eq_one_of_norm_sub_one_lt_one₆ (a.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s1.le (Nat.sub_le _ _)) (norm_nonneg _)) s3))
    rwa [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.sub_ne_zero_of_lt hp.one_lt)] at this
  obtain ⟨g, hg⟩ : ∃ g, g * p ≡ 1 [MOD d] := ⟨p ^ (d.totient - 1), by
    rw [pow_sub_one_mul (Nat.totient_pos.2 (by omega)).ne']; exact Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.2 pd')⟩
  have gk : ∀ k, g ^ k * p ^ k ≡ 1 [MOD d] := fun k => by simpa [mul_pow] using hg.pow k
  have om : ∀ {x : Qb p} {i j}, x ^ d = 1 → i ≡ j [MOD d] → x ^ i = x ^ j := fun h e => by rw [pow_eq_pow_mod _ h, e, ← pow_eq_pow_mod _ h]
  let W : ℕ → Qb p := fun k => ∑ i ∈ Finset.range d, ω⁻¹ ^ (g ^ k * i) * (τ ^ i) Y
  have t1 : ∀ j i : ℕ, ‖ω⁻¹ ^ j * (τ ^ i) Y‖ ≤ s := fun j i => by rwa [norm_mul, norm_algEquiv_apply_padicAlgCl, norm_pow, norm_inv, o1, inv_one, one_pow, one_mul]
  have W1 : ∀ k, ‖W k‖ ≤ s := fun k => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg s0 fun i _ => t1 _ _
  have W2 : ∀ k, ‖W (k + 1) ^ p - W k - (ω ^ g ^ k - 1) * (d * B (g ^ k))‖ ≤ 1 := fun k => by
    convert norm_sum_pow_prime_sub_sum_pow_le_one s0 s3.le (fun i => t1 (g ^ (k + 1) * i) i) d using 2
    have u := Finset.sum_range_sub (fun i => ω⁻¹ ^ (g ^ k * i) * (τ ^ i) A) d
    rw [td A mA, mul_comm _ d, pow_mul, hω.inv.pow_eq_one] at u
    simp only [one_pow, mul_zero, pow_zero, AlgEquiv.one_apply, sub_self] at u
    rw [sub_sub, sub_right_inj, hB, ← add_zero (_ * _), ← mul_zero (ω ^ g ^ k), ← u, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ω ^ g ^ k * ω⁻¹ ^ g ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ o0, one_pow]
    rw [mul_pow, ← pow_mul, om (i := g ^ (k + 1) * i * p) (j := g ^ k * i) hω.inv.pow_eq_one (by convert hg.mul_left (g ^ k * i) using 1 <;> ring), ← map_pow, sub_eq_iff_eq_add.1 hY, map_add, map_sub,
      pow_succ τ, AlgEquiv.mul_apply, mul_add_one, pow_add]
    linear_combination ω⁻¹ ^ (g ^ k * i) * (τ ^ i) (τ A) * e
  have W3 : ∀ m k, k + m = c → ‖W (c + 1) ^ p ^ (m + 1) - W (k + 1) ^ p‖ ≤ 1 := fun m => by
    induction m with
    | zero => rintro k rfl; simp
    | succ m ih =>
      intro k e
      have a : ‖(ω ^ g ^ (k + 1) - 1) * (d * B (g ^ (k + 1)))‖ ≤ 1 := by
        rw [norm_mul, norm_mul, nd, one_mul]
        exact mul_le_one₀ (padicAlgCl_norm_sub_le_max.trans (by simp [o1])) (norm_nonneg _) (vB _ (k + 1) (by omega) (by omega) (gk _))
      have b := norm_add_le_of_norm_le_of_norm_le₃ (ih (k + 1) (by omega)) (norm_add_le_of_norm_le_of_norm_le₃ (W2 (k + 1)) a)
      rw [sub_add_cancel, sub_add_sub_cancel] at b
      refine le_of_eq_of_le (congrArg norm ?_) (norm_add_le_of_norm_le_of_norm_le₃ (norm_add_pow_sub_le_one s3.le (b.trans s1.le) (W1 (k + 1))) ((norm_pow _ p).trans_le (pow_le_one₀ (norm_nonneg _) b)))
      rw [sub_add_cancel, pow_succ p (m + 1), pow_mul]; ring
  have q0 := pow_pos r0 (p ^ c)
  have q1 := pow_le_one₀ (n := p ^ c) r0.le r1
  have a0 : ‖-z‖ < ‖B 1‖ := by rw [norm_neg]; exact vz.trans_lt (s1.trans (nB.trans_le (mul_le_of_le_one_left (norm_nonneg _) q1)))
  have a1 : W (c + 1) ^ p ^ (c + 1) / ((ω - 1) * d * (B 1 - z)) ∈ caN p q0 q1 := norm_div_sub_one_lt_of_norm_sub_lt (by
    rw [norm_mul, norm_mul, o2, nd, one_mul, one_mul, sub_eq_add_neg (B 1), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm a0.ne', max_eq_left a0.le]
    refine lt_of_le_of_lt ?_ nB
    refine le_of_eq_of_le (congrArg norm ?_) (norm_add_le_of_norm_le_of_norm_le₃ (norm_add_le_of_norm_le_of_norm_le₃ ((norm_add_le_of_norm_le_of_norm_le₃ (W3 c 0 (zero_add c)) (W2 0)).trans s1.le) (W1 0)) (show ‖(ω - 1) * d * z‖ ≤ s by simpa [o2, nd] using vz.trans s1.le))
    rw [pow_zero, pow_one]; ring)
  have nz : (ω - 1) * d * (B 1 - z) ≠ 0 := fun e => by simpa [e] using norm_eq_one_of_norm_sub_one_lt_one₆ (lt_of_lt_of_le a1 q1)
  have a2 : (d : Qb p) / d ^ p ^ (c + 1) ∈ caN p q0 q1 := norm_div_sub_one_lt_of_norm_sub_lt (by simpa [nd, norm_sub_rev] using (norm_natCast_pow_pow_sub_le (c + 1) d).trans_lt r3)
  have a3 : (ω - 1) / (ω ^ g ^ (c + 1) - 1) ^ p ^ (c + 1) ∈ caN p q0 q1 := norm_div_sub_one_lt_of_norm_sub_lt (by
    have := (norm_add_pow_pow_sub_le_norm_p (x := ω ^ g ^ (c + 1) - 1) (padicAlgCl_norm_sub_le_max.trans (by simp [o1])) norm_one.le (c + 1)).trans_lt r3
    rw [sub_add_cancel, ← pow_mul, om hω.pow_eq_one (gk _), pow_one, one_pow, sub_right_comm] at this
    rwa [norm_pow, (norm_primitiveRoot_sub_one_eq_one (hω.pow_of_coprime _ (Nat.coprime_of_mul_modEq_one _ (gk _))) pd' d1).2, one_pow, mul_one])
  let u := y * (ω ^ g ^ (c + 1) - 1) * d / W (c + 1)
  have mu : u ∈ F₂ := div_mem (mul_mem (mul_mem my (sub_mem (pow_mem oK _) (one_mem _))) (_root_.natCast_mem _ _)) (sum_mem fun i _ => mul_mem (pow_mem (inv_mem oK) _) (tm i _ mY))
  have a4 : ‖ϖ ^ M / u ^ p - 1‖ < ρ := norm_sub_one_lt_of_norm_pow_pow_sub_one_lt r0 r1 c r3 (by
    refine lt_of_eq_of_lt (congrArg (‖· - 1‖) ?_) (mul_mem (mul_mem a1 vy) (mul_mem a2 a3))
    rw [div_pow, ← pow_mul, ← pow_mul, ← pow_succ', div_pow, mul_pow, mul_pow, mul_comm M]
    exact div_mul_mul_div_eq_rearrange nz)
  clear_value u
  have u0 : u ≠ 0 := fun e => by simpa [e, hp.ne_zero] using norm_eq_one_of_norm_sub_one_lt_one₆ (a4.trans_le r1)
  have a5 : ∏ i ∈ Finset.range d, (τ ^ i) (ϖ ^ M / u ^ p) ∈ caN p r0 r1 := prod_mem fun i _ => by
    rwa [← norm_algEquiv_apply_padicAlgCl (τ ^ i), map_sub, map_one] at a4
  simp only [map_div₀, map_pow, tw, Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_range] at a5
  have mv : ∏ i ∈ Finset.range d, (τ ^ i) u ∈ F₁ := (ht _ (prod_mem fun i _ => tm i u mu)).2.1 (mul_right_cancel₀ u0 (by
    have := (Finset.prod_range_succ' (fun i => (τ ^ i) u) d).symm.trans (Finset.prod_range_succ _ d)
    simpa [td u mu, pow_succ'] using this))
  obtain ⟨b, hb⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero fun (e : d * M = 0) => pd (e ▸ dvd_zero p)))).1 (Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.2 pd).symm).symm
  rw [← mul_pow_sub_one (Nat.totient_pos.2 hp.pos).ne'] at hb
  generalize (d * M) ^ (p.totient - 1) = a at hb
  generalize ∏ i ∈ Finset.range d, (τ ^ i) u = v at a5 mv
  have wF : ϖ ∈ F₁ := F₁.algebraMap_mem ⟨ϖ, ba.2.2.2.1⟩
  refine key _ (div_mem (pow_mem mv a) (pow_mem wF b)) (lt_of_eq_of_lt (congrArg (‖· - 1‖) ?_) (pow_mem a5 a))
  rw [div_pow ((ϖ ^ d) ^ M), ← pow_mul ϖ d, ← pow_mul ϖ (d * M), hb, div_pow, div_div_eq_mul_div]; ring
end ProPGrothendieck.CurveTowers.R
