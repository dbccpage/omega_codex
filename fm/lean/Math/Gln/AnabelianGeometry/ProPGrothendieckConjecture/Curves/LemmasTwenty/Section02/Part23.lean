import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part25

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G PowerSeries
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
theorem coeff_mem_of_coeff_mul_mem {k E : Type} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E) {f g : E⟦X⟧} (f0 : f ≠ 0) (hf : ∀ n, coeff n f ∈ K) (h : ∀ n, coeff n (f * g) ∈ K) (n : ℕ) : coeff n g ∈ K := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap K E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have l1 : ∀ x ∈ K, (l x : E) = x := fun x hx => congrArg Subtype.val (LinearMap.congr_fun hl ⟨x, hx⟩)
  have : f * mk (fun n => (l (coeff n g) : E)) = f * g := by
    ext m
    rw [← l1 _ (h m), coeff_mul, coeff_mul, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mk]
    exact (congrArg Subtype.val (l.map_smul ⟨_, hf i.1⟩ (coeff i.2 g))).symm
  rw [← mul_left_cancel₀ f0 this, coeff_mk]
  exact Subtype.prop _
variable {p : ℕ} [Fact p.Prime]
theorem norm_coeff_mul_lt {f g : (Qb p)⟦X⟧} {r : ℝ} {n : ℕ} (r0 : 0 < r) (hf : ∀ k, ‖coeff k f‖ ≤ 1) (f0 : ‖coeff 0 f‖ < 1) (hg : ∀ k, ‖coeff k g‖ ≤ r) (g0 : ∀ k < n, ‖coeff k g‖ < r) : ‖coeff n (f * g)‖ < r := by
  rw [coeff_mul]
  obtain ⟨⟨i, j⟩, m, e⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty (t := Finset.HasAntidiagonal.antidiagonal n) ⟨(0, n), by simp⟩ fun q => coeff q.1 f * coeff q.2 g
  refine e.trans_lt ?_
  rw [norm_mul]
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at m
  rcases i with _ | i
  · exact (mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left r0 f0)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans_lt (g0 _ (by simp only at m ⊢; omega))
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s t : F} {V : ValuationSubring F}
  (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (H : IsDiscParameter₂ v D L W s)
include H
theorem mem_of_Sz_of_mem_disc (z : CurveTowers.T.L.PlaceLiesInLocalDisc p W V) {a : F} (h : a ∈ W.A) : a ∈ V := ((H.2.2.1 a).1 h).2.2 V z
theorem inv_mem_disc_ring_of_valuation_eq_one {u : F} (h : u ∈ W.A) (e : W.valuation u = 1) : u⁻¹ ∈ W.A := by
  have l := inv_mem ((H.2.2.1 u).1 h).1
  have u1 := abv_eq_one_of_valuation_eq_one H.1 e
  refine (H.2.2.1 _).2 ⟨l, by simp [u1], fun V z => by_contra fun n => ?_⟩
  obtain ⟨b, b1, b2⟩ := (H.2.2.2.2.1 _ l).2 ((W.W.valuation_le_one_iff _).1 (by rw [map_inv₀, show W.W.valuation u = 1 from e, inv_one]))
  obtain ⟨c, c1, c2⟩ := z.2 _ (sub_mem (one_mem _) (mul_mem h b1))
  have := c2 (valuation_lt_one_of_abv_lt_one H.1 (by rw [← mul_inv_cancel₀ (ne_zero_of_valuation_eq_one₂ e), ← mul_sub, map_mul, u1, one_mul]; exact b2))
  rw [value_unique_of_Pl z.1 c1 (d := 1) (by simpa using valuation_mul_lt_one_of_lt_one_of_mem ((valuation_lt_one_iff_eq_zero_or_inv_notMem V u).2 (.inr n)) (mem_of_Sz_of_mem_disc H z b1))] at this
  simp at this
theorem absoluteValue_eq_one_of_valuation_eq (e : W.valuation t = W.valuation s) : v t = 1 := by
  obtain ⟨h, φ, φs, φa, -⟩ := H.2.2.2.2.2
  have s1 : v s = 1 := le_antisymm ((H.2.2.1 s).1 h).2.1 ((φa ⟨s, h⟩).2.1.2 ⟨1, by simp [φs]⟩)
  have := abv_eq_one_of_valuation_eq_one H.1 (a := t / s) (by rw [map_div₀, show W.W.valuation t = _ from e]; exact div_self ((Valuation.ne_zero_iff _).2 fun o => by simp [o] at s1))
  rwa [map_div₀, s1, div_one] at this
include hc
theorem algebraMap_mem_disc_of_norm_le_one {c : Qb p} (h : ‖c‖ ≤ 1) : algebraMap _ F c ∈ W.A := (H.2.2.1 _).2 ⟨L.algebraMap_mem c, (hc c).trans_le h, fun _ z => algebraMap_mem_of_Pl z.1 c⟩
theorem valuation_sub_algebraMap_eq_of_norm_lt_one (e : W.valuation t = W.valuation s) {c : Qb p} (h : ‖c‖ < 1) : W.valuation (t - algebraMap _ F c) = W.valuation s :=
  (W.valuation.map_sub_eq_of_lt_left (valuation_lt_valuation_of_abv_lt_one H.1 ((hc c).trans_lt h) (absoluteValue_eq_one_of_valuation_eq H e))).trans e
variable (m : t ∈ W.A) (e : W.valuation t = W.valuation s)
include m e
theorem exists_Sz_valuation_sub_lt_one {c : Qb p} (h : ‖c‖ < 1) : ∃ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V ∧ V.valuation (t - algebraMap _ F c) < 1 := by
  by_contra! n
  have w := valuation_sub_algebraMap_eq_of_norm_lt_one hc H e h
  have o := absoluteValue_eq_one_of_valuation_eq H w
  refine ((valuation_lt_one_iff_eq_zero_or_inv_notMem W.W _).1 (w.trans_lt H.2.1.2.1)).elim (fun q => by simp [q] at o) fun q => q (H.2.2.2.1 _ ((H.2.2.1 _).2 ⟨inv_mem (sub_mem ((H.2.2.1 t).1 m).1 (L.algebraMap_mem c)), by simp [o], fun V z => ?_⟩))
  exact by_contra fun r => (n V z).not_gt ((valuation_lt_one_iff_eq_zero_or_inv_notMem V _).2 (.inr r))
theorem disc_parameter_div_valuation_eq_one (z : CurveTowers.T.L.PlaceLiesInLocalDisc p W V) {d : Qb p} (h : V.valuation (t - algebraMap _ F d) < 1) : ‖d‖ < 1 ∧ IsParameterAt L V (t - algebraMap _ F d) ∧ ∃ c : Qb p, ‖c‖ < 1 ∧ V.valuation (s - algebraMap _ F c) < 1 ∧
    W.valuation ((t - algebraMap _ F d) / (s - algebraMap _ F c)) = 1 ∧ ∀ a, a / (s - algebraMap _ F c) ∈ W.A → a / (t - algebraMap _ F d) ∈ W.A := by
  obtain ⟨hs, φ, -, -, -, lo⟩ := H.2.2.2.2.2
  obtain ⟨c, c1, c2⟩ := z.2 s hs
  obtain ⟨d', d1, d2⟩ := z.2 t m
  obtain rfl := value_unique_of_Pl z.1 h d1
  replace c2 := c2 H.2.1.2.1
  replace d2 := d2 (e.trans_lt H.2.1.2.1)
  obtain ⟨u, q⟩ := lo V c z c1
  obtain ⟨b, -, b1, b2⟩ := q ⟨t, m⟩
  obtain rfl := value_unique_of_Pl z.1 h b1
  have w := valuation_sub_algebraMap_eq_of_norm_lt_one hc H rfl c2
  have s0 : s - algebraMap _ F c ≠ 0 := fun o => by simpa [o] using absoluteValue_eq_one_of_valuation_eq H w
  have w1 : W.valuation ((t - algebraMap _ F d) / (s - algebraMap _ F c)) = 1 := by
    rw [map_div₀, valuation_sub_algebraMap_eq_of_norm_lt_one hc H e d2, ← w]; exact div_self ((Valuation.ne_zero_iff _).2 s0)
  have i := inv_mem_disc_ring_of_valuation_eq_one H b2 w1
  have := valuation_eq_one_of_inv_mem₅ (mem_of_Sz_of_mem_disc H z b2) (mem_of_Sz_of_mem_disc H z i) (ne_zero_of_valuation_eq_one₂ w1)
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 s0)] at this
  refine ⟨d2, ⟨sub_mem ((H.2.2.1 t).1 m).1 (L.algebraMap_mem d), h, fun a a1 a2 => (u.2.2 a a1 a2).trans_eq this.symm⟩, c, c2, c1, w1, fun a o => ?_⟩
  convert mul_mem o i using 1
  rw [inv_div, div_mul_div_cancel₀ s0]
theorem derivation_ne_zero_and_div_mem_disc (D0 : D s ≠ 0) : D t ≠ 0 ∧ ∀ a ∈ W.A, D a / D t ∈ W.A := by
  obtain ⟨V, z, h⟩ := exists_Sz_valuation_sub_lt_one hc H m e (c := 0) (by simp)
  obtain ⟨-, -, c, c1, c2, w, -⟩ := disc_parameter_div_valuation_eq_one hc H m e z h
  obtain ⟨hs, φ, -, φa, -, lo⟩ := H.2.2.2.2.2
  have k : ∀ a ∈ W.A, D a / D s ∈ W.A := fun a o => by
    obtain ⟨a', q, -⟩ := (φa ⟨a, o⟩).2.2.2
    rw [show D a = _ from q.symm, mul_div_cancel_right₀ _ D0]
    exact a'.2
  obtain ⟨b, -, b1, b2⟩ := (lo V c z c2).2 ⟨t, m⟩
  obtain rfl := value_unique_of_Pl z.1 h b1
  have w' := valuation_sub_algebraMap_eq_of_norm_lt_one hc H rfl c1
  have s0 : s - algebraMap _ F c ≠ 0 := fun o => by simpa [o] using absoluteValue_eq_one_of_valuation_eq H w'
  rw [map_zero, sub_zero] at w b2
  obtain ⟨u, rfl⟩ : ∃ u, t = u * (s - algebraMap _ F c) := ⟨_, (div_mul_cancel₀ t s0).symm⟩
  simp only [mul_div_cancel_right₀ _ s0] at w b2
  have w1 : W.valuation (D (u * (s - algebraMap _ F c)) / D s) = 1 := by
    rw [D.leibniz, map_sub, D.map_algebraMap, sub_zero, smul_eq_mul, smul_eq_mul, add_div, mul_div_cancel_right₀ _ D0, mul_div_assoc, ← w]
    exact W.valuation.map_add_eq_of_lt_left (w ▸ valuation_mul_lt_one_of_lt_one_of_mem (w'.trans_lt H.2.1.2.1) (H.2.2.2.1 _ (k u b2)))
  refine ⟨fun o => by simp [o] at w1, fun a o => ?_⟩
  convert mul_mem (k a o) (inv_mem_disc_ring_of_valuation_eq_one H (k _ m) w1) using 1
  rw [inv_div, div_mul_div_cancel₀ D0]
theorem Dk_of_Un (hv : IsNonarchimedean v) (D0 : D s ≠ 0) (hu : IsParameterAt L W.W t) : IsDiscParameter₂ v D L W t := by
  obtain ⟨hs, φ, φs, φa, -, lo⟩ := H.2.2.2.2.2
  have t1 := absoluteValue_eq_one_of_valuation_eq H e
  have t0 : t ≠ 0 := fun o => by simp [o] at t1
  have co : ∀ (a : W.A) n, ‖coeff n (φ a)‖ ≤ v a := fun a n => (φa a).2.1.2 ⟨n, rfl⟩
  have v1 : ∀ a : W.A, v a ≤ 1 := fun a => ((H.2.2.1 _).1 a.2).2.1
  have ev : ∀ V (d : Qb p), CurveTowers.T.L.PlaceLiesInLocalDisc p W V → V.valuation (t - algebraMap _ F d) < 1 → ∃ c : Qb p, ∀ a : W.A, ∃ b, HasSum (fun n => coeff n (φ a) * c ^ n) b ∧ V.valuation (a - algebraMap _ F b) < 1 ∧
      ‖b‖ ≤ v a ∧ (a.1 - algebraMap _ F b) / (t - algebraMap _ F d) ∈ W.A := fun V d z h => by
    obtain ⟨-, -, c, c1, c2, -, q⟩ := disc_parameter_div_valuation_eq_one hc H m e z h
    refine ⟨c, fun a => ?_⟩
    obtain ⟨b, b1, b2, b3⟩ := (lo V c z c2).2 a
    refine ⟨b, b1, b2, b1.tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_, q _ b3⟩
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) c1.le)).trans (co a n)
  obtain ⟨U, z, h⟩ := exists_Sz_valuation_sub_lt_one hc H m e (c := 0) (by simp)
  obtain ⟨c₀, q⟩ := ev U 0 z h
  rw [map_zero, sub_zero] at h
  let ι : unitBallValuationSubring₂ p →+* W.A := ((algebraMap _ F).comp (unitBallValuationSubring₂ p).subtype).codRestrict _ fun c => algebraMap_mem_disc_of_norm_le_one hc H c.2
  have ex : ∀ a : W.A, ∃ (c : unitBallValuationSubring₂ p) (b : W.A), a = ι c + ⟨t, m⟩ * b ∧ HasSum (fun n => coeff n (φ a) * c₀ ^ n) c.1 ∧ ‖c.1‖ ≤ v a ∧ v b ≤ v a ∧ φ a = C c.1 + φ ⟨t, m⟩ * φ b := fun a => by
    obtain ⟨b, b1, -, b3, b4⟩ := q a
    rw [map_zero, sub_zero] at b4
    have o : a = ι ⟨b, b3.trans (v1 a)⟩ + ⟨t, m⟩ * ⟨_, b4⟩ := Subtype.ext (show a.1 = algebraMap _ F b + t * (_ / t) by rw [mul_div_cancel₀ _ t0, add_sub_cancel])
    refine ⟨_, _, o, b1, b3, ?_, (congrArg φ o).trans (by rw [map_add, map_mul, (φa _).1 b rfl])⟩
    show v (_ / t) ≤ _
    rw [map_div₀, t1, div_one, sub_eq_add_neg]
    exact (hv _ _).trans (max_le le_rfl (by rw [v.map_neg, hc]; exact b3))
  obtain ⟨ψ, r⟩ := exists_ringHom_powerSeries_expansion ι (unitBallValuationSubring₂ p).subtype ⟨t, m⟩ (fun a => let ⟨c, b, o, _⟩ := ex a; ⟨c, b, o⟩) fun c b o => by
    have e' : algebraMap _ F c.1 + t * b = 0 := congrArg Subtype.val o
    have : c = 0 := Subtype.ext (value_unique_of_Pl z.1 (a := 0) (by rw [← e', add_sub_cancel_left]; exact valuation_mul_lt_one_of_lt_one_of_mem h (mem_of_Sz_of_mem_disc H z b.2)) (by simp))
    rw [this, map_zero, zero_add, mul_eq_zero] at o
    exact ⟨this, o.resolve_left fun o => t0 (congrArg Subtype.val o)⟩
  have r0 : ∀ c b, coeff 0 (ψ (ι c + ⟨t, m⟩ * b)) = c.1 := fun c b => by simp [r]
  have r1 : ∀ c b n, coeff (n + 1) (ψ (ι c + ⟨t, m⟩ * b)) = coeff n (ψ b) := fun c b n => by rw [r]; simp [coeff_succ_X_mul]
  have rX : ψ ⟨t, m⟩ = X := by simpa using r 0 1
  have c1 : ∀ n (a : W.A), ‖coeff n (ψ a)‖ ≤ v a := fun n => by
    induction n with
    | zero => intro a; obtain ⟨c, b, o, -, i, -⟩ := ex a; exact (congrArg _ ((congrArg _ (congrArg ψ o)).trans (r0 ..))).trans_le i
    | succ n ih => intro a; obtain ⟨c, b, o, -, -, i, -⟩ := ex a; exact (congrArg _ ((congrArg _ (congrArg ψ o)).trans (r1 ..))).trans_le ((ih b).trans i)
  have f0 : ‖coeff 0 (φ ⟨t, m⟩)‖ < 1 := by
    obtain ⟨V, y, i⟩ := exists_Sz_valuation_sub_lt_one hc H hs rfl (c := 0) (by simp)
    obtain ⟨b, b1, b2, -⟩ := (lo V 0 y i).2 ⟨t, m⟩
    simpa only [b1.unique (hasSum_single 0 fun n o => by simp [o]), pow_zero, mul_one] using (disc_parameter_div_valuation_eq_one hc H m e y b2).1
  have gr : ∀ (ρ : ℝ) n (a : W.A), v a ≤ ρ → (∀ k, ‖coeff k (ψ a)‖ < ρ) → ‖coeff n (φ a)‖ < ρ := fun ρ n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a a1 a2
      obtain ⟨c, b, o, -, -, i, j⟩ := ex a
      have ρ0 := (norm_nonneg _).trans_lt (a2 0)
      rw [o] at a2
      rw [j, map_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (norm_coeff_mul_lt ρ0 (fun k => (co _ k).trans (v1 _)) f0 (fun k => (co _ k).trans (i.trans a1)) fun k l => ih k l b (i.trans a1) fun k => r1 c b k ▸ a2 _))
      rw [coeff_C]
      split_ifs
      exacts [r0 c b ▸ a2 0, by simpa using ρ0]
  obtain ⟨D1, dv⟩ := derivation_ne_zero_and_div_mem_disc hc H m e D0
  have de : ∀ n (a : W.A), coeff n (ψ ⟨_, dv a a.2⟩) = coeff (n + 1) (ψ a) * (n + 1) := fun n => by
    have k : ∀ c (b : W.A), ψ ⟨_, dv _ (ι c + ⟨t, m⟩ * b).2⟩ = ψ b + X * ψ ⟨_, dv b b.2⟩ := fun c b => by
      rw [← rX, ← map_mul, ← map_add]
      refine congrArg ψ (Subtype.ext ?_)
      show D (algebraMap _ F c.1 + t * b) / _ = b + t * (_ / _)
      rw [map_add, D.leibniz, D.map_algebraMap, smul_eq_mul, smul_eq_mul]; field_simp; ring
    induction n with
    | zero => intro a; obtain ⟨c, b, rfl, -⟩ := ex a; rw [k, r1]; simp
    | succ n ih => intro a; obtain ⟨c, b, rfl, -⟩ := ex a; rw [k, r1, map_add, coeff_succ_X_mul, ih]; push_cast; ring
  have fd : ∀ K : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K → c₀ ∈ K → (∀ k, coeff k (φ ⟨t, m⟩) ∈ K) → ∀ n (a : W.A), (∀ k, coeff k (φ a) ∈ K) → coeff n (ψ a) ∈ K := fun K _ k0 k1 n => by
    have cl : IsClosed (K : Set (Qb p)) := K.toSubmodule.closed_of_finiteDimensional
    have st : ∀ (a : W.A) c, (∀ k, coeff k (φ a) ∈ K) → HasSum (fun n => coeff n (φ a) * c₀ ^ n) c → c ∈ K := fun a c i j =>
      cl.mem_of_tendsto j.tendsto_sum_nat (.of_forall fun n => K.sum_mem fun k _ => mul_mem (i k) (pow_mem k0 k))
    induction n with
    | zero => intro a i; obtain ⟨c, b, o, j, -⟩ := ex a; have := st a _ i j; rw [o, r0]; exact this
    | succ n ih =>
      intro a i
      obtain ⟨c, b, o, j, -, -, l⟩ := ex a
      have := st a _ i j
      rw [o, r1]
      refine ih b (coeff_mem_of_coeff_mul_mem K (fun o => ?_) k1 fun k => ?_)
      · obtain ⟨k, u⟩ := (φa ⟨t, m⟩).2.1.1
        simp [o, t1] at u
      rw [← sub_eq_iff_eq_add'.2 l, map_sub, coeff_C]
      exact sub_mem (i k) (by split_ifs; exacts [this, zero_mem _])
  refine ⟨H.1, hu, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, m, ψ, rX, fun a => ⟨fun c o => ?_, ⟨?_, by rintro _ ⟨n, rfl⟩; exact c1 n a⟩, ?_, ⟨_, dv a a.2⟩, div_mul_cancel₀ _ D1, PowerSeries.ext fun n => by rw [de, coeff_derivative]⟩,
    fun c o => exists_Sz_valuation_sub_lt_one hc H m e o, fun V c y i => ⟨(disc_parameter_div_valuation_eq_one hc H m e y i).2.1, fun a => ?_⟩⟩
  · have := r ⟨c, (hc c).symm.trans_le (o ▸ v1 a)⟩ 0
    rw [mul_zero, add_zero, map_zero, mul_zero, add_zero] at this
    exact (congrArg ψ (Subtype.ext o)).trans this
  · by_contra n
    obtain ⟨k, u⟩ := (φa a).2.1.1
    exact (gr _ k a le_rfl fun j => (c1 j a).lt_of_ne fun o => n ⟨j, o⟩).ne u
  · have := (φa a).2.2.1
    have := (φa ⟨t, m⟩).2.2.1
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c₀)
    have := fd (adjoin ℚ_[p] (Set.range fun n => coeff n (φ a)) ⊔ adjoin ℚ_[p] (Set.range fun n => coeff n (φ ⟨t, m⟩)) ⊔ ℚ_[p]⟮c₀⟯) inferInstance (le_sup_right (α := IntermediateField _ _) (mem_adjoin_simple_self _ c₀))
      fun k => le_sup_left (α := IntermediateField _ _) (le_sup_right (α := IntermediateField _ _) (subset_adjoin _ _ ⟨k, rfl⟩))
    exact FiniteDimensional.of_injective (inclusion (adjoin_le_iff.2 (Set.range_subset_iff.2 fun n => this n a fun k =>
      le_sup_left (α := IntermediateField _ _) (le_sup_left (α := IntermediateField _ _) (subset_adjoin _ _ ⟨k, rfl⟩))))).toLinearMap (RingHom.injective _)
  obtain ⟨_, q'⟩ := ev V c y i
  have l := (disc_parameter_div_valuation_eq_one hc H m e y i).1
  have k : ∀ n (a : W.A) (b : Qb p), V.valuation (a - algebraMap _ F b) < 1 → ‖∑ j ∈ Finset.range n, coeff j (ψ a) * c ^ j - b‖ ≤ ‖c‖ ^ n := fun n => by
    induction n with
    | zero => intro a b h; obtain ⟨b', -, u, w, -⟩ := q' a; simpa [value_unique_of_Pl y.1 h u] using w.trans (v1 a)
    | succ n ih =>
      intro a b h
      obtain ⟨d, x, rfl, -⟩ := ex a
      obtain ⟨g, he, -⟩ := y.2 _ x.2
      obtain rfl : b = d + c * g := value_unique_of_Pl y.1 h (by
        convert V.valuation.map_add_lt (valuation_mul_lt_one_of_lt_one_of_mem i (mem_of_Sz_of_mem_disc H y x.2)) (valuation_mul_lt_one_of_lt_one_of_mem he (algebraMap_mem_of_Pl y.1 c)) using 2
        show algebraMap _ F d.1 + t * x - _ = _
        rw [map_add, map_mul]; ring)
      refine le_of_eq_of_le (congrArg norm (?_ : _ = (∑ j ∈ Finset.range n, coeff j (ψ x) * c ^ j - g) * c)) (by
        rw [norm_mul, pow_succ]; exact mul_le_mul_of_nonneg_right (ih x g he) (norm_nonneg _))
      rw [Finset.sum_range_succ', sub_mul, Finset.sum_mul]
      simp only [r0, r1, pow_succ, mul_assoc]
      ring
  obtain ⟨b, -, u, -, w⟩ := q' a
  refine ⟨b, (hasSum_iff_tendsto_nat_of_summable_norm ((summable_geometric_of_lt_one (norm_nonneg c) l).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)).2
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => k n a b u) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) l))), u, w⟩
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) ((c1 n a).trans (v1 a))
omit hc H m e in
theorem disc_reparametrization_holds : OtherParametersLemma := fun _ _ _ _ _ _ _ _ _ hv hc _ _ D0 _ _ m H u =>
  Dk_of_Un hc H m (le_antisymm (H.2.1.2.2 _ u.1 u.2.1) (u.2.2 _ H.2.1.1 H.2.1.2.1)) hv D0 u
end ProPGrothendieck.CurveTowers.T.B
