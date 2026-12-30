import Gln.GaussianModel.Arakelov.Transfer.CellValues

noncomputable section
namespace Arakelov.Eigen
open Filter Topology GaussianVarieties GaussianFoundations Arakelov.Transfer
open RankTwoForms.Planes (Adm)
open scoped ENNReal
variable {A B σ I I' : Type} [CommRing A] [CommRing B] [Fintype σ] [DecidableEq σ] {n w : I → ℕ} {x y : I → A}

def Slow (n w : I → ℕ) (x : I → A) : Prop := ∃ S : Set A, S.Finite ∧ ∀ k > 0, ∃ c, HasFewDigits n c ∧ ∀ i, HasGeneratedWeightLeCost S (x i) (c i * 2 ^ (w i / k))

namespace Slow
theorem map (h : Slow n w x) (φ : A →+* B) : Slow n w (φ <| x ·) :=
  h.elim fun _ ⟨f, h⟩ => ⟨_, f.image φ, fun k p => (h k p).imp fun _ h => ⟨h.1, fun i => (h.2 i).image φ fun _ => Set.mem_image_of_mem _⟩⟩

theorem comp (h : Slow n w x) (e : I' → I) {n' w' : I' → ℕ} (s : Arakelov.Short n' (n <| e ·)) (l : ∀ i, w (e i) ≤ w' i) : Slow n' w' (x <| e ·) :=
  h.imp fun _ => .imp_right fun h k p => (h k p).elim fun _ h => ⟨_, (h.1.comp e).unit s, fun i => (h.2 _).le (by grw [l i])⟩

theorem mul (h : Slow n w x) (d : Digits n y) : Slow n w fun i => x i * y i := by
  obtain ⟨⟨S, f, h⟩, T, c, g, few, d⟩ := And.intro h d.cost
  exact ⟨_, f.union g, fun k p => (h k p).elim fun _ h => ⟨_, h.1.mul few, fun i => (((h.2 i).mono (by simp)).mul ((d i).mono (by simp))).le (mul_right_comm ..).le⟩⟩

theorem sum {x : I → ℕ → A} (h : Slow (I := Σ i, Fin (n i)) (n ·.1) (w ·.1) fun p => x p.1 p.2) : Slow n w fun i => ∑ e : Fin (n i), x i e :=
  h.imp fun _ => .imp_right fun h k p => by
    obtain ⟨c, ⟨C, few⟩, h⟩ := h k p
    exact ⟨_, Short.refl.hasFewDigits_of_short.mul (⟨C, fun _ => le_rfl⟩ : HasFewDigits n _), fun i => (HasGeneratedWeightLeCost.sum fun e _ => (h ⟨i, e⟩).le (Nat.mul_le_mul_right _ (few _))).le (by simp [mul_assoc])⟩
end Slow

theorem small_majorant {S : Set A} {C b : ℕ} {f : MvPowerSeries σ A} (h : Majorant S (C : ℝ≥0∞)⁻¹ f b) (z : f.constantCoeff = 0) (p : 0 < b) : Majorant S ((b * C : ℕ) : ℝ≥0∞)⁻¹ f 1 := by
  obtain ⟨c, h, l⟩ := h
  refine ⟨fun m => if m = 0 then 0 else c m, fun m => by by_cases e : m = 0 <;> simp [e, z, HasGeneratedWeightLeCost.zero, h], le_trans ?_ (ENNReal.inv_mul_le_one b)⟩
  refine le_trans ?_ (mul_le_mul_right l _)
  rw [← ENNReal.tsum_mul_left, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
  refine ENNReal.tsum_le_tsum fun m => ?_
  by_cases e : m = 0 <;> simp only [e, ite_true, ite_false, Nat.cast_zero, zero_mul, zero_le]
  grw [mul_pow, pow_le_of_le_one zero_le (by simpa) (by simpa [Finsupp.degree_eq_zero_iff]), mul_left_comm]

theorem slow_coeff {f g : MvPowerSeries σ A} (hf : IsTame f) (hg : IsTame g) (one : g.constantCoeff = 1) :
    Slow (I := (σ →₀ ℕ) × ℕ) (·.1.degree) (·.2) fun p => (f * g ^ p.2).coeff p.1 := by
  classical
  obtain ⟨⟨a, hf⟩, b, hg⟩ := And.intro hf hg
  obtain ⟨⟨S, C⟩, h⟩ := eventually_atTop.1 (hf.and hg)
  obtain ⟨hf, hg⟩ := h (S, C + 1) (by simp)
  refine ⟨S, S.finite_toSet, fun k p => ⟨_, (HasFewDigits.const (a * 2)).mul (Short.refl.pow (((b + 1) ^ k + 1) * (C + 1))), fun m =>
    (Majorant.cost (n := a * 2 * 2 ^ (m.2 / k)) (C := ((b + 1) ^ k + 1) * (C + 1)) ?_ (by positivity) _).le (mul_right_comm ..).le⟩⟩
  have two {j} (l : j ≤ k) := (small_majorant (b := (b + 1) ^ k + 1) (((hg.pow j).add Majorant.one.neg).le (by norm_cast; gcongr <;> simp)) (by simp [one]) (by simp)).add .one
  simp only [neg_add_cancel_right, one_add_one_eq_two] at two
  have := ((hf.mono le_rfl (ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by simp)))) le_rfl).mul (two (Nat.mod_lt m.2 p).le)).mul ((two le_rfl).pow (m.2 / k))
  rw [mul_assoc f, ← pow_mul, ← pow_add, Nat.mod_add_div] at this; exact mod_cast this

open Polynomial

def shifted (c : Qbar) (n s p q : ℕ) : Qbar := c⁻¹ ^ s * (X ^ (s + p) %ₘ (X - C c) ^ n).coeff q

theorem shifted_eq {c : Qbar} (ne : c ≠ 0) (n s p q : ℕ) : shifted c n s p q = (∑ e : Fin n, (s + p).choose e * (e.1.choose q * (-1 : Qbar) ^ (e - q))) * (c ^ p * c⁻¹ ^ q) := by
  have : X ^ (s + p) %ₘ (X - C c) ^ n = ∑ e ∈ .range n, (c ^ (s + p - e) * (s + p).choose e) • (X - C c) ^ e := by
    refine (modByMonic_eq_of_dvd_sub (monic_pow ..) ?_).trans ((modByMonic_eq_self_iff (monic_pow ..)).2 ?_)
    · rw [← map_dvd_iff (algEquivAevalXAddC c)]; simp +contextual [X_pow_dvd_iff, coeff_X_add_C_pow]
    · simpa using mem_degreeLT.1 ((degreeLT Qbar n).sum_smul_mem (t := .range n) _ (f := ((X - C c) ^ ·)) (by simp [mem_degreeLT]))
  rw [shifted, this, finsetSum_coeff, Finset.sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [coeff_smul, sub_eq_add_neg X, ← C_neg, coeff_X_add_C_pow, neg_pow, smul_eq_mul]
  obtain a | a := lt_or_ge (s + p) e; · simp [Nat.choose_eq_zero_of_lt a]
  obtain b | b := lt_or_ge e.1 q; · simp [Nat.choose_eq_zero_of_lt b]
  simp only [pow_sub₀ c ne a, pow_sub₀ c ne b, inv_pow, pow_add]; field_simp

theorem slow_shifted {c : Qbar} (ne : c ≠ 0) : Slow (I := Σ n, ℕ × Fin n × Fin n) (·.1) (fun p => p.2.1 + p.2.2.1) fun p => shifted c p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have : Slow (I := ℕ × ℕ) (·.1) (·.2) fun p => (p.2.choose p.1 : Qbar) := by
    have k := slow_coeff (σ := Unit) (A := Qbar) (g := (.X + 1 : PowerSeries Qbar)) (tame ..).one_mem ((tame ..).add_mem (isTame_monomial (.single () 1) 1) (one_mem _)) (by simp [PowerSeries.X])
    simp only [← coeff_X_add_one_pow, ← coeff_coe]; push_cast; simp only [one_mul] at k
    exact k.comp (Prod.map (.single ()) id) (by simpa using .refl) fun _ => le_rfl
  simp only [shifted_eq ne]
  let I := Σ n, ℕ × Fin n × Fin n
  have s : Arakelov.Short (I := Σ p : I, Fin p.1) (·.1.1) (·.2) := Short.refl.mono (·.2.2.le)
  have a := (this.comp (fun p : Σ p : I, Fin p.1 => (p.2, p.1.2.1 + p.1.2.2.1)) s fun _ => le_rfl).mul
    ((Digits.natCast ((s.pow 2).mono fun p => Nat.choose_le_two_pow _ p.1.2.2.2)).mul (.power (-1) (s.mono fun p => Nat.sub_le _ p.1.2.2.2)))
  have b := Slow.sum (n := fun p : I => p.1) (w := fun p => p.2.1 + p.2.2.1) (x := fun p e => (p.2.1 + p.2.2.1).choose e * (e.choose p.2.2.2 * (-1 : Qbar) ^ (e - p.2.2.2))) a
  exact b.mul (.mul (.power c (Short.refl.mono fun p : I => p.2.2.1.2.le)) (.power c⁻¹ (Short.refl.mono fun p : I => p.2.2.2.2.le)))

open Setting Ground
variable [Ground]

theorem exists_size {S : Set Qbar} (fin : S.Finite) : ∃ D ≥ 0, ∀ t > (0 : ℝ), ∀ x : τ → Qbar, (∀ᶠ i in τ.𝒰, HasGeneratedWeightLeCost S (x i) (2 ^ ⌊t * τ.N i⌋₊)) → matrices.Size (t • D) x := by
  obtain ⟨d, ne, int⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (alg := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance) fin.toFinset
  obtain ⟨e, big, pos⟩ := (((fin.insert (d : Qbar)).eventually_all.2 fun s _ => ((minpoly ℚ s).rootSet_finite ℂ).eventually_all.2 fun z _ =>
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop ‖z‖).and (eventually_ne_atTop 0)).exists
  replace big (s m) (σ : Qbar →+* ℂ) := big s m (σ s) (mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral s), minpoly.aeval_algHom ℚ σ.toRatAlgHom s⟩)
  let K := IntermediateField.adjoin ℚ S
  have := fin.to_subtype
  have : NumberField K.toSubfield := @NumberField.mk _ _ _ (by convert! IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := S) fun s _ => Algebra.IsIntegral.isIntegral s)
  have up {x : Qbar} {k l} (h : IsIntegral ℤ (d ^ k * x)) (le : k ≤ l) : IsIntegral ℤ (d ^ l * x) := by
    obtain ⟨l, rfl⟩ := le_iff_exists_add'.1 le; rw [pow_add, mul_assoc]; exact ((isIntegral_intCast d).pow l).mul h
  have norm {x c} (h : HasGeneratedWeightLeCost S x c) : x ∈ K ∧ ∀ σ : Qbar →+* ℂ, ‖σ x‖ ≤ c ^ e := by
    induction h with
    | zero | one => simp
    | mem m => exact ⟨IntermediateField.subset_adjoin _ _ m, big _ (.inr m)⟩
    | neg => simpa
    | add _ _ a b => exact ⟨add_mem a.1 b.1, fun σ => by grw [map_add, norm_add_le, a.2, b.2, pow_add_pow_le (by simp) (by simp) pos, Nat.cast_add]⟩
    | mul _ _ a b => exact ⟨mul_mem a.1 b.1, fun σ => by grw [map_mul, norm_mul, a.2, b.2, Nat.cast_mul, mul_pow]⟩
    | le _ l a => exact ⟨a.1, fun σ => by grw [a.2, l]⟩
  have whole {x c} (h : HasGeneratedWeightLeCost S x c) : (c = 0 → x = 0) ∧ IsIntegral ℤ (d ^ Nat.log 2 c * x) := by
    induction h with
    | zero | one => simp [isIntegral_zero, isIntegral_one]
    | mem m => simpa [show Nat.log 2 2 = 1 from rfl] using! int _ (by simpa)
    | neg => simpa
    | add _ _ a b => exact ⟨by grind, mul_add (_ : Qbar) .. ▸ (up a.2 (by gcongr; simp)).add (up b.2 (by gcongr; simp))⟩
    | @mul _ _ m n _ _ a b =>
      refine ⟨fun h => mul_eq_zero.2 ((mul_eq_zero.1 h).imp a.1 b.1), ?_⟩
      by_cases p : m = 0; · simp [a.1 p, isIntegral_zero]
      by_cases q : n = 0; · simp [b.1 q, isIntegral_zero]
      exact up (k := Nat.log 2 m + Nat.log 2 n) (by rw [pow_add, mul_mul_mul_comm]; exact a.2.mul b.2) (Nat.le_log_of_pow_le one_lt_two (by grw [pow_add, Nat.pow_log_le_self 2 p, Nat.pow_log_le_self 2 q]))
    | le _ l a => exact ⟨by grind, up a.2 (by gcongr)⟩
  refine ⟨(matrices.size (d : Qbar)⁻¹ ⊔ 0) + (2 * e * Real.log 2) • matrices.infty, add_nonneg le_sup_right (smul_nonneg (by positivity) matrices.infty_nonneg), fun t p x h => ?_⟩
  rw [smul_add, smul_smul]
  refine ((Maass.AllFields.SizeOn.pow_le _ (RankTwoForms.Planes.Width.ratio_len _ p.le) (.of_forall fun _ => le_rfl)).mul (.of_conj (x := fun i => d ^ ⌊t * τ.N i⌋₊ * x i) K.toSubfield
    (h.mono fun i h => ⟨mul_mem (pow_mem (intCast_mem ..) _) (norm h).1, by simpa [Nat.log_pow] using (whole h).2, fun σ => ?_⟩))).congr (by simp [RankTwoForms.Planes.Width.len, ne])
  grw [map_mul, map_pow, norm_mul, norm_pow, (norm h).2, big _ (.inl rfl), ← Real.log_le_iff_le_exp (by positivity), mul_right_comm]
  nth_grw 3 [← Nat.floor_le (a := t * τ.N i) (by positivity)]
  simp [Real.log_mul]; linarith

theorem Slow.size {x : I → Qbar} (h : Slow n w x) (B : ℕ) {ε : ℝ} (pos : 0 < ε) : ∃ D ≥ 0, ddeg D ≤ ε ∧ ∀ᶠ K : ℕ in atTop, ∀ y : τ → Qbar,
    (∀ᶠ i in τ.𝒰, y i = 0 ∨ ∃ a, K * n a ≤ B * τ.N i ∧ w a ≤ B * τ.N i ∧ x a = y i) → matrices.Size D y := by
  obtain ⟨S, fin, h⟩ := h
  obtain ⟨D, p, size⟩ := exists_size fin
  obtain ⟨t, pt, small⟩ := exists_pos_mul_lt pos (ddeg D)
  have big := (tendsto_natCast_atTop_atTop.atTop_mul_const pt).eventually_gt_atTop (3 * B) |>.and (eventually_gt_atTop 0)
  obtain ⟨k, hk, pk⟩ := big.exists
  obtain ⟨c, ⟨C, few⟩, h⟩ := h k pk
  refine ⟨t • D, smul_nonneg pt.le p, by simpa [mul_comm] using small.le, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const pt).eventually_gt_atTop (3 * (C * B)), eventually_gt_atTop 0] with K hK pK y m
  refine size t pt y ?_
  filter_upwards [m, ((tendsto_natCast_atTop_atTop.comp τ.tendsto_N).const_mul_atTop pt).eventually_ge_atTop (3 * C)] with i m l
  obtain z | ⟨a, u, v, e⟩ := m
  · exact z ▸ .le .zero (by simp)
  refine e ▸ (h a).le ?_
  grw [few a, C.lt_two_pow_self, ← pow_mul, ← pow_add]; apply Nat.pow_le_pow_right two_pos
  have thin {K B n : ℕ} (p : 0 < K) (h : 3 * B < K * t) (u : K * n ≤ B * τ.N i) : 3 * n ≤ t * τ.N i :=
    le_of_mul_le_mul_left (a := (K : ℝ)) (by rify at u; nlinarith only [h, u, (τ.N i).cast_nonneg (α := ℝ)]) (by simpa)
  have r := thin pk hk ((Nat.mul_div_le ..).trans v); have s := thin (B := C * B) (n := C * n a) pK (mod_cast hK) (by grw [mul_left_comm, u, mul_assoc])
  exact Nat.le_floor (by push_cast [Function.comp] at *; linarith)

end Arakelov.Eigen
