import Gln.GaussianModel.FiniteCovers.GenericPrime.CellTests.Defs
import Gln.GaussianModel.FiniteCovers.GenericPrime.CellTests.Cells
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Tests

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Isolation Probes Set Real
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z}

theorem price_strip_cellFlag_onFibre_bound {w : ℕ} {h ξ ℓ ε η b : ℝ} {τ : Z → L.SubspaceFlag} (B : Below P w (strip h ξ ℓ) b τ) (pb : 1 ≤ b) (probe : P.IsTestProfile (strip h ξ ℓ) ξ η)
    (k : P.IsTest w h ξ ℓ ε fun z => onFibre P w (τ z)) (l : ℓ ≤ η) (e : ε ≤ η) :
    P.TruncatedHeightBoundPrice w (strip h ξ ℓ) b (b * (2 * η)) (cellFlag (P.K w) (strip h ξ ℓ) fun z => onFibre P w (τ z)) := by
  obtain ⟨z, d, H⟩ := k
  have n : 0 ≤ η := dist_nonneg.trans (d.trans e)
  have c := comass_nonneg probe.profile.profile
  have step (t) : (z ⊓ const b ⊔ const (-b)) t = if t ≤ -b then ⊤ else if t ≤ b then z t else ⊥ := by split_ifs <;> simp [*, Flag.const_apply]
  refine ⟨z ⊓ const b ⊔ const (-b), le_trans ?_ (d.trans (by nlinarith)), lawSupportedIn_Icc_iff.2 ⟨by simp [Flag.const_apply], fun t g => by rw [step]; grind⟩, fun t => ?_⟩
  · refine (integrates_dist _ _).le (integrates_dist _ _) fun t => ?_
    have val := B.fibred.val_cellFlag' (B.stepwise.comp (onFibre P w)) B.share t
    rw [step]; split_ifs with a g
    · simp only [(few_onFibre_of_few (B.light _).few).eq_top a, B.fibred.cellwise_const, top_sup_eq] at val
      exact (dist_eq_zero.2 (Jets.ext val)).trans_le dist_nonneg
    · rfl
    · simp only [(few_onFibre_of_few (B.light _).few).eq_bot (not_le.1 g), B.fibred.cellwise_const, bot_sup_eq] at val
      exact (dist_eq_zero.2 (Jets.ext val)).trans_le dist_nonneg
  rw [step, mul_div_cancel_left₀ _ (by positivity)]; split_ifs
  · exact ⟨Class.top _, Degrees.ht_top.trans_le (mul_nonneg c (by linarith [B.fibred.rk_jets_top B.pos]))⟩
  · exact (H t).imp_right (·.trans (mul_le_mul_of_nonneg_left (by linarith) c))
  obtain ⟨f, E⟩ := P.fin_of_energy_le (mul_nonneg n c) probe.energy
  have one : (1 : ℝ) ≤ w := by linarith [B.pos, B.width]
  have := P.ht_K (w := w) (by exact_mod_cast one) f (by linarith [B.width])
  refine ⟨P.isBundle_K w f, le_of_mul_le_mul_left (this.trans_le ?_) (one_pos.trans_le one)⟩
  rw [rk_bot]; nlinarith [mul_nonneg n c, mul_nonneg B.pos.le c]

theorem IsTest.below {c : Comb} {m m' : Mark P} {i p T A h δ ε x y τ} (I : IsTest c i p T A h δ ε x y m m' τ) (mem : h ∈ Ioc 0 1) :
    Below P c.w (strip h (c.ξ i + log p) c.ℓ) c.b τ := by
  have ms : mass (strip h (c.ξ i + log p) c.ℓ : Z → ℝ) = h * c.ℓ := by rw [FiniteCoverTheory.Cells.mass_strip (by linarith [c.ℓ_pos])]; ring
  exact ⟨FiniteCoverTheory.Cells.isOpenProfile_strip mem.1.le _ _, ms ▸ mul_pos mem.1 c.ℓ_pos, by rw [ms]; push_cast; nlinarith [mem.2, c.ℓ_le_half, c.ℓ_pos, c.b_pos],
    I.stepwise, I.light⟩

theorem seen_eq (c : Comb) (m : Fin c.J → Mark P) (t θ) : (c.marking m t).seen θ = fun z => (c.marking m t).N (z * θ⁻¹) := by
  refine funext fun z => ite_eq_right_iff.2 fun e => ?_
  have n (i) : Z.pos (z * θ⁻¹) ∉ c.interval i := fun a => Comb.profile_ne a e
  simp only [Comb.marking, n, ↓reduceIte, Finset.inf_top]

theorem passes_test (rate : HasRate P.D P.θ) : ∃ C : ℕ, ∀ ⦃c : Comb⦄ ⦃k : Fin c.J → Mark P⦄ ⦃t Q R H i p T A h δ ε x y m m' τ⦄,
    IsTest c i p T A h δ ε x y m m' τ → c.IsBoundedMarkedComb k t Q R h (c.ξ i + log p) → R * Q ^ C ≤ exp (c.ξ i + log p) → (∀ j, k j ≠ c.free → k j ∈ ({m, m'} : Set _)) →
    δ ∈ Icc 0 1 → y ≤ 1 → ε ≤ toleranceBound c.b → (∀ j, c.h j ≤ H) → H ∈ Icc 0 Q →
    -(C * c.w * (2 * δ + c.b * toleranceBound c.b + c.b * (2 * toleranceBound c.b)) + 3 * H * ∑ q ∈ T, log q / q) ≤
      pair ((c.marking k t).on c.w (strip h (c.ξ i + log p) c.ℓ)) (cellFlag (P.K c.w) _ fun z => onFibre P c.w (τ z)) := by
  obtain ⟨C, zeros⟩ := P.zeros_flag rate
  refine ⟨C + 3, fun c k t Q R H i p E A h δ ε x y m m' τ I T far two d y1 e le mem => ?_⟩
  have B := T.bounded
  have q := B.pos
  have b := c.b_pos
  have pw {n} (l : n ≤ C + 3) : R * Q ^ n ≤ exp (c.ξ i + log p) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [B.large]) l) (by linarith [T.one_le])).trans far
  have high : 3 * log Q ≤ c.ξ i + log p := by
    simpa using log_le_log (by positivity) ((le_mul_of_one_le_left (by positivity) T.one_le).trans (pw (n := 3) (by omega)))
  have W := I.below T.mem
  have ms : mass (strip h (c.ξ i + log p) c.ℓ : Z → ℝ) = h * c.ℓ := by rw [FiniteCoverTheory.Cells.mass_strip (by linarith [c.ℓ_pos])]; ring
  have pos {z : Z} {ξ} (k : strip h ξ c.ℓ z ≠ 0) : Z.pos z ∈ Ioo ξ (ξ + c.ℓ) := mem_of_indicator_ne_zero (s := Z.pos ⁻¹' _) k
  have pr : (c.marking k t).Probed c.w (strip h (c.ξ i + log p) c.ℓ) (c.ξ i + log p) (toleranceBound c.b) Q R :=
    { free := B.free T.probe.profile (fun z k => by linarith [(pos k).1, B.one_le_log])
        (by rw [ms]; push_cast; nlinarith [T.mem.2, c.ℓ_le_half, c.ℓ_pos])
      probe := T.probe, width := by simpa [Comb.mass_profile] using B.b, le_mass := ms ▸ T.mass, one_le := T.one_le, cost := T.cost }
  obtain ⟨s, f, thin⟩ := T.thin
  refine le_trans ?_ (zeros (δ := 2 * δ) (B := 3) E pr
    (B.combed_on s f le_rfl T.mem.1.le thin (fun u => (variation_strip T.mem.1.le _ _ u).trans ?_) le mem) (pw (by omega)) b
    (price_strip_cellFlag_onFibre_bound W (by exact_mod_cast b) T.probe I.cheap c.ℓ_le e) (by linarith [d.1]) zero_le_three fun q g θ conj _ => ?_)
  · have := tolerance_pos₂ (b := c.b) (by exact_mod_cast b)
    have := d.1
    gcongr; omega
  · rw [← mul_assoc]; gcongr; linarith [T.mem.2, B.large]
  rw [seen_eq]
  refine W.mean_sub_le ((c.marking k t).stepwise.mul_right _) (fun _ => (c.marking k t).inW _) fun z a φ F => ?_
  have mean := (F.mean_eq z).trans_le (I.mean z)
  split_ifs with n
  · have := (F.norm_eq z).trans_le (le_of_sq_le_sq (b := 2) (by linarith [I.norm z, d.2]) zero_le_two)
    linarith [neg_le_of_abs_le ((abs_meanOn_le _ (jet (P.K c.w φ) ((c.marking k t).N (z * θ⁻¹)))).trans
      (mul_le_mul this (sqrt_le_one.2 (Jets.rk_le_one _)) (sqrt_nonneg _) zero_le_two)), d.2]
  by_cases marked : (c.marking k t).Marked (z * θ⁻¹)
  · obtain ⟨j, u, ne⟩ := Comb.exists_of_marked marked
    obtain ⟨κ, l, M⟩ := I.silent q g n θ (z * θ⁻¹) conj marked.1
      (by rw [inv_mul_cancel_right]; exact ⟨by linarith [(pos a).1], by linarith [(pos a).2]⟩) _ (two j ne) (threshold c.b (t j))
    have := (M F.profile F.pos F.width).1
    rw [inv_mul_cancel_right, map_ind, Flag.pair_comm, pair_ind, ← Comb.marking_N u] at this
    linarith
  · have : (c.marking k t).N (z * θ⁻¹) = ⊤ :=
      (congrFun (seen_eq c k t θ) z).symm.trans (ite_eq_left_iff.2 fun a => not_not.1 fun n => marked ⟨a, n⟩)
    simpa [this] using d.1

end FiniteCoverTheory.Generic
