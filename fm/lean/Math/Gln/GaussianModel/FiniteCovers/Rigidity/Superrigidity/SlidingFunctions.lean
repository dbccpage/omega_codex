import Gln.GaussianModel.FiniteCovers.Rigidity.Superrigidity.Defs
import Gln.GaussianModel.FiniteCovers.Rigidity.Superrigidity.LastDigitControls
import Gln.GaussianModel.FiniteCovers.Rigidity.YoungMeasures.Main
import Gln.GaussianModel.FiniteCovers.Rigidity.YoungMeasures.Regions

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function Filter Topology
open Entropy (Leads)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [ProperSpace 𝕜] {χ : 𝕜 →+ UnitAddCircle} {ℓ N b : ℕ} [Fact ℓ.Prime]
  {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} [SlidingFunctions.Values T] {R : Digits L ℓ}
  (c : Leads R) {M : Frame Z}

theorem IsBase.exists_flat [NeZero N] (base : IsBase χ b) {ε : ℝ} (p : 0 < ε) : ∃ d, ∀ φ : Fin d → Z → 𝕜, (∀ k, φ k ∈ slidingFunctions₂ χ b N c M T) →
    (∀ a : Fin d → 𝕜, (∀ᵐ ζ, ∑ k, a k * φ k ζ = 0) → a = 0) → ∃ κ, IsRegion κ ∧ ∀ᶠ I in atTop, ∀ W e, IsRun ‖(b : 𝕜)‖ κ I W e →
      M.coh W T c (b ^ ·) N 0 ≤ M.coh (only W (b ^ · ≠ b ^ e)) T c (b ^ ·) N 0 + 2 * ((c.C + 4) / √N) + 9 * ε := by
  have P : 0 < ((ℓ : ℝ) ^ N)⁻¹ / 2 := by have := base_pos (ℓ := ℓ); positivity
  choose w lift using fun a : ZMod (ℓ ^ N) => base.dense.exists_dist_lt a.toAddCircle P
  obtain ⟨K, K₀, gap₁⟩ := base.exists_gap N c M (‖w‖ + ((ℓ : ℝ) ^ N)⁻¹ / 2)
  obtain ⟨d, n, many⟩ := ((eventually_ne_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).sqrt.mul_const (1 + K)).eventually_le_const (u := ε) (by simpa))).exists
  have : NeZero d := ⟨n⟩
  refine ⟨d, fun φ m indep => ?_⟩
  obtain ⟨ψ, span, sets⟩ := exists_dual (m · |>.1.1) indep
  replace m k : ψ k ∈ slidingFunctions₂ χ b N c M T := Submodule.span_le.2 (Set.range_subset_iff.2 m) (span k)
  obtain ⟨η, q, tol⟩ := exists_pos_mul_lt P (d * ‖w‖)
  let S l := {ζ | ∀ k, ‖ψ k ζ - if k = l then 1 else 0‖ ≤ min η 3⁻¹}
  have meas l : MeasurableSet (S l) := by
    simp only [S, Set.ofPred_forall]; exact .iInter fun k => measurableSet_le ((m k).1.1.sub_const _).norm measurable_const
  obtain ⟨j, B, J, regions⟩ := exists_regions meas (fun l => sets l _ (by positivity)) fun k l n => Set.disjoint_left.2 fun ζ x y => by
    have x := (x k).trans (min_le_right ..); have y := (y k).trans (min_le_right ..)
    have := norm_sub_le_of_le y x; norm_num [n] at this
  obtain ⟨U, -, u⟩ := exists_controls (ℓ := ℓ) (ZMod (ℓ ^ N)) (Nat.card_zmod _) ∅
  let y ζ x := ∑ k : Fin d, w ((U k).read x) * ψ k ζ
  have near {ζ l} (h : ζ ∈ S l) x : ‖y ζ x - w ((U l).read x)‖ ≤ ((ℓ : ℝ) ^ N)⁻¹ / 2 := le_trans (by
    simpa [mul_sub, mul_assoc] using norm_sum_le_of_le .univ fun (k : Fin d) _ =>
      norm_mul_le_of_le (norm_le_pi_norm w ((U k).read x)) ((h k).trans (min_le_left ..))) tol.le
  choose A bdd using fun k => (m k).1.2 B
  obtain ⟨K', K₁, gap₂⟩ := base.exists_gap N c M (∑ k, ‖w‖ * A k)
  obtain ⟨a, o, l⟩ := exists_pos_mul_lt one_pos K'
  obtain ⟨κ, k, sup, rare, parts⟩ := regions _ (lt_min o p)
  have bad : MeasurableSet {ζ | ζ ∉ S (j ζ)} := by
    convert MeasurableSet.iUnion fun l => (J (.singleton l)).diff (meas l); ext; simp
  have mean (s t : ℝ) : ∫ ζ, κ ζ * ({ζ | ζ ∉ S (j ζ)}.indicator (fun _ => s) ζ + t) = (∫ ζ in {ζ | ζ ∉ S (j ζ)}, κ ζ) * s + t := by
    simp only [mul_add, ← Set.indicator_mul_right]
    rw [integral_add ((k.confined.integrable_volume.mul_const _).indicator bad) (k.confined.integrable_volume.mul_const _), integral_indicator bad,
      integral_mul_const, integral_mul_const, k.integral, one_mul]
  let Δ := ∑ k : Fin d, spread χ b (fun _ x => w ((U k).read x)) (ψ k)
  have keeps : Keeps b N c M T ‖(b : 𝕜)‖ Δ := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun k _ => (m k).2 _ ((U k).finitary.map w)
  have E e i ζ x : Δ e i ζ x = χ ((b : 𝕜) ^ i / b ^ e * y ζ x) := by simp [Δ, y, spread, Finset.mul_sum]
  obtain ⟨_, q, free⟩ := keeps.le k ε p
  obtain ⟨C, top⟩ := k.confined.bounded
  refine ⟨κ, k, ?_⟩
  filter_upwards [free, (((tendsto_pow_atTop (n := 8) (by simp)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop (d * C)).eventually_le_const p]
    with I free price W e r
  replace free := free W e r 0 .zero (by linarith); rw [zero_add] at free
  obtain ⟨_, -, _, gap₁⟩ := gap₁ ε p; obtain ⟨_, -, -, gap₁⟩ := gap₁ κ I W e r
  obtain ⟨_, -, _, gap₂⟩ := gap₂ ε p; obtain ⟨_, -, -, gap₂⟩ := gap₂ κ I W e r
  have v := (r.separate k base.two_le).coh_le_only (U := fun l : Fin d => U l) T c M (keeps.shift e) r.mem (u.comp_of_injective Fin.val_injective) J bad
    (fun ζ s x => by
      rw [E, div_self (pow_ne_zero _ base.ne_zero), one_mul]
      refine (dist_triangle_right _ _ _).trans ((add_le_add ?_ (lift _).le).trans_eq (add_halves _))
      rw [dist_eq_norm, ← map_sub]; exact (base.norm_le _).trans (near (not_not.1 s) x))
    (fun ζ => le_of_abs_le (top ζ)) (((BddReal.const K').indicator bad).add (.const K)) fun n ζ z => by
      by_cases s : ζ ∈ {ζ | ζ ∉ S (j ζ)}
      · rw [Set.indicator_of_mem s]
        exact le_add_of_le_of_nonneg (gap₂ n _ _ ζ (fun _ => y ζ) (keeps.shift e) .zero (by simp [E]) fun _ x =>
          norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (norm_le_pi_norm ..) (bdd k ζ (sup ζ z))).1 K₀
      · rw [Set.indicator_of_notMem s, zero_add]
        exact (gap₁ n _ _ ζ (fun _ => y ζ) (keeps.shift e) .zero (by simp [E]) fun _ x =>
          (norm_le_insert' ..).trans (add_le_add (norm_le_pi_norm ..) (near (not_not.1 s) x))).1
  rw [show (2 : Z → ℝ) = fun _ => 2 from rfl, mean, mean] at v
  rw [le_min_iff] at rare
  have nn (s : Set Z) : 0 ≤ ∫ ζ in s, κ ζ := integral_nonneg k.nonneg
  have h₁ : √(∑ l, (∫ ζ in {ζ | j ζ = l}, κ ζ) ^ 2) * ((∫ ζ in {ζ | ζ ∉ S (j ζ)}, κ ζ) * K' + K) ≤ ε := by
    have := nn {ζ | ζ ∉ S (j ζ)}
    refine le_trans ?_ many; gcongr
    · exact (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (nn _) (parts l) 2).trans_eq (by simp; field_simp; norm_num)
    · linarith [mul_le_mul_of_nonneg_right rare.1 K₁]
  have h₂ : d * C / W.price * W.index.card ^ 2 ≤ ε := by
    have := (abs_nonneg _).trans (top 1); have := r.one_le
    calc _ ≤ d * C / I ^ 10 * I ^ 2 := by rw [r.price]; gcongr; exact r.card_le
      _ = d * C / I ^ 8 := by field_simp
      _ ≤ _ := price
  linarith [rare.2, M.coh_le_zero (N := N) (only W (b ^ · ≠ b ^ e)) T c (b ^ ·) (keeps.shift e)]

theorem Frame.Integral.slidingFunctions_ae_linearDependent [LieValues T] (h : M.Integral T) (base : IsBase χ b) : ∃ N ≠ 0, ∃ d, ∀ φ : Fin d → Z → 𝕜, (∀ k, φ k ∈ slidingFunctions₂ χ b N c M T) →
    ∃ a : Fin d → 𝕜, a ≠ 0 ∧ ∀ᵐ ζ, ∑ k, a k * φ k ζ = 0 := by
  obtain ⟨a, p, l⟩ := h.exists_increment c base.two_le ‖(b : 𝕜)‖
  obtain ⟨ε, p, e⟩ := exists_pos_mul_lt p 11
  obtain ⟨N, n, l, s⟩ := ((eventually_ne_atTop 0).and (l.and
    (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (c.C + 4)).eventually_le_const p))).exists
  have : NeZero N := ⟨n⟩
  refine ⟨N, n, (base.exists_flat (N := N) (T := T) (M := M) c p).imp fun d w φ m => by_contra fun f => ?_⟩
  obtain ⟨κ, k, w⟩ := w φ m fun a e => by_contra fun n => f ⟨a, n, e⟩
  obtain ⟨I, w, W, j, r, l⟩ := (w.and (l κ k)).exists
  simp only [comp_apply] at s; linarith [w W j r]

end FiniteCoverTheory.Rigid
