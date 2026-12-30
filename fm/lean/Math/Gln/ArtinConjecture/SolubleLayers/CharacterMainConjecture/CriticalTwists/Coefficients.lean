import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.Chart
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Main

noncomputable section
namespace ArtinSoluble.C.Crit
open Mix Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]
  (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E]
open Rec.LF IsLocalRing
open Rec (CompletedUnramifiedIntegers CompletedUnramifiedField)

theorem norm_p : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem wr_le_integers : Z.WittSubring p ≤ Rec.padicComplexIntegers₄ p := Subring.topologicalClosure_minimal _ (Subring.closure_le.2 fun _ ⟨n, a, b⟩ =>
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero fun e => a (e ▸ dvd_zero _), b⟩).norm_eq_one.le) (Rec.IsRingOfIntegersOfClosed.closed (R := Rec.padicComplexIntegers₄ p))

theorem exists_alg {y : ℂ_[p]} (h : IsIntegral ℚ_[p] y) : ∃ x, algebraMap (Qp p) ℂ_[p] x = y :=
  h.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)

theorem exists_digit {x : ℂ_[p]} (h : ‖x‖ ≤ 1) : ∃ w : Z.WittSubring p, w.1 ∈ CompletedUnramifiedField p E ∧ ‖x - w‖ < 1 := by
  obtain h | h := h.lt_or_eq
  · exact ⟨0, zero_mem _, by simpa⟩
  obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_factorial h)).eventually_lt_const one_pos).exists
  have : NeZero n.factorial := ⟨n.factorial_ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] n.factorial
  obtain ⟨y, hy, near⟩ : ∃ y : ℂ_[p], y ^ n.factorial = 1 ∧ ‖x - y‖ < 1 := by
    by_contra! c
    rw [← one_pow (M := ℂ_[p]) n.factorial, hζ.pow_sub_pow_eq_prod_sub_mul _ _ n.factorial_pos, norm_prod] at hn
    exact hn.not_ge (Finset.one_le_prod₀ fun y m => by simpa using c y ((Polynomial.mem_nthRootsFinset n.factorial_pos _).1 m))
  obtain ⟨y, rfl⟩ := exists_alg (.of_pow n.factorial_pos (hy ▸ isIntegral_one))
  replace hy : y ^ n.factorial = 1 := (algebraMap _ ℂ_[p]).injective (by rwa [map_pow, map_one])
  have pr : p.Prime := Fact.out
  obtain ⟨a, m, nd, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.factorial_ne_zero p pr.ne_one
  have cop := pr.coprime_iff_not_dvd.2 nd
  obtain ⟨r, s, bez⟩ := (cop.pow_left a).isCoprime
  have ny := (isOfFinOrder_iff_pow_eq_one.2 ⟨_, n.factorial_pos, hy⟩).norm_eq_one
  obtain ⟨y, rfl⟩ := IsUnit.of_pow_eq_one hy n.factorial_ne_zero
  replace hy : ∀ (i j : ℤ) (l : ℕ), i * l = (p ^ a * m : ℕ) * j → (y ^ i) ^ l = 1 := fun i j l h => by
    rw [← zpow_natCast, ← zpow_mul, h, zpow_mul, zpow_natCast, ← e, show y ^ _ = 1 from Units.ext hy, one_zpow]
  have w1 : algebraMap _ ℂ_[p] (y ^ (-s * m + 1)).1 ^ m = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hy _ r _ (by rw [Nat.cast_mul]; linear_combination -m * bez)]; simp
  refine ⟨⟨_, subset_closure (Subring.subset_closure ⟨m, nd, w1⟩)⟩, subset_closure (Subring.subset_closure (.inr ⟨m.totient,
    Nat.totient_pos.2 (Nat.pos_of_ne_zero fun e => nd (e ▸ dvd_zero _)), (pow_eq_pow_of_modEq (Nat.ModEq.pow_totient cop) w1).trans (pow_one _)⟩)), ?_⟩
  rw [← sub_add_sub_cancel x (algebraMap _ ℂ_[p] y.1)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt near ?_)
  rw [← map_sub, norm_algebraMap', norm_sub_rev, zpow_add_one, Units.val_mul, ← sub_one_mul, norm_mul, ny, mul_one]
  exact PointsOnArcs.root_near (hy _ (-s) (p ^ a) (by push_cast; ring))

theorem exists_basis : ∃ (ϖ : Qp p) (e : ℕ), ‖ϖ‖ ≤ 1 ∧ ∀ x : CompletedUnramifiedIntegers p E, ∃ c : Fin e → Z.WittSubring p, x.1 = ∑ i, c i * algebraMap _ ℂ_[p] ϖ ^ i.1 := by
  obtain ⟨π, π0, lt, mem, dis⟩ := exists_unif_Wf p E
  rw [← norm_pos_iff] at π0
  obtain ⟨ϖ, m, near⟩ := Metric.mem_closure_iff.1 (mem 1) _ π0
  rw [zpow_one, dist_eq_norm] at near
  rw [← norm_eq_of_near near] at π0 lt dis
  obtain ⟨y, ey⟩ := exists_alg ((Subring.closure_le (t := (integralClosure ℚ_[p] ℂ_[p]).toSubring)).2 (by
    rintro x (⟨τ, a, rfl⟩ | ⟨n, n0, e⟩)
    · exact (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a).map τ
    · exact IsAlgebraic.isIntegral ⟨_, FiniteField.X_pow_card_pow_sub_X_ne_zero ℚ_[p] n0.ne' (Fact.out : p.Prime).one_lt, by simp [e]⟩) m)
  replace m : ϖ ∈ CompletedUnramifiedField p E := subset_closure m
  have dv : ∀ a ∈ CompletedUnramifiedField p E, ∀ b ∈ CompletedUnramifiedField p E, b ≠ 0 → ‖a‖ ≤ ‖b‖ → ∃ r : CompletedUnramifiedIntegers p E, a = b * r := fun a ha b hb b0 h =>
    ⟨⟨a * b⁻¹, (CompletedUnramifiedField p E).mul_mem ha (inv_mem_Wf hb), (norm_div a b).trans_le (div_le_one_of_le₀ h (norm_nonneg _))⟩, (mul_div_cancel₀ a b0).symm⟩
  have dig : ∀ n (x : CompletedUnramifiedIntegers p E), ∃ (c : Fin n → Z.WittSubring p) (r : CompletedUnramifiedIntegers p E), x.1 = ∑ i, c i * ϖ ^ i.1 + ϖ ^ n * r := fun n x => by
    induction n with
    | zero => exact ⟨0, x, by simp⟩
    | succ n ih =>
      obtain ⟨c, r, e⟩ := ih
      obtain ⟨w, hw, l⟩ := exists_digit E r.2.2
      replace hw := (CompletedUnramifiedField p E).sub_mem r.2.1 hw
      obtain ⟨s, hs⟩ := dv _ hw ϖ m (norm_pos_iff.1 π0) (by
        by_cases z : r.1 - w = 0
        · simp [z]
        obtain ⟨j, e⟩ := dis _ hw z
        rw [e] at l ⊢
        simpa using zpow_le_zpow_right_of_le_one₀ π0 lt.le (show 1 ≤ j from (zpow_lt_one_iff_right_of_lt_one₀ π0 lt).1 l))
      exact ⟨Fin.snoc c w, s, by simp [Fin.sum_univ_castSucc]; linear_combination e + ϖ ^ n * hs⟩
  have p0 : (p : ℂ_[p]) ≠ 0 := NeZero.ne _
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 p0) lt
  choose c r dig using dig e
  choose R eR using fun x => dv (ϖ ^ e * r x) (mul_mem (pow_mem m e) (r x).2.1) p (natCast_mem _ _) p0
    ((norm_mul_le_of_le ((norm_pow _ _).trans_le he.le) (r x).2.2).trans (mul_one _).le)
  have sm : ∀ f : ℕ → ℂ_[p], (∀ n, ‖f n‖ ≤ 1) → Summable fun n => p ^ n * f n := fun f h =>
    .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) (norm_p (p := p))) fun n => (norm_mul_le_of_le (norm_pow _ _).le (h n)).trans (mul_one _).le
  refine ⟨y, e, by rw [← norm_algebraMap' ℂ_[p], ey]; exact lt.le, fun x => ⟨fun i => ⟨∑' n, (p : ℂ_[p]) ^ n * c (R^[n] x) i,
    tsum_mem (Subring.isClosed_topologicalClosure _) fun n => mul_mem (pow_mem (natCast_mem _ _) _) (c _ i).2⟩, ?_⟩⟩
  have s := (sm _ fun n => (R^[n] x).2.2).hasSum
  replace s := s.sub ((hasSum_nat_add_iff' 1).2 s)
  refine .trans (by simp) (s.unique ((hasSum_sum fun i _ => (sm _ fun n => wr_le_integers (c (R^[n] x) i).2).hasSum.mul_right _).congr_fun fun n => ?_))
  simp only [mul_assoc, ← Finset.mul_sum, ey, Function.iterate_succ_apply']
  linear_combination (p : ℂ_[p]) ^ n * (dig (R^[n] x) + eR (R^[n] x))

theorem inside (𝒞 : Z.Coeffs B) {W : Type} [CommRing W] [Algebra W (𝕌 p)]
    (h : ∀ b, ∃ c : ℕ → CompletedUnramifiedIntegers p E, Ultra.HasLim (fun m => (c m).1) (algebraMap W (𝕌 p) b)) : Inside W 𝒞 := by
  obtain ⟨ϖ, e, le, H⟩ := exists_basis E
  choose c H using H
  refine ⟨{algebraMap _ _ ϖ}, by simpa using P.Bdry.isIntegral_of_le 𝒞.bd le, fun b => ?_⟩
  obtain ⟨x, hx⟩ := h b
  choose l hl using fun i => Ultra.exists_hasLim (.of_forall fun m => wr_le_integers (c (x m) i).2)
  choose a ha using fun i => (𝒞.range_j _).2 ⟨_, hl i⟩
  refine ⟨∑ i, 𝒞.bd.j (a i) * algebraMap _ _ ϖ ^ i.1, sum_mem fun i _ => mul_mem (Subring.subset_closure (by simp)) (pow_mem (Subring.subset_closure (by simp)) _),
    Ultra.HasLim.unique ?_ hx⟩
  simp only [map_sum, map_mul, ha, H, ← map_pow, 𝒞.emb_alg]
  exact .sum _ fun i _ => (hl i).mul (.const _)

end ArtinSoluble.C.Crit
