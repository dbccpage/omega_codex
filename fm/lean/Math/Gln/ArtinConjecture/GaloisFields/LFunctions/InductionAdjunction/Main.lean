import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_adj
open ArtinGalois.Pair
variable {F : Type} [Field F] [NumberField F]

def gm (T : Finset (RamanujanSelberg.Pl F)) (C ϑ : ℝ) (p : RamanujanSelberg.Pl F × ℕ) : ℝ :=
  ∑ v ∈ T, if p.1 = v then C * (RamanujanSelberg.q v ^ (-(2 * ϑ))) ^ (p.2 + 1) else 0

theorem gm_nn (T : Finset (RamanujanSelberg.Pl F)) {C : ℝ} (hC : 0 ≤ C) (ϑ : ℝ) (p : RamanujanSelberg.Pl F × ℕ) : 0 ≤ gm T C ϑ p :=
  Finset.sum_nonneg fun v _ => by have := qpos v; split_ifs <;> positivity

theorem gm_sum (T : Finset (RamanujanSelberg.Pl F)) (C : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) : Summable (gm T C ϑ) := by
  refine summable_sum fun v _ => ?_
  have hq := qpos v
  have h1 : RamanujanSelberg.q v ^ (-(2 * ϑ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard₁₈ v) (by linarith)
  refine ((Prod.mk_right_injective v).summable_iff (f := fun p : RamanujanSelberg.Pl F × ℕ =>
    if p.1 = v then C * (RamanujanSelberg.q v ^ (-(2 * ϑ))) ^ (p.2 + 1) else 0) ?_).1 ?_
  · rintro ⟨w, j⟩ hw
    have : w ≠ v := fun e => hw ⟨j, by rw [e]⟩
    simp [this]
  · simp only [Function.comp_def, if_pos]
    exact (((summable_geometric_of_lt_one (by positivity) h1).comp_injective Nat.succ_injective).mul_left C)

theorem bd2 {T : Finset (RamanujanSelberg.Pl F)} {a b : Dat F} {C C' ϑ : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (ha : ∀ v m, 0 < m → ‖a v m‖ ≤ C * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m))
    (hb : ∀ v m, 0 < m → ‖b v m‖ ≤ C' * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m))
    {z : ℂ} (hz : 0 ≤ z.re) {p : RamanujanSelberg.Pl F × ℕ} (hp : p.1 ∈ T) : ‖term a b z p‖ ≤ gm T (C * C') ϑ p := by
  have hq := qpos p.1
  have h : gm T (C * C') ϑ p = C * C' * (RamanujanSelberg.q p.1 ^ (-(2 * ϑ))) ^ (p.2 + 1) := by
    simp [gm, hp]
  rw [h, norm_term, div_le_iff₀ (by positivity)]
  refine (mul_le_mul (ha _ _ (Nat.succ_pos _)) (hb _ _ (Nat.succ_pos _)) (norm_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_natCast _ (p.2 + 1), ← Real.rpow_mul hq.le]
  have e : C * RamanujanSelberg.q p.1 ^ ((1 / 2 - ϑ) * ((p.2 + 1 : ℕ) : ℝ)) * (C' * RamanujanSelberg.q p.1 ^ ((1 / 2 - ϑ) * ((p.2 + 1 : ℕ) : ℝ))) =
      C * C' * RamanujanSelberg.q p.1 ^ (-(2 * ϑ) * ((p.2 + 1 : ℕ) : ℝ)) * RamanujanSelberg.q p.1 ^ (((p.2 + 1 : ℕ) : ℝ)) := by
    rw [mul_mul_mul_comm, mul_assoc (C * C'), ← Real.rpow_add hq, ← Real.rpow_add hq]
    congr 2; ring
  rw [e]
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by linarith [(p.2.cast_nonneg : (0 : ℝ) ≤ p.2)]))
  refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₁₈ _).le ?_
  nlinarith [(p.2.cast_nonneg : (0 : ℝ) ≤ p.2)]

theorem bd_pos {ϑ : ℝ} {a : Dat F} (h : Bd ϑ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v m, 0 < m → ‖a v m‖ ≤ C * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, fun v m hm => (hC v m hm).trans ?_⟩
  have := qpos v
  gcongr
  exact le_max_left _ _

theorem pair_ae {a a' b : Dat F} {c : ℂ} {ϑ : ℝ} (hϑ : 0 < ϑ) (ha : Bd ϑ a) (ha' : Bd ϑ a') (hb : Bd ϑ b)
    (he : EqAtAlmostAllPlaces a a') (h : Pair a b c) : Pair a' b c := by
  obtain ⟨cva, cvb, hl⟩ := h
  obtain ⟨A, A0, hA⟩ := bd_pos ha
  obtain ⟨A', A0', hA'⟩ := bd_pos ha'
  obtain ⟨B, B0, hB⟩ := bd_pos hb
  let T : Finset (RamanujanSelberg.Pl F) := (eventually_cofinite.1 he).toFinset
  have hT : ∀ p : RamanujanSelberg.Pl F × ℕ, p.1 ∉ T → a p.1 (p.2 + 1) = a' p.1 (p.2 + 1) := by
    intro p hp
    have : ∀ m, 0 < m → a p.1 m = a' p.1 m := by simpa [T] using hp
    exact this _ (Nat.succ_pos _)
  have cva' : Conv a' := by
    intro x hx
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) ((cva x hx).add (gm_sum T (A' * A') hϑ))
    by_cases hp : p.1 ∈ T
    · exact (bd2 A0' A0' hA' hA' (by simpa using hx.le) hp).trans (le_add_of_nonneg_left (norm_nonneg _))
    · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (gm_nn T (mul_nonneg A0' A0') ϑ p))
      simp only [term, hT p hp]
  refine ⟨cva', cvb, ?_⟩
  let g := fun p => gm T (A' * B) ϑ p + gm T (A * B) ϑ p
  have gs : Summable g := (gm_sum T (A' * B) hϑ).add (gm_sum T (A * B) hϑ)
  have hd : ∀ x : ℝ, 0 < x → ‖Z a' b x - Z a b x‖ ≤ ∑' p, g p := by
    intro x hx
    have hz : 0 < (x : ℂ).re := by simpa using hx
    rw [Z, Z, ← (summable_term cva' cvb hz).tsum_sub (summable_term cva cvb hz)]
    refine tsum_of_norm_bounded gs.hasSum fun p => ?_
    by_cases hp : p.1 ∈ T
    · exact (norm_sub_le _ _).trans (add_le_add (bd2 A0' B0 hA' hB hz.le hp) (bd2 A0 B0 hA hB hz.le hp))
    · rw [show term a' b x p = term a b x p by simp only [term, hT p hp], sub_self, norm_zero]
      exact add_nonneg (gm_nn T (mul_nonneg A0' B0) ϑ p) (gm_nn T (mul_nonneg A0 B0) ϑ p)
  have hlog : Tendsto (fun x : ℝ => Real.log (1 / x)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hD : Tendsto (fun x : ℝ => (Z a' b x - Z a b x) / (Real.log (1 / x) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hlog.const_div_atTop (∑' p, g p))
    filter_upwards [self_mem_nhdsWithin, hlog.eventually_gt_atTop 0] with x hx hx'
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx'.le]
    exact div_le_div_of_nonneg_right (hd x hx) hx'.le
  have := hl.add hD
  rw [add_zero] at this
  refine this.congr fun x => ?_
  rw [sub_div, add_sub_cancel]

end ArtinGaloisProofs.e_adj

namespace ArtinGalois.Pair
theorem adj_holds : Adj := fun F K _ _ _ _ _ =>
  ⟨fun _ _ _ hb ha hz => ArtinGaloisProofs.e_adj.ind_Z hb ha hz,
    fun _ x hb hx => ⟨(ArtinGaloisProofs.e_adj.conv_iff _).2 fun _ hy => (ArtinGaloisProofs.e_adj.ind_bd hb hy).1, by
      rw [ArtinGaloisProofs.e_adj.Z_self, ArtinGaloisProofs.e_adj.Z_self]; exact (ArtinGaloisProofs.e_adj.ind_bd hb hx).2⟩,
    fun _ x ha hx => ⟨ArtinGaloisProofs.e_adj.res_conv ha, by
      rw [ArtinGaloisProofs.e_adj.Z_self, ArtinGaloisProofs.e_adj.Z_self]; exact (ArtinGaloisProofs.e_adj.res_bd ha hx).2⟩,
    fun b a v m _ => ArtinGaloisProofs.e_adj.ind_mul b a v m,
    fun _ _ _ _ _ hϑ ha ha' hb he h => ArtinGaloisProofs.e_adj.pair_ae hϑ ha ha' hb he h⟩
end ArtinGalois.Pair
