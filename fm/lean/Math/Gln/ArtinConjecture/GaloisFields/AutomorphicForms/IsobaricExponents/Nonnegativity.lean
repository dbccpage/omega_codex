import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Steps
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e23
open ArtinGalois.Aut ArtinGalois.Pair ArtinGaloisProofs.e_adj
variable {F : Type} [Field F] [NumberField F]

theorem term_real (a b : Dat F) (y : ℝ) (p : RamanujanSelberg.Pl F × ℕ) : term a b (y : ℂ) p =
    a p.1 (p.2 + 1) * star (b p.1 (p.2 + 1)) /
      ((p.2 + 1 : ℂ) * ((RamanujanSelberg.q p.1 ^ ((p.2 + 1 : ℝ) * (1 + y)) : ℝ) : ℂ)) := by
  rw [Complex.ofReal_cpow (qpos p.1).le]
  push_cast
  rfl

theorem term_shift (g g' : Dat F) (s t y : ℝ) (p : RamanujanSelberg.Pl F × ℕ) :
    term (fun v m => ((RamanujanSelberg.q v ^ (-(s * m)) : ℝ) : ℂ) * g v m) (fun v m => ((RamanujanSelberg.q v ^ (-(t * m)) : ℝ) : ℂ) * g' v m) (y : ℂ) p =
      term g g' ((y + s + t : ℝ) : ℂ) p := by
  rw [term_real, term_real]
  have hq := qpos p.1
  have e : RamanujanSelberg.q p.1 ^ ((p.2 + 1 : ℝ) * (1 + (y + s + t))) = RamanujanSelberg.q p.1 ^ ((p.2 + 1 : ℝ) * (1 + y)) *
      (RamanujanSelberg.q p.1 ^ (-(s * ((p.2 + 1 : ℕ) : ℝ))) * RamanujanSelberg.q p.1 ^ (-(t * ((p.2 + 1 : ℕ) : ℝ))))⁻¹ := by
    rw [← Real.rpow_add hq, ← Real.rpow_neg hq.le, ← Real.rpow_add hq]
    congr 1; push_cast; ring
  rw [e, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv, inv_inv]
  ring

theorem wt_anti (a : Dat F) {x y : ℝ} (h : x ≤ y) (p : RamanujanSelberg.Pl F × ℕ) : wt a y p ≤ wt a x p := by
  have hq := qpos p.1
  unfold wt
  gcongr
  exact (one_lt_residueCard₁₈ p.1).le

theorem z_le {a b : Dat F} (ha : Conv a) (hb : Conv b) {d y : ℝ} (hd : 0 < d) (hy : d ≤ y) :
    ‖Z a b (y : ℂ)‖ ≤ ∑' p, (wt a d p + wt b d p) := by
  refine tsum_of_norm_bounded (((conv_iff a).1 ha _ hd).add ((conv_iff b).1 hb _ hd)).hasSum fun p => ?_
  refine (norm_term_le a b _ p).trans ?_
  simp only [Complex.ofReal_re]
  exact add_le_add (wt_anti a hy p) (wt_anti b hy p)

theorem log_tends : Tendsto (fun x : ℝ => Real.log (1 / x)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

theorem div_zero_of_bound {u : ℝ → ℂ} (C : ℝ) (h : ∀ e : ℝ, 0 < e → ‖u e‖ ≤ C) :
    Tendsto (fun e : ℝ => u e / (Real.log (1 / e) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (log_tends.const_div_atTop C)
  filter_upwards [self_mem_nhdsWithin, log_tends.eventually_gt_atTop 0] with x hx hx'
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx'.le]
  exact div_le_div_of_nonneg_right (h x hx) hx'.le

theorem bd_mono {ϑ ϑ' : ℝ} (h : ϑ' ≤ ϑ) {a : Dat F} (ha : Bd ϑ a) : Bd ϑ' a := by
  obtain ⟨C, C0, hC⟩ := bd_pos ha
  refine ⟨C, fun v m hm => (hC v m hm).trans ?_⟩
  gcongr
  exact (one_lt_residueCard₁₈ v).le

def cut (T : Finset (RamanujanSelberg.Pl F)) (a : Dat F) : Dat F := fun v m => if v ∈ T then 0 else a v m

theorem cut_ae (T : Finset (RamanujanSelberg.Pl F)) (a : Dat F) : EqAtAlmostAllPlaces a (cut T a) := by
  show ∀ᶠ v in cofinite, _
  filter_upwards [T.finite_toSet.eventually_cofinite_notMem] with v hv m _
  simp only [Finset.mem_coe] at hv
  simp [cut, hv]

theorem cut_bd (T : Finset (RamanujanSelberg.Pl F)) {ϑ : ℝ} {a : Dat F} (ha : Bd ϑ a) : Bd ϑ (cut T a) := by
  obtain ⟨C, C0, hC⟩ := bd_pos ha
  refine ⟨C, fun v m hm => ?_⟩
  have := qpos v
  unfold cut
  split_ifs
  · rw [norm_zero]; positivity
  · exact hC v m hm

theorem cut_pair (hA : Adj) (T : Finset (RamanujanSelberg.Pl F)) {a b : Dat F} {c : ℂ} {ϑ : ℝ} (hϑ : 0 < ϑ)
    (ha : Bd ϑ a) (hb : Bd ϑ b) (h : Pair a b c) : Pair (cut T a) b c :=
  (hA F F).2.2.2.2 a (cut T a) b c ϑ hϑ ha (cut_bd T ha) hb (cut_ae T a) h

theorem cut_two (T : Finset (RamanujanSelberg.Pl F)) (a b : Dat F) (z : ℂ) : Z (cut T a) b z = Z (cut T a) (cut T b) z := by
  refine tsum_congr fun p => ?_
  unfold term cut
  split_ifs <;> simp

theorem exps_nonneg (hA : Adj) (hO : Orth) (hL : LuoRudnickSarnakExponentBound) (T : RamanujanSelberg.RealIsobaricSum F) (hT : ∀ i, Sph (T.f i).φ)
    (a : Dat F) (ha : Conv a) (he : EqAtAlmostAllPlaces a (isobaricSumDatum T)) : ∀ i, 0 ≤ T.x i := by
  by_contra hc
  push Not at hc
  obtain ⟨i₁, hi₁⟩ := hc
  have : Nonempty (Fin T.r) := ⟨i₁⟩
  obtain ⟨i₀, hmin⟩ := Finite.exists_min T.x
  set μ := T.x i₀ with hμ
  have hμ0 : μ < 0 := (hmin i₁).trans_lt hi₁
  choose th th0 thb using fun i => hL F (T.f i) (hT i)
  obtain ⟨k₀, hk⟩ := Finite.exists_min th
  let S := (eventually_cofinite.1 he).toFinset
  have hS : ∀ v, v ∉ S → ∀ m, 0 < m → a v m = isobaricSumDatum T v m := fun v hv => by simpa [S] using hv
  let g : Fin T.r → Dat F := fun i => cut S (cuspFormDatum (T.f i))
  let N : Fin T.r → Fin T.r → ℕ := fun i j => if Near (T.f i) (T.f j) then 1 else 0
  have hp : ∀ i j, Pair (g i) (cuspFormDatum (T.f j)) (N i j : ℂ) := by
    intro i j
    have h := cut_pair hA S (th0 k₀) (bd_mono (hk i) (thb i)) (bd_mono (hk j) (thb j)) (hO F _ _ (hT i) (hT j)).2
    simpa [g, N] using h
  have hg : ∀ i, Conv (g i) := fun i => (hp i i).1
  have hlim : ∀ i j, Tendsto (fun e : ℝ => Z (g i) (g j) (e : ℂ) / (Real.log (1 / e) : ℂ)) (𝓝[>] 0) (𝓝 (N i j : ℂ)) := by
    intro i j
    refine (hp i j).2.2.congr fun e => ?_
    show Z (cut S _) _ _ / _ = _
    rw [cut_two]
  have hwt : ∀ x p, wt (cut S a) x p ≤ wt a x p := by
    intro x p
    have := wt_nn a x p
    unfold wt cut at *
    split_ifs <;> simp [this]
  have hca : Conv (cut S a) := (conv_iff _).2 fun x hx =>
    Summable.of_nonneg_of_le (wt_nn _ x) (hwt x) ((conv_iff a).1 ha x hx)
  have hz : 0 < -2 * μ := by linarith
  have hexp : ∀ e : ℝ, 0 < e → Z (cut S a) (cut S a) ((-2 * μ + e : ℝ) : ℂ) =
      ∑ i, ∑ j, Z (g i) (g j) ((-2 * μ + e + T.x i + T.x j : ℝ) : ℂ) := by
    intro e he0
    have hs : ∀ i j, Summable (term (g i) (g j) ((-2 * μ + e + T.x i + T.x j : ℝ) : ℂ)) := fun i j => by
      refine summable_term (hg i) (hg j) ?_
      rw [Complex.ofReal_re]
      linarith [hmin i, hmin j]
    have ht : ∀ p, term (cut S a) (cut S a) ((-2 * μ + e : ℝ) : ℂ) p =
        ∑ i, ∑ j, term (g i) (g j) ((-2 * μ + e + T.x i + T.x j : ℝ) : ℂ) p := by
      intro p
      simp only [← term_shift]
      have e1 : cut S a p.1 (p.2 + 1) = ∑ i, ((RamanujanSelberg.q p.1 ^ (-(T.x i * ((p.2 + 1 : ℕ) : ℝ))) : ℝ) : ℂ) * g i p.1 (p.2 + 1) := by
        by_cases h : p.1 ∈ S
        · simp [cut, g, h]
        · simp only [cut, g, if_neg h]
          exact hS _ h _ (Nat.succ_pos _)
      simp only [term, e1, star_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_comm
    rw [Z, tsum_congr ht, Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hs i j]
    exact Finset.sum_congr rfl fun i _ => Summable.tsum_finsetSum fun j _ => hs i j
  have l0 : Tendsto (fun e : ℝ => Z (cut S a) (cut S a) ((-2 * μ + e : ℝ) : ℂ) / (Real.log (1 / e) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    div_zero_of_bound _ fun e he0 => z_le hca hca hz (by linarith)
  let M : Fin T.r → Fin T.r → ℕ := fun i j => if T.x i = μ ∧ T.x j = μ then N i j else 0
  have lij : ∀ i j, Tendsto (fun e : ℝ => Z (g i) (g j) ((-2 * μ + e + T.x i + T.x j : ℝ) : ℂ) / (Real.log (1 / e) : ℂ))
      (𝓝[>] 0) (𝓝 (M i j : ℂ)) := by
    intro i j
    by_cases h : T.x i = μ ∧ T.x j = μ
    · simp only [M, if_pos h]
      refine (hlim i j).congr fun e => ?_
      rw [show -2 * μ + e + T.x i + T.x j = e by rw [h.1, h.2]; ring]
    · simp only [M, if_neg h, Nat.cast_zero]
      have hd : 0 < -2 * μ + T.x i + T.x j := by
        by_contra h'
        exact h ⟨le_antisymm (by linarith [hmin i, hmin j]) (hmin i), le_antisymm (by linarith [hmin i, hmin j]) (hmin j)⟩
      exact div_zero_of_bound _ fun e he0 => z_le (hg i) (hg j) hd (by linarith)
  have l1 := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => lij i j
  have l2 := l1.congr' (f₂ := fun e : ℝ => Z (cut S a) (cut S a) ((-2 * μ + e : ℝ) : ℂ) / (Real.log (1 / e) : ℂ)) (by
    filter_upwards [self_mem_nhdsWithin] with e he0
    rw [hexp e he0, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_div ..).symm)
  have h0 := tendsto_nhds_unique l2 l0
  norm_cast at h0
  have h1 : 1 ≤ M i₀ i₀ := by simp [M, N, Near, EqAtAlmostAllPlaces, hμ]
  have h2 : M i₀ i₀ ≤ ∑ i, ∑ j, M i j :=
    (Finset.single_le_sum (f := fun j => M i₀ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, M i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
  omega

end ArtinGaloisProofs.e_e23
