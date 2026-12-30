import Gln.GaussianModel.FormsAsCovers.FibrePowers.Comparison.Lengths
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Projection

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent (Products)
open Grand.Variety (late)
open Grand.Volume (Exact)
open Grand.Chow (of)
open scoped Pointwise

namespace Compositum
variable {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete F] [Complete Ω] [Products F] [Products Ω] {k₀ : SubField F} {k : SubField Ω} [Exact k₀] [Exact k] {σ : SitedFieldEmbedding F Ω}
  {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor} {φ₀ : Flow k₀} {φ : Flow k} {𝓚₀ : Compositum 𝓕 φ₀} {𝓚 : Compositum 𝓕 φ} {R : ∀ j, (𝓕 j).Ruler}
  (𝓢₀ : 𝓚₀.smallness.Stable late (𝓚₀.ruler R)) (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) {i : J} {d : ℕ} {Λ a s : ℝ} {r : ℚ}

variable (𝓚) in
def HasBase (i : J) (d : ℕ) : Prop := ∃ (e : J → ℕ) (C : ℕ), ∑ j ∈ Finset.univ.erase i, ((𝓕 j).d - e j : ℝ) ≤ d ∧
  ∀ᶠ t : ℝ in atTop, ∃ (E : ∀ j, Sys (𝓕 j).F) (N : Sys (𝓕 i).F), (∀ j, (𝓕 j).H.Size (E j) (C * t) ∧ (𝓕 j).H.Gains (e j) C (E j) t) ∧
    (𝓕 i).H.Size N (C * t) ∧ Sys.Covers k 0 (sysMap (𝓚.emb i) N) (𝓚.prod E)

omit [DecidableEq J] in
theorem hasOrder_of_within {N : ℕ → ℕ → Sys (𝓕 i).F} {M} (m : Systems k late M) (h : 𝓢.HasOrder (fun t : ℕ => 𝓚.image i ((R i).along t) * M) a)
    (small : ∀ᶠ t : ℕ in atTop, ∀ T > 0, (𝓕 i).H.Within late (N t) T (s * t)) : 𝓢.HasOrder (fun t => 𝓚.image i (N t) * M) a := fun η e => by
  obtain ⟨δ, δ0, ratio⟩ := (R i).exists_ratio one_pos (half_pos e)
  obtain ⟨K, K0, h⟩ := h _ (half_pos e)
  obtain ⟨B, B0, big⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (s / δ))).exists
  refine ⟨K * B ^ a, by positivity, ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop' B0).eventually h, small, eventually_gt_atTop 0] with t h small t0
  have p : (0 : ℝ) < B * t := by positivity
  obtain ⟨Z, z, c⟩ := ratio (fun n => (𝓕 i).φ.flow (B * t : ℝ)⁻¹ (N t n)) <| by
    refine (inv_mul_cancel₀ p.ne' ▸ (small _ p).flow (𝓕 i).stable.scales (inv_pos.2 p) p.le).mono ?_
    rw [div_le_iff₀ δ0] at big; field_simp; exact big
  have neg : 𝓚.smallness.Negligible late (𝓚.image i fun n => (𝓕 i).φ.flow (B * t) (Z n)) := fun δ d => 𝓚.small_emb i (z.flow (𝓕 i).stable.scales p δ d)
  have o : Systems k late (𝓚.image i ((R i).along (B * t : ℕ)) * M) := (𝓚.systems_image ((R i).bounded.systems.flow _ _)).mul m
  rw [mul_assoc K, ← Real.mul_rpow (by simp) (by simp), ← Nat.cast_mul]
  have l : 0 ≤ K * ((B * t : ℕ) : ℝ) ^ a := by positivity
  replace h := (𝓢.negligible_mul_le neg o l).trans h
  rw [id] at h
  generalize K * ((B * t : ℕ) : ℝ) ^ a = Λ at h l
  obtain ⟨S, κ, first, second⟩ := 𝓢.exists_base₂ ((𝓚.systems_image (small 1 one_pos).systems).mul m) (neg.systems.mul o)
  refine (le_of_tendsto_of_tendsto (first.tendsto_hull l) ((second.tendsto_hull l).add_const (η / 2 * Λ)) ?_).trans (by linarith)
  filter_upwards [c, m, first.negligible.systems] with n c m o
  have := first.pos n
  have flow (X) : φ.flow (B * t) (sysMap (𝓚.emb i) X) = sysMap (𝓚.emb i) ((𝓕 i).φ.flow (B * t) X) := by
    rw [← X.sys_source]; simp only [sysMap_sys, Flow.flow_sys, Scaling.flow_sys, 𝓚.flow i p]
  have le := (((φ.covers_flow p (c.emb (𝓚.const i)).covers).mul_right m).mul_left o).hull_le (mul_nonneg l this.le)
  rw [flow, flow, map_mul, Scaling.flow_flow _ p (inv_pos.2 p), mul_inv_cancel₀ p.ne'] at le
  rw [div_le_iff₀ this, add_mul, div_mul_cancel₀ _ this.ne']
  simpa [image_apply, mul_assoc, Factor.Ruler.along] using le

theorem hull_along_mul (e : 𝓢.D = d) {t : ℚ} (t0 : 0 < t) (r0 : 0 < r) (l : 0 ≤ Λ) : 𝓢.hull (𝓚.image i ((R i).along t) * φ.along r (𝓚.ruler R)) Λ =
    min (Volume.vol (𝓚.numbers 𝓢 e) (lift i ((t : ℝ) • (R i).Q) + (r : ℝ) • ∑ j, lift j (R j).Q)) Λ := by
  have poly (j) {t : ℚ} (p : 0 < t) : IsPolytope ((t : ℝ) • (R j).Q) := (R j).polytope.ratCast_smul p.le
  have pos (j) {t : ℚ} (p : 0 < t) : 0 ≤ (t : ℝ) • (R j).Q := smul_nonneg (by positivity) (R j).nonneg
  convert 𝓚.hull_family 𝓢 e (P := fun j => (if j = i then (t : ℝ) • (R j).Q else 0) + (r : ℝ) • (R j).Q)
    (X := fun j => (if j = i then (R j).along t else 1) * (R j).along r) (fun j => .add (by split_ifs; exacts [poly j t0, .zero]) (poly j r0))
    (fun j => add_nonneg (by split_ifs; exacts [pos j t0, le_rfl]) (pos j r0)) (fun j => ?_) l using 2
  · rw [family_mul, 𝓚.along_family r0, ← 𝓚.prod_image fun _ => ite .., Fintype.prod_eq_single i fun j n => by simp [n], ite_eq_left rfl]
  · congr 1; ext G
    simp only [lift, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_add_distrib, Finset.smul_sum, add_left_inj]
    rw [Fintype.sum_eq_single i fun j n => by simp [n], ite_eq_left rfl]; rfl
  · split_ifs
    · rw [Toric.points_add (poly j t0) (poly j r0), Volume.points_smul t0, Volume.points_smul r0]
      exact (((R j).fills.flow t0).mul ((R j).fills.flow r0)).holds
    · simpa using (R j).holds r0

theorem exists_leading (e : 𝓢.D = ((𝓕 i).d + d : ℕ)) (base : 𝓚.HasBase i d) (pos : 0 < (𝓕 i).d + d) : ∃ c > 0, ∀ r > (0 : ℚ), ∀ Λ > 0,
    Tendsto (fun t : ℕ => 𝓢.hull (𝓚.image i ((R i).along t) * φ.along r (𝓚.ruler R)) (Λ * (c * t ^ (𝓕 i).d)) / (c * t ^ (𝓕 i).d)) atTop (𝓝 (min (r ^ d) Λ)) := by
  have q := (R i).polytope
  have h : IsPolytope (∑ j, lift j (R j).Q) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun j _ => isPolytope_lift (R j).polytope
  obtain ⟨a, a0, eq⟩ : ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ ∀ (t : ℕ) (r : ℚ), Volume.vol (𝓚.numbers 𝓢 e) (lift i (((t : ℚ) : ℝ) • (R i).Q) + (r : ℝ) • ∑ j, lift j (R j).Q) =
      ∑ n ∈ .range ((𝓕 i).d + d + 1), a n * r ^ ((𝓕 i).d + d - n) * t ^ n := by
    refine ⟨fun n => ((𝓕 i).d + d).choose n * (𝓚.numbers 𝓢 e).num (of (lift i (R i).Q) ^ n * of (∑ j, lift j (R j).Q) ^ ((𝓕 i).d + d - n)) / ((𝓕 i).d + d).factorial,
      fun n => div_nonneg (mul_nonneg (by simp) (num_pow_mul_pow_nonneg _ (isPolytope_lift q) h (by omega))) (by simp), fun t r => ?_⟩
    rw [Volume.vol, show lift i (((t : ℚ) : ℝ) • (R i).Q) = ((t : ℚ) : ℝ) • lift i (R i).Q from rfl,
      Chow.of_add ((isPolytope_lift q).toric.ratCast_smul _) (h.toric.ratCast_smul _), Chow.of_ratCast_smul (isPolytope_lift q).toric, Chow.of_ratCast_smul h.toric]
    simp only [add_pow, ← nsmul_eq_mul' (α := Chow _), smul_pow, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, map_nsmul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [nsmul_eq_mul, smul_eq_mul, Rat.cast_natCast]; ring
  have lim {r : ℚ} (r0 : 0 < r) : Tendsto (fun t : ℕ => (∑ n ∈ .range ((𝓕 i).d + d + 1), a n * r ^ ((𝓕 i).d + d - n) * t ^ n) / t ^ (𝓕 i).d) atTop
      (𝓝 (a (𝓕 i).d * r ^ ((𝓕 i).d + d - (𝓕 i).d))) := by
    refine tendsto_coeff (fun n _ => mul_nonneg (a0 n) (by positivity)) (by simp) ((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const 1).pow (𝓕 i).d).const_mul
      (Volume.vol (𝓚.numbers 𝓢 e) (lift i (R i).Q + (r : ℝ) • ∑ j, lift j (R j).Q))) ((eventually_gt_atTop 0).mono fun t t0 => ?_)
    have big := (R i).big
    have : Volume.vol (𝓕 i).numbers ((R i).Q + ((t : ℚ) : ℝ) • (R i).Q) = (1 + t) ^ (𝓕 i).d * Volume.vol (𝓕 i).numbers (R i).Q := by
      rw [show (R i).Q + ((t : ℚ) : ℝ) • (R i).Q = ((1 + t : ℚ) : ℝ) • (R i).Q by simp [add_smul], Volume.vol, Chow.of_ratCast_smul q.toric, smul_pow, map_smul]
      simp [Volume.vol, mul_div_assoc]
    grw [← eq, 𝓚.vol_le_ratio 𝓢 e i q (q.ratCast_smul (by simp)) (h.ratCast_smul r0.le) (R i).nonneg (smul_nonneg (by simp) (R i).nonneg)
      (smul_nonneg (by positivity) (Finset.sum_nonneg fun j _ _ => (R j).nonneg _)) big, this, show (t : ℝ)⁻¹ + 1 = (1 + t) / t by field_simp, div_pow]
    exact le_of_eq (by field_simp)
  simp only [add_tsub_cancel_left] at lim
  have c0 : 0 < a (𝓕 i).d := (a0 _).lt_of_ne' fun zero => by
    have high n (m : n ∈ Finset.range ((𝓕 i).d + d + 1)) (l : (𝓕 i).d ≤ n) : a n = 0 := (a0 n).antisymm' <| by
      refine ge_of_tendsto (by simpa only [zero, zero_mul] using lim one_pos) ((eventually_gt_atTop 0).mono fun t t0 => (le_div_iff₀ (by positivity)).2 ?_)
      simp only [Rat.cast_one, one_pow, mul_one]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.2 t0) l) (a0 n)).trans
        (Finset.single_le_sum (f := fun n => a n * (t : ℝ) ^ n) (fun n _ => mul_nonneg (a0 n) (by positivity)) m)
    have sum : 0 ≤ ∑ n ∈ .range ((𝓕 i).d + d + 1), a n := Finset.sum_nonneg fun n _ => a0 n
    have order : 𝓢.HasOrder (fun t : ℕ => 𝓚.image i ((R i).along t) * φ.along 1 (𝓚.ruler R)) ((𝓕 i).d - 1) := fun η η0 => by
      refine ⟨(∑ n ∈ .range ((𝓕 i).d + d + 1), a n + 1) / η, by positivity, (eventually_gt_atTop 0).mono fun t t0 => ?_⟩
      grw [hull_along_mul 𝓢 e (by positivity) one_pos (by positivity), min_le_left, eq, ← mul_assoc, mul_div_cancel₀ _ η0.ne', add_mul, Finset.sum_mul]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun n m => ?_) (by positivity)
      obtain l | l := le_or_gt (𝓕 i).d n
      · simp [high n m l]
      · simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (y := n) (Nat.one_le_cast.2 t0) (le_sub_iff_add_le.2 (mod_cast l))) (a0 n)
    obtain ⟨e', C, le, all⟩ := base
    obtain ⟨E, all⟩ := Filter.skolem.1 (tendsto_natCast_atTop_atTop.eventually all)
    obtain ⟨N, all⟩ := Filter.skolem.1 all
    obtain ⟨s, -, small⟩ := exists_within R C
    have within : ∀ᶠ t : ℕ in atTop, ∀ T > 0, (𝓕 i).H.Within late ((fun n => (𝓕 i).φ.flow t ((R i).X n)) * fun _ : ℕ => N t) T ((s + 2 * C) * t) := by
      filter_upwards [all, eventually_gt_atTop 0] with t ⟨_, n, _⟩ p T (q : 0 < T)
      exact ((small i p T q).mul (.of_forall fun _ => ⟨n.over, n.le q.le⟩) q.le).mono (by linarith)
    rw [φ.along_one] at order
    have o j := 𝓚.systems_image (R j).bounded.systems
    have := dim_le_add all <| (hasOrder_of_within 𝓢 (𝓚.systems_ruler R) order within).under <| within.mono fun t w => by
      have x := 𝓚.systems_image (w 1 one_pos).systems
      refine ⟨.mul_left ?_ x, x.mul (.prod fun j _ => o j), x.mul (𝓚.systems_ruler R)⟩
      rw [ruler, ← prod_image, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact .mul_self 𝓢.rich (.prod fun j _ => o j) (o i)
    rw [Nat.cast_add] at e; linarith
  refine ⟨_, c0, fun r r0 Λ l => ?_⟩
  rw [← mul_div_cancel_left₀ ((r : ℝ) ^ d) c0.ne']
  refine (((lim r0).div_const _).min tendsto_const_nhds).congr' ((eventually_gt_atTop 0).mono fun t t0 => ?_)
  dsimp only
  rw [hull_along_mul 𝓢 e (by positivity) r0 (by positivity), eq, ← min_div_div_right (by positivity), mul_div_cancel_right₀ _ (by positivity), div_div, mul_comm (a _) (_ ^ _)]

theorem exists_lengths (const : ∀ {ι : Type} [Finite ι] {A : F.Sub ι}, k₀ A → k (σ A)) (same : ∀ j (A : (𝓕 j).F.Sub Unit), σ (𝓚₀.emb j A) = 𝓚.emb j A)
    (inside : ∀ A : (𝓕 i).F.Sub Unit, k (𝓚.emb i A)) (base : 𝓚₀.HasBase i d) (total : 𝓢₀.D = ((𝓕 i).d + d : ℕ)) (fibre : 𝓢.D = d) (pos : 0 < (𝓕 i).d + d) :
    ∃ c > 0, ∀ {P N r Λ η}, 𝓚₀.smallness.Negligible late P → 0 < r → IsPart k₀ late N (P * φ₀.along r (𝓚₀.ruler R)) → (r : ℝ) ^ d ≤ Λ → 0 < η →
      ∀ᶠ s in 𝓝[>] 0, ∀ᶠ t : ℕ in atTop, |𝓢₀.hull (𝓚₀.image i ((R i).along t) * (φ₀.along s (𝓚₀.ruler R) * N)) (Λ * (c * t ^ (𝓕 i).d)) / (c * t ^ (𝓕 i).d) -
        𝓢.hull (famMap σ N) Λ| ≤ η := by
  obtain ⟨c, c0, lim⟩ := exists_leading 𝓢₀ total base pos
  refine ⟨c, c0, fun neg r0 part big η0 => eventually_abs_le const 𝓢 (𝓚₀.isRuler R) (fun t p => ?_)
    ((eventually_gt_atTop 0).mono fun (t : ℕ) t0 => 𝓢₀.isCount (X := 𝓚₀.image i ((R i).along t)) (u := c * t ^ (𝓕 i).d) (negligible_map const same)
      (𝓚₀.systems_image ((R i).bounded.systems.flow _ _)) ?_ (by positivity)) (by simpa only [fibre, Real.rpow_natCast] using lim)
    (𝓚.isRuler R).bounded neg r0 part (by simpa [fibre]) η0⟩
  · rw [𝓚₀.along_family p, 𝓚.along_family p]; exact funext fun _ => sysMap_prod same _
  have : ∀ᶠ n in late, (famMap σ (𝓚₀.image i ((R i).along t)) n).Over k k := ((R i).bounded.systems.flow (𝓕 i).φ (t : ℚ)).mono fun n x => by
    refine ⟨(over_emb const (over_emb (𝓚₀.const i) x)).source, ?_, (over_emb const (over_emb (𝓚₀.const i) x)).pos⟩
    rw [famMap_apply, image_apply, ← ((R i).along t n).sys_source]
    simpa only [sysMap_sys, same, Sys.kernel_mem_sys] using inside _
  exact Smallness.Negligible.one.under (this.mono fun _ h => h.top) <| .of_zero <| this.mono fun n x M m Λ l => by
    rw [mul_comm _ M, Sys.hull_mul_const 𝓢.rich m.source x l]; simp

end Compositum
end FormsAsCovers.Powers
