import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.SmallCells
import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.SmallNumbers
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.FlagFromSteps
import Gln.GaussianModel.Foundations.Existence.Flags.Basic

noncomputable section
namespace FiniteCoverTheory.Generic.Prime
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Topology Real Cost
open Integers (placesOver PrimePlace)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {T : Target P} {S : Finset Nat.Primes} {Δ s e η d R : ℝ}

theorem dist_ind {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (X Y : α) : dist (Flag.ind X) (Flag.ind Y) = dist X Y := by
  have e (t) : dist (Flag.ind X t) (Flag.ind Y t) = (Ioc 0 1).indicator (fun _ => dist X Y) t := by
    simp only [Flag.ind_apply, indicator, mem_Ioc, ← not_le]; split_ifs <;> first | rfl | exact dist_self _ | tauto
  simp [← (Flag.integrates_dist _ _).2, e]

theorem IsFit.fits {N X} (h : IsFit P S Δ N s e X) (n : ∀ ω, Neutral (N ω)) :
    Fits P S Δ (20 * e) ((Flag.ind X).shift (-1)) fun ω => (Flag.ind (N ω)).shift (-1) := by
  have f : Fits P S Δ (4 * e) (Flag.ind X) fun ω => Flag.ind (N ω) := by
    refine ⟨h.nonempty, h.pos, (isLat_class _).ind h.rat, (isLat_class _).ind h.inW, fun ω => (isLat_class _).ind (n ω), ?_,
      h.mean_dist.mono le_rfl fun q _ => ?_⟩
    · rw [height_ind, extendedHeight, ite_eq_left h.bdl]
      exact ENNReal.ofReal_le_ofReal (by linarith [h.1.ht_le, ht_nonneg h.bdl])
    filter_upwards [ae_liesOver P.D q] with v o
    rw [o.regular.flagDist_eq (a := order P Δ (q, v)) (mul_pos (mul_pos h.pos (log_div_pos q)) o.pos), map_ind, map_ind, dist_ind]; rfl
  simpa only [Flag.add_const] using (f.add (.const (A := Flag.const (-1)) h.nonempty h.pos fun t =>
    ⟨(isLat_class _).const _ t, (isLat_class _).const _ t⟩)).mono (ε' := 20 * e) (by linarith)

theorem stairs_fits {B : P.Band} {b : ℝ} (one : 1 ≤ b) {A : ℝ → B.BandFlag} (sc : ∀ t, (A t).LawSupportedIn (Icc (-1) 0)) {F : Z → PrimePlace L → L.SubspaceFlag}
    (n : ∀ z ω, (F z ω).In (Neutral ·)) (ne : S.Nonempty) (pη : 0 ≤ η)
    (h : ∀ t, ∃ (s : ℝ) (Y : Z → L.Sub Unit), Stepwise Y ∧ (∀ z, P.IsSubspaceOfW (Y z)) ∧ (∀ z, B.ψ z ≠ 0 → IsFit P S 1 (F z · t) s η (Y z)) ∧
      d2 (A t) ((Flag.ind (jet B.K (cellwise (P.K B.w) B.ψ Y))).shift (-1)) ≤ d) (k : ℕ) :
    (stairs b A k).LawSupportedIn (Icc (b - k) b) ∧ ∃ y, CellIn P.IsSubspaceOfW y ∧ d2 (stairs b A k) (B.cells y) ≤ k * d ∧
      ∀ z, B.ψ z ≠ 0 → Fits P S 1 (105 ^ k * η) (y z) fun ω => stairs b (fun t => (Flag.ind (F z ω t)).shift (-1)) k := by
  have lat : IsLat P.IsSubspaceOfW := isLat_class _
  have p : 0 ≤ b⁻¹ := by positivity
  have l := inv_le_one_of_one_le₀ one
  induction k with
  | zero =>
    exact ⟨lawSupportedIn_Icc_iff.2 (by simp +contextual [stairs, Flag.const_apply, not_le_of_gt]), _, .const (lat.const b),
      by simp [stairs, Plane.Band.cells, B.fibred.cellFlag_const, Flag.map_const],
      fun _ _ => (Fits.const ne one_pos fun t => ⟨(isLat_class _).const b t, lat.const b t⟩).mono (by simpa)⟩
  | succ k ih =>
    obtain ⟨scores, y, c, near, fit⟩ := ih
    obtain ⟨s, Y, st, o, fit', near'⟩ := h (b - k / b)
    have c₁ : CellIn P.IsSubspaceOfW fun z => Flag.ind (Y z) := ⟨st.comp _, fun z => lat.ind (o z)⟩
    have c₂ : CellIn P.IsSubspaceOfW fun z => (Flag.ind (Y z)).shift (-1) := ⟨c₁.1.comp (Flag.shift · _), fun z => (c₁.2 z).shift _⟩
    have c₃ : CellIn P.IsSubspaceOfW fun z => b⁻¹ • (Flag.ind (Y z)).shift (-1) := ⟨c₂.1.comp (b⁻¹ • ·), fun z => (c₂.2 z).smul lat _⟩
    have sum (z) := (c.2 z).add (c₃.2 z) lat (On.closed _ _)
    refine ⟨Eventually.mono (Existence.Flags.lawSupportedIn_Icc_add scores (Existence.Flags.lawSupportedIn_Icc_smul (sc _) p)) fun _ m => ⟨by push_cast; linarith [m.1], by linarith [m.2]⟩,
      _, ⟨c.1.map₂ c₃.1 (· + ·), sum⟩, ?_, fun z a => ((fit z a).add (((fit' z a).fits fun ω => n z ω _).smul p)).mono ?_⟩
    · have e : cellFlag (P.K B.w) B.ψ (fun z => (Flag.ind (Y z)).shift (-1)) = (cellFlag (P.K B.w) B.ψ fun z => Flag.ind (Y z)).shift (-1) :=
        B.fibred.cellFlag_comp c₁ _
      rw [Plane.Band.cells, B.fibred.cellFlag_add c c₃ sum, B.fibred.cellFlag_smul c₂, e, B.fibred.cellFlag_ind st o, Nat.cast_succ, add_mul]
      exact (d2_add_add_le ..).trans (add_le_add near ((Flag.d2_smul _ _ p).trans_le (mul_le_mul l near' (d2_nonneg ..) zero_le_one)))
    · rw [pow_succ]; nlinarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 105)]

variable {Box : GaussianInt → L.SubspaceFlag} {F : Z → L.SubspaceFlag}

theorem dist_step_le {y z : L.SubspaceFlag} (h : Diffuse y) (p : 0 ≤ η) (d : dist z y ≤ η ^ 2) (t) : dist (z t) (y t) ≤ 4 * η := by
  have := h.excess_le_of_diffuse_of_dist_le p (dist_comm z y ▸ d) t
  rw [dist_eq_excess_add_excess]; linarith [this.1, this.2]

theorem diffuse (h : AreBoxes T Box R η F) (l : η ≤ 1 / 2) {z} (m : z ∈ T.zone R) : Diffuse (F z) ∧ Size 6 (F z) := by
  obtain ⟨v, e, a⟩ := h.law z m
  have ⟨a, b⟩ := abs_le.1 a
  exact ⟨diffuse_of_gaussian e (by linarith), (Size.of_gaussian e).mono (by linarith [sqrt_le_iff.2 ⟨zero_le_two, (by linarith : (v : ℝ) ≤ 2 ^ 2)⟩])⟩

theorem isCopy (h : AreBoxes T Box R (e ^ 12) F) (c : ∀ g, (Box g).In P.ConstW) (p : 0 < e) (l : 12 * e ≤ 1) (t : ℝ) :
    IsCopy T (Box · t) R (e ^ 5) (F · t) := by
  refine ⟨fun g => c g t, fun z => h.constW z t, fun z m => (h.gate z m).imp fun τ k => ⟨k.1, fun y m g eq => ?_⟩⟩
  have := dist_step_le (η := e ^ 6) (diffuse h ((pow_le_of_le_one p.le (by linarith) (by norm_num)).trans (by linarith)) m).1 (by positivity)
    ((k.2 y m g eq).trans_eq (by ring)) t
  exact this.trans (by nlinarith [pow_pos p 5])

theorem exists_standard {A : ℕ} {v b : ℝ} (h : AreStandard T Box A (5 * b) (v ^ 12)) (big : 12 ≤ v) (le : v ≤ b) (t) :
    ∃ N, Standard T (Box · t) N b (v ^ (12 * A + 1)) v⁻¹ := by
  obtain ⟨F, f, k⟩ := h.low
  have p : 0 < v⁻¹ := by positivity
  have l : 12 * v⁻¹ ≤ 1 := (mul_inv_le_iff₀ (by positivity)).2 (by linarith)
  have pow : (v ^ 12) ^ A ≤ v ^ (12 * A + 1) := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
  rw [← inv_pow] at k
  refine ⟨_, isCopy k h.constW p l t, (f.comp (· t)).mono le_rfl pow, ⟨by simpa, by linarith [h.le]⟩, fun g n small => ?_⟩
  have one : (1 : Z) ∈ T.zone (5 * b) := ⟨one_mem _, by simp; linarith⟩
  obtain ⟨τ, -, near⟩ := k.gate 1 one
  have d₁ := near 1 one 1 (by simp)
  have d₂ := h.small g n (small.trans (by rw [inv_inv]; exact le_self_pow₀ (by linarith) (by norm_num)))
  rw [← inv_pow, show dist (Box g) (Box 1) = dist (τ • Box g) (τ • Box 1) by simp] at d₂
  generalize v⁻¹ = e at *
  have d := (diffuse k ((pow_le_of_le_one p.le (by linarith) (by norm_num)).trans (by linarith)) one).1
  have a₁ := dist_step_le (η := e ^ 6) d (by positivity) (d₁.trans_eq (by ring)) t
  have a₂ := dist_step_le (z := τ • Box g) (η := 2 * e ^ 6) d (by positivity) (by linarith [dist_triangle (τ • Box g) (τ • Box 1) (F 1), pow_pos p 12]) t
  rw [← _root_.dist_smul τ]
  exact ((dist_triangle_right ..).trans (add_le_add a₂ a₁)).trans (by nlinarith [pow_pos p 5])

theorem eventually_small (K : ℝ) (one : 1 ≤ K) (n : ℕ) (p : 0 < η) : ∀ᶠ v : ℝ in atTop, ∃ δ, Small K v⁻¹ δ (v ^ (n + 1)) ∧
    10 ^ 5 * (v⁻¹ * (log δ⁻¹ + 3)) ≤ η ∧ v ^ (n + 1) ≤ exp (v ^ 48) := by
  have t : Tendsto (fun v : ℝ => v⁻¹ * (log (v ^ (n + 7)) + 3)) atTop (𝓝 0) := by
    convert (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (n + 7 : ℝ)).add (tendsto_inv_atTop_zero.mul_const 3) using 2
    · simp; ring
    · simp
  filter_upwards [(t.const_mul (10 ^ 5)).eventually_le_const (by simpa using p), (t.const_mul K).eventually_le_const (u := 1) (by simp),
    eventually_ge_atTop K] with v a b big
  have v₁ := one.trans big
  have pv := one_pos.trans_le v₁
  rw [mul_left_comm, inv_mul_le_one₀ pv] at b
  refine ⟨(v ^ (n + 7))⁻¹, ⟨one, by positivity, by positivity, (mul_inv_le_iff₀ pv).2 (by linarith), le_of_eq (by field_simp; ring),
    by simp only [inv_inv]; linarith, by rw [inv_inv]; exact le_self_pow₀ v₁ (by omega)⟩, by rwa [inv_inv], ?_⟩
  refine ((pow_le_pow_right₀ v₁ (by omega : _ ≤ n + 7)).trans (le_exp_log _)).trans (exp_le_exp.2 ?_)
  nlinarith [le_self_pow₀ v₁ (by norm_num : 48 ≠ 0), Real.log_nonneg (one_le_pow₀ (n := n + 7) v₁)]

end FiniteCoverTheory.Generic.Prime
