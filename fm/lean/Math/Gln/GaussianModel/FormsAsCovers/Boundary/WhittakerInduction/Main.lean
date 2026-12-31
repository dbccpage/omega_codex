import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.EarlyHalf
import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.PeriodicMeasure
import Gln.GaussianModel.AllRanks.TestFunctions.CompactSupportDense

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Grand.Test Grand.𝔸 Filter Topology Set Support MeasureTheory
open Matrix hiding vec map
variable {P : Type} {n j : ℕ} [HasField n] [Divisors P] {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {E : Type*} [Values E]
  {l l' : Multiset (P → ℝ)} {K : Set (Frame n (j + 1))} {w : Frame n (j + 1) → ℂ} {g : Test (Fin n) ℝ} {μ : Test (Fin n) ℂ}

theorem IsKernel.smul (k : IsKernel μ) (c : ℂ) : IsKernel (c • μ) :=
  ⟨k.1.smul_left (f := fun _ => c), fun t z => by simp only [Test.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul, k.2 t z, mul_zero]⟩

theorem IsKernel.exists_eq (k : IsKernel μ) {b : Test (Fin n) ℝ} (s : Selects b) :
    ∃ c : ℂ, ∀ t, reflect (transform μ) (rat t) = (c • toComplex (twist n • b)) (rat t) := by
  refine ⟨reflect (transform μ) ((twist n).1 *ᵥ rat (restrictionCoordinates n (first n))), fun r => ?_⟩
  obtain ⟨t, e⟩ : ∃ t, rat r = (twist n).1 *ᵥ rat (restrictionCoordinates n t) :=
    ⟨(restrictionCoordinates n).symm fun i => restrictionCoordinateSign n i * r i, by
      rw [twist_mulVec]; ext1; simp only [rat_apply, LinearEquiv.apply_symm_apply, map_mul, map_intCast, ← mul_assoc, restrictionCoordinateSign_mul_self, one_mul]⟩
  rw [e, Test.smul_apply, toComplex_apply, twist_apply, mulVec_mulVec, val_twistIn_mul_self, one_mulVec]
  obtain rfl | z := eq_or_ne t (first n)
  · rw [s.one.self_of_nhds]; simp
  rw [image_eq_zero_of_notMem_tsupport (mt s.eq z), reflect_apply, transform_apply]
  simpa [dotProduct_comm] using k.2 t z

namespace Measures
variable (M : Measures S late E)

theorem of_limit (f : Fits S late l (orbit μ K)) (m : HasCompactSupport μ) (hw : IsWeight K w) (A : ℝ)
    (h : ∀ ε > 0, ∃ w', IsWeight K w' ∧ M.ν l (fun Λ => (average μ w' Λ).re) = 0 ∧ ∀ Λ, ‖w' Λ - w Λ‖ ≤ ε * A) :
    M.ν l (fun Λ => (average μ w Λ).re) = 0 := by
  obtain ⟨C, b⟩ := M.bound f
  refine Values.eq_zero (y := (A * (∫ x, ‖μ x‖) ^ j) • C) fun ε p => ?_
  obtain ⟨w', hw', z, le⟩ := h ε p
  have le (Λ) := (Complex.abs_re_le_norm _).trans (norm_average_le (μ := μ) (w := w' - w) le Λ)
  have := ((hw'.sub hw).average m).re.abs_le b ((abs_nonneg _).trans (le 0)) le
  simp only [average_sub m hw'.1 hw.1, Complex.sub_re] at this
  rwa [← Pi.sub_def, map_sub, z, zero_sub, abs_neg, mul_assoc, mul_smul] at this

variable (h : Halves S early late) (k : IsKernel μ)
include h k

theorem step (ih : M.Kills j early μ) (lt : j < frank n) (dl : ∀ u ∈ l, S.IsDiv u ∧ 0 ≤ u) (le : Under l' l) (d : ∀ u ∈ l', S.IsDiv u)
    (c : IsCompact K) (good : ∀ Λ ∈ K, Indep Λ ∧ Good early late S (j + 1) l Λ) (hw : IsWeight K w) (cg : HasCompactSupport g)
    (ind : ∀ x, adelicCoordinates n x ∈ tsupport g → ∀ Λ ∈ K, Indep (Fin.cons x Λ : Frame n (j + 2))) :
    M.ν l' (fun Λ : Frame n (j + 2) => (average μ (fun Λ => g (adelicCoordinates n (Λ 0)) • w (Fin.tail Λ)) Λ).re) = 0 := by
  have f := fits_orbit k.1 le d c good
  have ind (x) (m) : ∀ Λ ∈ orbit μ K, Indep (Fin.cons x Λ : Frame n (j + 2)) := forall_mem_image.2 fun p e => by
    simpa using (ind x m _ e.2).move ((good _ e.2).1.unslide p.1) (sameFlag_unslide _ _).span_le (zero_mem _)
  have key {μ'} (k' : IsKernel μ') {w} (hw : IsWeight K w) : M.ν l' (fun Λ => ∫ x, moved g (fun Λ => (average μ w Λ).re) x Λ * (μ' x).re) = 0 := by
    refine M.eq_zero_of_dual h f fun F rad pair => ?_
    have W := (hw.average k.1).re
    have := parts_neBot f.1
    obtain ⟨T, p, eq⟩ := pair _ W
    obtain ⟨b, sel⟩ := exists_selects n
    obtain ⟨a, e⟩ := k'.exists_eq sel
    have cm := (continuous_cols (n := n) (j := j + 1)).matrix_transpose
    have late (μ) := M.form_twisted_transform_eq_integral f cg ind h W rad eq (μ := μ)
    rw [M.integral_moved f cg ind W rad k'.1, ← neg_eq_zero, ← integral_neg]
    simp only [← neg_mul]
    rw [← late _ k'.1, p.twisted.form_congr f.1 cm (rad.continuous W.continuous_moved (f.exists_swept cg ind W)).neg
      (fun t x => congrArg (-F ·) (M.moved_rat f cg ind W t x)) late e]
    refine p.twisted.form_eq_zero f.1 cm (fun φ cφ => ((M.tendsto_early h ih lt k.1 dl le d c good hw pair sel (φ := twist n • rePart (a • φ)) ?_).congr
      fun π => Finset.sum_congr rfl fun i _ => (eq ..).symm.trans (congrArg (T · _) ?_)).limUnder_eq) _
    · refine .intro (cφ.isCompact.image (f := ((twist n).1 *ᵥ ·)) (by fun_prop)) fun y => not_imp_comm.1 fun z =>
        ⟨(twist n).1 *ᵥ y, subset_tsupport _ fun e => z ?_, by simp⟩
      simp [twist_apply, -act_apply, show φ _ = 0 from e]
    · ext y
      simp only [selected_apply, DistribSMul.toLinearMap_apply, twist_apply, Test.map_apply, along_apply, Test.smul_apply, toComplex_apply, cols,
        resMat_transpose, transpose_mul, transpose_transpose, transpose_twistIn, mulVec_mulVec, mul_assoc (twist n).1, mul_assoc (resMat n _),
        val_twistIn_mul_self, mul_one]
      rw [← mul_assoc (twist n).1, val_twistIn_mul_self, one_mul]
      simp; ring
  have i (Λ : Frame n (j + 2)) {μ'} (k' : IsKernel μ') : ∫ x, g (adelicCoordinates n (Λ 0 + comb x (Fin.tail Λ))) * (μ' x).re =
      (∫ x, g (adelicCoordinates n (Λ 0 + comb x (Fin.tail Λ))) * μ' x).re := by
    simpa using integral_re (Continuous.integrable_of_hasCompactSupport (μ := volume) (by fun_prop)
      (k'.1.mul_left (f := fun x => (g (adelicCoordinates n (Λ 0 + comb x (Fin.tail Λ))) : ℂ))))
  refine Eq.trans ?_ (sub_eq_zero.2 ((key k hw).trans (key (k.smul .I) (w := Complex.I • w) (hw.smul (f := fun _ => Complex.I) continuous_const)).symm))
  rw [← map_sub]
  congr 1 with Λ
  simp only [Complex.real_smul, average_cons (fun x => (g (adelicCoordinates n x) : ℂ)), Pi.sub_apply, moved, mul_right_comm _ (average ..).re, integral_mul_const]
  rw [i Λ k, i Λ (k.smul _), average_smul]
  simp only [Test.smul_apply, smul_eq_mul, mul_left_comm _ Complex.I, integral_const_mul]
  simp

omit h in
theorem kills_zero : M.Kills 0 early μ := by
  intro l l' K w _ le d c good hw
  have z : ∀ Λ ∈ orbit μ K, Indep Λ ∧ Near late S.Null l' Λ :=
    forall_mem_image.2 fun _ m => have ⟨i, g⟩ := good _ m.2; ⟨i, i.near isLower_null (isLower_null g le)⟩
  exact M.null ⟨isCompact_orbit k.1 c, (z · · |>.1), d, (z · · |>.2.vertical)⟩ (z · · |>.2) (hw.average k.1).re

theorem kills_succ (ih : M.Kills j early μ) (lt : j < frank n) : M.Kills (j + 1) early μ := by
  intro l l' K w dl le d c good hw
  obtain ⟨Q, cQ, int, good⟩ := exists_compact_between (U := {Λ : Frame n (j + 2) | Indep Λ ∧ Good early late S (j + 1) l (Fin.tail Λ)}) c
    (isOpen_indep.inter (isOpen_iff_mem_nhds.2 fun Λ (g : Good early late S (j + 1) l (Fin.tail Λ)) =>
      (continuous_id.finTail.tendsto Λ).eventually g.eventually)) good
  have f : Fits S late l' (orbit μ Q) := ⟨isCompact_orbit k.1 cQ, forall_mem_image.2 fun _ m => (good m.2).1.unslide _, d, forall_mem_image.2 fun p m =>
    (((Eventually.self_of_nhds (good m.2).2).1 _ (sameFlag_unslide _ _)).mono isLower_vertical le).cons isLower_vertical
      (((good m.2).1.unslide p.1).ne_zero 0)⟩
  let mk (y) (Λ : Frame n (j + 1)) : Frame n (j + 2) := Fin.cons ((adelicCoordinates n).symm y) Λ
  have cm : Continuous mk.uncurry := .finCons ((continuous_adelicCoordinates_symm n).comp continuous_fst) continuous_snd
  have eta (Λ : Frame n (j + 2)) : mk (adelicCoordinates n (Λ 0)) (Fin.tail Λ) = Λ := by simp [mk]
  have cK (y) : IsCompact (mk y ⁻¹' K) := (c.image continuous_id.finTail).of_isClosed_subset (c.isClosed.preimage (cm.uncurry_left y)) fun _ m => ⟨_, m, rfl⟩
  have W (y) : IsWeight (mk y ⁻¹' K) fun Λ => w (mk y Λ) := ⟨hw.1.comp (cm.uncurry_left y), hw.mem⟩
  refine M.of_limit f k.1 (hw.mono (int.trans interior_subset)) 1 fun ε p => ?_
  have := parts_neBot (cQ.image (f := fun Λ => adelicCoordinates n (Λ 0)) (by fun_prop))
  obtain ⟨π, near, fine⟩ := ((eventually_near (S := (fun Λ => adelicCoordinates n (Λ 0)) '' Q) (F := fun y Λ => w (mk y Λ)) (hw.1.comp cm)
    (cQ.image continuous_id.finTail) p).and <| eventually_parts (Q := fun a f => HasCompactSupport f ∧ ∀ y ∈ tsupport f, ∀ Λ ∈ mk a ⁻¹' K, mk y Λ ∈ Q) fun a _ =>
      have ⟨U, m, s, c⟩ := local_compact_nhds ((cK a).eventually_forall_of_forall_eventually (P := (mk · · ∈ Q)) fun Λ m =>
        cm.tendsto (a, Λ) (mem_interior_iff_mem_nhds.1 (int m)))
      ⟨U, m, fun _ t => ⟨c.of_isClosed_subset (isClosed_tsupport _) t, t.trans s⟩⟩).exists
  have V (i) {g : _ → ℝ} (cg : Continuous g) (s : tsupport g ⊆ tsupport (π.ω i)) : IsWeight Q fun Λ => g (adelicCoordinates n (Λ 0)) • w (mk (π.pt i) (Fin.tail Λ)) :=
    ⟨(cg.comp ((continuous_adelicCoordinates₃ n).comp (continuous_apply 0))).smul ((W _).1.comp continuous_id.finTail), fun {Λ} z =>
      eta Λ ▸ (fine i).2 _ (s (subset_tsupport _ (left_ne_zero_of_smul z))) _ (hw.mem (right_ne_zero_of_smul z))⟩
  have V' (i) := V i (π.ω i).continuous le_rfl
  refine ⟨_, .sum V', ?_, fun Λ => ?_⟩
  swap
  · by_cases m : Λ ∈ Q
    · simpa only [eta, Finset.sum_apply, mul_one, id] using near _ (mem_image_of_mem _ m) _ (mem_image_of_mem _ m)
    · rw [(IsWeight.sum V').eq_zero m, (hw.mono (int.trans interior_subset)).eq_zero m]; simpa using p.le
  rw [average_sum k.1 fun i => (V' i).1, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨A, -, a⟩ := hw.exists_bound c
  refine M.of_limit f k.1 (V' i) A fun δ q => ?_
  obtain ⟨g, b⟩ := exists_below (π.ω i).continuous (fine i).1 (π.nonneg i) q
  have s : tsupport g ⊆ tsupport (π.ω i) := closure_mono fun y z e => z (((b y).2.1.trans_eq e).antisymm (b y).1)
  have next (Λ) (m : mk (π.pt i) Λ ∈ K) : Indep Λ ∧ Good early late S (j + 1) l Λ := by
    simpa only [mk, Fin.tail_cons] using (good (interior_subset (int m))).imp_left Indep.tail
  have z := M.step (g := g) h k ih lt dl le d (cK (π.pt i)) next (W _) ((fine i).1.of_isClosed_subset (isClosed_tsupport _) s)
    fun x m Λ e => by simpa [mk] using (good ((fine i).2 _ (s m) Λ e)).1
  refine ⟨_, V i g.continuous s, z, fun Λ => ?_⟩
  rw [← sub_smul, norm_smul]
  gcongr
  exacts [by have := b (adelicCoordinates n (Λ 0)); exact abs_le.2 ⟨by linarith, by linarith⟩, a _]

theorem average_eq_zero (lt : j < frank n) (d : ∀ u ∈ l, S.IsDiv u ∧ 0 ≤ u) (c : IsCompact K)
    (g : ∀ Λ ∈ K, Indep Λ ∧ Good early late S j l (Fin.tail Λ)) (hw : IsWeight K w) : M.ν l (fun Λ => (average μ w Λ).re) = 0 :=
  have all (j) : j < frank n → M.Kills j early μ := by
    induction j with
    | zero => exact fun _ => M.kills_zero k
    | succ j ih => exact fun _ => M.kills_succ h k (ih (by omega)) (by omega)
  all j lt d .rfl (d · · |>.1) c g hw

end Measures
end FormsAsCovers.Boundary
