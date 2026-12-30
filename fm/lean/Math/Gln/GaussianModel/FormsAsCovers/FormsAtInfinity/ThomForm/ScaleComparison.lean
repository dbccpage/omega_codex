import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.NewtonOperatorBounds
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Set MeasureTheory Matrix
open scoped ContDiff

variable {n : ℕ} [NeZero n] {ι : Type} {r w ε : ι → ℝ} {x : Point n}

def focus (r ε : ℝ) (x : Point n) (v : Flat n) : Flat n :=
  v + Sum.elim (γ := ℂ) 0 (perp x.2.1 fun a => yAt x * r * v (.inl a) + (ε - 1) * v (.inr a) - len x.2.1 * βC a x)

theorem integral_focus (hx : x ∈ dom n) (r : ℝ) {ε : ℝ} (p : 0 < ε) (F : Flat n → ExteriorFockSpace (Idx n)) :
    ∫ v, F (focus r ε x v) = (ε ^ (2 * (n - 1)))⁻¹ • ∫ v, F v := by
  have z := Complex.ofReal_ne_zero.2 p.ne'
  let A : Matrix (Period n) (Period n) ℂ := fromBlocks 1 0 ((yAt x * r) • (1 - vecMulVec (dualP · x) x.2.1))
    ((ε : ℂ) • (1 + vecMulVec (((ε : ℂ)⁻¹ - 1) • (dualP · x)) x.2.1))
  have a : A.det = (ε : ℂ) ^ (n - 1) := by
    rw [det_fromBlocks_zero₁₂, det_smul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
      dotProduct_comm, dotProduct, sum_dualP_mul_eq_one hx.1, pow_sub₀ _ z NeZero.one_le]
    simp
  let L := (toLin' A).restrictScalars ℝ
  have d : L.det = ε ^ (2 * (n - 1)) := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', a, Algebra.norm_complex_apply]; simp [pow_mul, sq]
  have e (v) : focus r ε x v = L v + focus r ε x 0 := by
    change _ = A *ᵥ v + _
    simp only [A, fromBlocks_mulVec, smul_mulVec, sub_mulVec, add_mulVec, one_mulVec, vecMulVec_mulVec]
    ext (a | a)
    · simp [focus]
    · simp [focus, perp_apply hx.1, dotProduct, sub_mul _ _ (x.2.1 _), add_mul _ _ (x.2.1 _), Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum, mul_comm (x.2.1 _)]
      field_simp; ring
  have d0 : L.det ≠ 0 := by rw [d]; positivity
  have i := (L.equivOfDetNeZero d0).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.integral_map (μ := volume)
    fun v => F (v + focus r ε x 0)
  change ∫ v, _ ∂Measure.map L _ = ∫ v, F (L v + _) at i
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ d0, integral_smul_measure, integral_add_right_eq_self, d,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)] at i
  simp only [i, ← e]

omit [NeZero n] in
theorem glide_focus (hx : x ∈ dom n) (r : ℝ) {ε : ℝ} (p : 0 < ε) (v) :
    zoom ε⁻¹ (drop (glide r (focus r ε x v) x)) = glide r v (zoom 0 x) := by
  have z := Complex.ofReal_ne_zero.2 p.ne'
  have l : (len x.2.1 : ℂ) ≠ 0 := by exact_mod_cast (len_pos hx.1).ne'
  have q (s j) : proj x.2.1 s j = (len x.2.1 : ℂ)⁻¹ * (s j - (∑ a, s a * x.2.1 a) * dualP j x) := by
    simp [← perp_apply hx.1, perp, l]
  have m : glide r (focus r ε x v) x ∈ dom n := by simpa
  have g : (zoom ε⁻¹ (drop (glide r (focus r ε x v) x))).1 = (glide r v (zoom 0 x)).1 := by
    ext; simp [drop, glide, shift, frameAt, gen, focus]
  refine Prod.ext g (Prod.ext (by simp [drop, glide]) (funext fun k => ?_))
  rw [← sum_βC_mul (x := zoom ε⁻¹ (drop _)) m, ← sum_βC_mul (x := glide r v _) (by simpa), g]
  refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
  have d (u) : dualP i (shift u x) = dualP i x := by simp [dualP_apply]
  rw [βC_zoom, βC_drop m]
  simp only [glide, βC_shift _ hx, βC_shift (x := zoom 0 x) _ hx, yAt_shift _ hx, d]
  simp [q, focus, perp_apply hx.1, sub_mul _ _ (x.2.1 _), add_mul _ _ (x.2.1 _), Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, sum_dualP_mul_eq_one hx.1, ← yAt_eq]
  field_simp; ring

theorem weak_dilate {V : ι → Point n → ExteriorFockSpace (Idx n)} {C : ℝ} (h : Bdd (dom n) w V) (m : ∀ i, r i ∈ Icc 0 1) (p : ∀ i, ε i ∈ Ioc 0 1)
    (s : ∀ i, ∀ x ∈ dom n, yAt x = 0 → C < rho x → V i x = 0) :
    Weak r w fun i x => (ε i ^ (2 * (n - 1)))⁻¹ • V i (zoom (ε i)⁻¹ (drop x)) := by
  refine ⟨fun i x hx => (ContDiffAt.comp (g := V i) x (h.base.smooth i (zoom _ (drop x)) hx)
    (((zoom (ε i)⁻¹).restrictScalars ℝ).contDiff.contDiffAt.comp x (smooth_drop x hx))).const_smul _, fun {κ} j c φ q => ?_⟩
  have o := q.bdd.base.isOpen
  have a := q.bdd.move (Φ := fun z : (ℝ × ℝ) × Point n × Flat n => (z.2.1, focus z.1.1 z.1.2 z.2.1 z.2.2))
    (t := fun k => (r (j k), ε (j k))) isOpen_univ o (fun z (m : _ ∧ z.2.1 ∈ dom n) => by
      have k {h : Point n → ℂ} (s : Smooth h) : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Point n × Flat n => h z.2.1) z :=
        ContDiffAt.comp (g := h) z (s _ m.2) (by fun_prop)
      have y := k smooth_yAt
      have b (a) := k (βC a).smooth
      have e (a j) := k (h := fun x => ell x.2.1 a j) (ellCoef a j).smooth
      have l := k (h := fun x => (len x.2.1 : ℂ)) fun x hx => by
        simpa using (reciprocalLengthCoef.smooth x hx).fun_inv (by simpa using (len_pos hx.1).ne')
      have c : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
      refine contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.add (contDiffAt_pi.2 ?_))
      rintro (i | i)
      · exact contDiffAt_const
      · exact l.mul (.sum fun a _ => .mul (by have := b a; fun_prop) (e a i)))
    (fun _ m => m.2) (isCompact_Icc.prod isCompact_Icc) (subset_univ _) fun k => ⟨m _, Ioc_subset_Icc_self (p _)⟩
  have b := (h.reindex j).move (Φ := fun z : ℝ × Point n × Flat n => glide z.1 z.2.2 (zoom 0 z.2.1)) isOpen_univ o
    (fun z m => contDiffAt_glide (x := fun z : ℝ × Point n × Flat n => zoom 0 z.2.1) m.2 (c := by simp only [zoom_apply]; fun_prop))
    (fun _ m => by simpa using m.2) isCompact_Icc (subset_univ _) fun k => m (j k)
  refine (Compactly.integral (r := |c| + (n + 1) * |c| + |C|) ⟨isOpen_dom, a.smul b, fun k x hx v l => ?_⟩).congr fun k x hx => ?_
  · by_contra z
    obtain ⟨z, z'⟩ := smul_ne_zero_iff.1 z
    set u := focus (r (j k)) (ε (j k)) x v with hu
    have f (a) : ‖u a‖ ≤ |c| := (norm_le_pi_norm u a).trans ((not_lt.1 (mt (q.zero k x hx u) z)).trans (le_abs_self c))
    have m : zoom 0 x ∈ dom n := hx
    have g := not_lt.1 (mt (s (j k) (glide (r (j k)) v (zoom 0 x)) (by simpa) (by simp [glide, yAt_shift _ m])) z')
    replace g : len (perp x.2.1 fun a => v (.inr a)) ≤ C := by simpa [rho_eq, glide, βC_shift _ m, perp] using g
    refine l.not_ge ((pi_norm_le_iff_of_nonneg (by positivity)).2 ?_)
    rintro (i | i)
    · exact (show ‖v (.inl i)‖ ≤ |c| by simpa [hu, focus] using f (.inl i)).trans
        (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))
    have : v (.inr i) = u (.inr i) - perp x.2.1 (fun a => u (.inr a)) i + perp x.2.1 (fun a => v (.inr a)) i := by
      obtain ⟨t, e⟩ : ∃ t, u = v + Sum.elim (γ := ℂ) 0 (perp x.2.1 t) := ⟨_, rfl⟩
      simp [e, perp_apply hx.1, sub_mul _ _ (x.2.1 _), add_mul _ _ (x.2.1 _), Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum, sum_dualP_mul_eq_one hx.1]
    rw [this]
    refine norm_add_le_of_le (norm_sub_le_of_le (f _) ((norm_le_pi_norm _ i).trans ((perp_le hx.1 _).trans ?_)))
      ((le_len _ i).trans (g.trans (le_abs_self C)))
    gcongr
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg c)).2 fun _ => f _
  · simp only [smul_comm (φ k _), integral_smul]
    rw [← integral_focus hx (r (j k)) (p (j k)).1]
    simp only [glide_focus hx _ (p (j k)).1]

end FormsAsCovers.Infinity.Thom
