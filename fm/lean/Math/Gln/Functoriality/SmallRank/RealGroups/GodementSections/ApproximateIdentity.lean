import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.LFunctions.TateThesis.ComplexPrincipalSeries
section
open MeasureTheory Filter Topology
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity

def IsInPositiveCone (e : ℝ) (z : ℂ) : Prop := ‖z - (‖z‖ : ℂ)‖ ≤ e * ‖z‖

theorem IsInPositiveCone.mul {e e' : ℝ} {a b : ℂ} (ha : IsInPositiveCone e a) (hb : IsInPositiveCone e' b) : IsInPositiveCone (e + e') (a * b) := by
  unfold IsInPositiveCone at *
  have h : a * b - ((‖a * b‖ : ℝ) : ℂ) = (a - (‖a‖ : ℂ)) * b + (‖a‖ : ℂ) * (b - (‖b‖ : ℂ)) := by
    rw [norm_mul]; push_cast; ring
  rw [h, norm_mul a b]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, norm_norm]
  nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg b), mul_le_mul_of_nonneg_left hb (norm_nonneg a)]

theorem IsInPositiveCone.mono {e e' : ℝ} {a : ℂ} (h : e ≤ e') (ha : IsInPositiveCone e a) : IsInPositiveCone e' a :=
  le_trans ha (mul_le_mul_of_nonneg_right h (norm_nonneg a))

theorem isInPositiveCone_ofReal {r : ℝ} (h : 0 ≤ r) : IsInPositiveCone 0 (r : ℂ) := by
  unfold IsInPositiveCone
  rw [Complex.norm_real, Real.norm_of_nonneg h]; simp

theorem isInPositiveCone_zero {e : ℝ} : IsInPositiveCone e 0 := by simp [IsInPositiveCone]

theorem eventually_isInPositiveCone_nhds_one {e : ℝ} (he : 0 < e) : ∀ᶠ z in 𝓝 (1 : ℂ), IsInPositiveCone e z := by
  have hc : Continuous fun z : ℂ => ‖z - (‖z‖ : ℂ)‖ - e * ‖z‖ := by fun_prop
  have h1 : (fun z : ℂ => ‖z - (‖z‖ : ℂ)‖ - e * ‖z‖) 1 < 0 := by simp [he]
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h1] with z hz
  unfold IsInPositiveCone; linarith

section
variable {X : Type} [MeasurableSpace X] {m : Measure X} {z : X → ℂ} {e : ℝ}

theorem int_bd (hz : ∀ x, IsInPositiveCone e (z x)) (hi : Integrable z m) :
    ‖(∫ x, z x ∂m) - ((∫ x, ‖z x‖ ∂m : ℝ) : ℂ)‖ ≤ e * ∫ x, ‖z x‖ ∂m := by
  have h1 : ((∫ x, ‖z x‖ ∂m : ℝ) : ℂ) = ∫ x, ((‖z x‖ : ℝ) : ℂ) ∂m := integral_ofReal.symm
  have h2 : Integrable (fun x => ((‖z x‖ : ℝ) : ℂ)) m := hi.norm.ofReal
  rw [h1, ← integral_sub hi h2, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.norm.const_mul e) (ae_of_all _ hz)

theorem int_lo (he : e ≤ 1 / 2) (hz : ∀ x, IsInPositiveCone e (z x)) (hi : Integrable z m) :
    (∫ x, ‖z x‖ ∂m) ≤ 2 * ‖∫ x, z x ∂m‖ := by
  have h := int_bd hz hi
  have p0 : 0 ≤ ∫ x, ‖z x‖ ∂m := integral_nonneg fun _ => norm_nonneg _
  have h2 := norm_sub_norm_le ((∫ x, ‖z x‖ ∂m : ℝ) : ℂ) (∫ x, z x ∂m)
  rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg p0] at h2
  nlinarith

theorem isInPositiveCone_integral (he0 : 0 ≤ e) (he : e ≤ 1 / 2) (hz : ∀ x, IsInPositiveCone e (z x)) : IsInPositiveCone (4 * e) (∫ x, z x ∂m) := by
  by_cases hi : Integrable z m
  · have h := int_bd hz hi
    have hl := int_lo he hz hi
    have p0 : 0 ≤ ∫ x, ‖z x‖ ∂m := integral_nonneg fun _ => norm_nonneg _
    set I := ∫ x, z x ∂m
    set p := ∫ x, ‖z x‖ ∂m
    have h2 : |‖I‖ - p| ≤ ‖I - (p : ℂ)‖ := by
      have := abs_norm_sub_norm_le I (p : ℂ)
      rwa [Complex.norm_real, Real.norm_of_nonneg p0] at this
    have h3 : I - (‖I‖ : ℂ) = (I - (p : ℂ)) + ((p - ‖I‖ : ℝ) : ℂ) := by push_cast; ring
    unfold IsInPositiveCone
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    nlinarith [h2.trans h, mul_nonneg he0 p0]
  · rw [integral_undef hi]; exact isInPositiveCone_zero
end
end ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity
end
end
section
open Matrix MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def IsLowerTriangularGL₃ (b : G 𝕜 n) : Prop := b.val.transpose.BlockTriangular id
def topRows (g : G 𝕜 (n + 1)) : Matrix (Fin n) (Fin (n + 1)) 𝕜 := fun r => g.val r.castSucc
variable (𝕜 n) in
def E0 : Matrix (Fin n) (Fin (n + 1)) 𝕜 := fun r c => if c = r.castSucc then 1 else 0
def LeftSquareBlock (X : Matrix (Fin n) (Fin (n + 1)) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := fun r c => X r c.castSucc

theorem hy_eq (h : G 𝕜 n) (g : G 𝕜 (n + 1)) : hy h 0 g = h.val * topRows g := by
  ext r c
  simp only [hy, Matrix.mul_apply, Fin.sum_univ_castSucc, of_apply, Fin.snoc_castSucc, Fin.snoc_last]
  simp [topRows]

theorem topRows_mul (g v : G 𝕜 (n + 1)) : topRows (g * v) = topRows g * v.val := by
  ext r c; simp [topRows, Matrix.mul_apply]

theorem topRows_one : topRows (1 : G 𝕜 (n + 1)) = E0 𝕜 n := by
  ext r c
  simp only [topRows, E0, Units.val_one, Matrix.one_apply]
  by_cases h : c = r.castSucc
  · simp [h]
  · rw [if_neg h, if_neg (fun e => h e.symm)]

theorem squareBlock_mul (A : Matrix (Fin n) (Fin n) 𝕜) (X : Matrix (Fin n) (Fin (n + 1)) 𝕜) : LeftSquareBlock (A * X) = A * LeftSquareBlock X := by
  ext r c; simp [LeftSquareBlock, Matrix.mul_apply]

theorem LK_E0_eq_one : LeftSquareBlock (E0 𝕜 n) = 1 := by
  ext r c
  simp only [LeftSquareBlock, E0, Matrix.one_apply, Fin.castSucc_inj]
  by_cases h : c = r
  · simp [h]
  · rw [if_neg h, if_neg (fun e => h e.symm)]

theorem continuous_LK : Continuous (LeftSquareBlock : Matrix (Fin n) (Fin (n + 1)) 𝕜 → _) :=
  continuous_matrix fun r c => continuous_id.matrix_elem r c.castSucc

theorem continuous_topRows : Continuous (topRows : G 𝕜 (n + 1) → _) :=
  continuous_matrix fun r c => Units.continuous_val.matrix_elem r.castSucc c

theorem im_mem {V : Set (G 𝕜 n)} (h : V ∈ 𝓝 (1 : G 𝕜 n)) :
    (fun g : G 𝕜 n => (g.val : Matrix (Fin n) (Fin n) 𝕜)) '' V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) 𝕜) :=
  LocalHarmonicAnalysis.Lr.A.isOpenEmbedding_eG.isOpenMap.image_mem_nhds h

theorem preimage_LK_mem_nhds_E0 {O : Set (Matrix (Fin n) (Fin n) 𝕜)} (h : O ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) 𝕜)) :
    {X | LeftSquareBlock X ∈ O} ∈ 𝓝 (E0 𝕜 n) :=
  continuous_LK.continuousAt.preimage_mem_nhds (by rw [LK_E0_eq_one]; exact h)

theorem squareBlock_topRows_mem_nhds {O : Set (Matrix (Fin n) (Fin n) 𝕜)} (h : O ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) 𝕜)) :
    {g : G 𝕜 (n + 1) | LeftSquareBlock (topRows g) ∈ O} ∈ 𝓝 (1 : G 𝕜 (n + 1)) :=
  (continuous_LK.comp continuous_topRows).continuousAt.preimage_mem_nhds (by
    show O ∈ 𝓝 (LeftSquareBlock (topRows 1)); rw [topRows_one, LK_E0_eq_one]; exact h)

def AppendLastUnitRow (A : Matrix (Fin n) (Fin n) 𝕜) (X : Matrix (Fin n) (Fin (n + 1)) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  fun r => Fin.lastCases (motive := fun _ => Fin (n + 1) → 𝕜) (fun c => if c = Fin.last n then 1 else 0) (fun r' => (A * X) r') r

theorem Ps_cont : Continuous fun p : Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin (n + 1)) 𝕜 => AppendLastUnitRow p.1 p.2 := by
  refine continuous_matrix fun r c => ?_
  induction r using Fin.lastCases with
  | last => simpa [AppendLastUnitRow] using continuous_const
  | cast r => simpa [AppendLastUnitRow] using (continuous_fst.matrix_mul continuous_snd).matrix_elem r c

theorem Ps_one : AppendLastUnitRow (1 : Matrix (Fin n) (Fin n) 𝕜) (E0 𝕜 n) = 1 := by
  ext r c
  induction r using Fin.lastCases with
  | last =>
    simp only [AppendLastUnitRow, Fin.lastCases_last, Matrix.one_apply]
    by_cases h : c = Fin.last n
    · simp [h]
    · rw [if_neg h, if_neg (fun e => h e.symm)]
  | cast r =>
    simp only [AppendLastUnitRow, Fin.lastCases_castSucc, Matrix.one_mul, E0, Matrix.one_apply]
    by_cases h : c = r.castSucc
    · simp [h]
    · rw [if_neg h, if_neg (fun e => h e.symm)]

theorem exists_nhds_topRows_eq_mul {Vb : Set (G 𝕜 (n + 1))} (h : Vb ∈ 𝓝 (1 : G 𝕜 (n + 1))) :
    ∃ V' ∈ 𝓝 (1 : G 𝕜 n), ∃ W ∈ 𝓝 (E0 𝕜 n), ∀ u ∈ V', ∀ X ∈ W, ∃ v ∈ Vb, topRows v = u.val * X := by
  have h1 := im_mem h
  have h2 : (fun p : Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin (n + 1)) 𝕜 => AppendLastUnitRow p.1 p.2) ⁻¹' _ ∈
      𝓝 ((1 : Matrix (Fin n) (Fin n) 𝕜), E0 𝕜 n) :=
    Ps_cont.continuousAt.preimage_mem_nhds (by simpa only [Ps_one] using h1)
  obtain ⟨A, hA, W, hW, hs⟩ := mem_nhds_prod_iff.1 h2
  refine ⟨(fun g : G 𝕜 n => (g.val : Matrix (Fin n) (Fin n) 𝕜)) ⁻¹' A,
    Units.continuous_val.continuousAt.preimage_mem_nhds (by simpa using hA), W, hW, fun u hu X hX => ?_⟩
  obtain ⟨v, hv, e⟩ := hs (mk_mem_prod hu hX)
  refine ⟨v, hv, ?_⟩
  ext r c
  have := congrFun (congrFun e r.castSucc) c
  simpa [topRows, AppendLastUnitRow] using this

theorem lb_of {b : G 𝕜 n} (hb : IsLowerTriangularGL₃ b) {g v : G 𝕜 (n + 1)} (e : topRows g = b.val * topRows v) : IsLowerTriangularGL₃ (g * v⁻¹) := by
  have h1 : topRows (g * v⁻¹) = b.val * E0 𝕜 n := by
    rw [topRows_mul, e, Matrix.mul_assoc, ← topRows_mul, mul_inv_cancel, topRows_one]
  intro r c hrc
  change c < r at hrc
  show (g * v⁻¹).val c r = 0
  obtain ⟨c', rfl⟩ : ∃ c' : Fin n, c = c'.castSucc :=
    ⟨⟨c.val, by have := r.isLt; have : c.val < r.val := hrc; omega⟩, rfl⟩
  have h2 := congrFun (congrFun h1 c') r
  refine (show _ = _ from h2).trans ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : r = d.castSucc
  · subst hd
    have : c' < d := by simpa using hrc
    rw [show b.val c' d = 0 from hb this, zero_mul]
  · simp [E0, hd]

theorem exists_nhds_inv_mem_of_mul_topRows_eq {Q : Set (G 𝕜 n)} (h : Q ∈ 𝓝 (1 : G 𝕜 n)) :
    ∃ A ∈ 𝓝 (1 : G 𝕜 (n + 1)), ∃ W ∈ 𝓝 (E0 𝕜 n), ∀ g ∈ A, ∀ X ∈ W, ∀ x : G 𝕜 n, x.val * topRows g = X → x⁻¹ ∈ Q := by
  obtain ⟨Q1, h1, hs⟩ := exists_nhds_split_inv h
  have hO := im_mem h1
  refine ⟨_, squareBlock_topRows_mem_nhds hO, _, preimage_LK_mem_nhds_E0 hO, fun g hg X hX x e => ?_⟩
  obtain ⟨p, hp, ep⟩ := hg
  obtain ⟨q, hq, eq⟩ := hX
  have : x * p = q := Units.ext (by
    have := congrArg LeftSquareBlock e
    rw [squareBlock_mul] at this
    rw [Units.val_mul]
    simp only at ep eq
    rw [ep, this, eq])
  have e2 : x⁻¹ = p / q := by rw [← this, div_eq_mul_inv, _root_.mul_inv_rev, mul_inv_cancel_left]
  rw [e2]; exact hs p hp q hq

theorem exB {W : Set (Fin n → Fin (n + 1) → 𝕜)} {x0 : Fin n → Fin (n + 1) → 𝕜} (h : W ∈ 𝓝 x0) :
    ∃ Φ : SchwartzMatrixSpace 𝕜 n (n + 1), (∀ x, ∃ r : ℝ, 0 ≤ r ∧ Φ x = r) ∧ (∀ x, Φ x ≠ 0 → x ∈ W) ∧ Φ x0 = 1 := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h
  let b : ContDiffBump x0 := ⟨r / 2, r, by positivity, by linarith⟩
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), fun x => ⟨b x, b.nonneg, rfl⟩, fun x hx => ?_, ?_⟩
  · have : x ∈ Function.support b := fun e => hx (by change ((b x : ℝ) : ℂ) = 0; rw [e]; rfl)
    rw [b.support_eq] at this
    exact hb this
  · change ((b x0 : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]; rfl
end ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity
end
end
section
open Matrix MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ} {χ : 𝕜 → ℂ}

theorem isInPositiveCone_abs_cpow (x : 𝕜) {s : ℂ} (r : ℝ) (e : s = r) : IsInPositiveCone 0 (ab x s) := by
  have : ab x s = ((‖x‖ ^ (dk 𝕜 * r) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (norm_nonneg _), ab, e]; push_cast; rfl
  rw [this]; exact isInPositiveCone_ofReal (Real.rpow_nonneg (norm_nonneg _) _)

theorem ab_one (s : ℂ) {x : 𝕜} (h : ‖x‖ = 1) : ab x s = 1 := by simp [ab, h]

theorem continuous_det_gl₂ : Continuous (dt : G 𝕜 m → 𝕜) := Continuous.matrix_det Units.continuous_val

theorem det_gl_ne_zero (g : G 𝕜 m) : dt g ≠ 0 := g.det_ne_zero

theorem det_gl_one : dt (1 : G 𝕜 m) = 1 := by simp [dt]

theorem chi_cont (h : IsQuasiCharacter₂ χ) : Continuous fun g : G 𝕜 m => χ (dt g) :=
  h.sm.continuousOn.comp_continuous continuous_det_gl₂ det_gl_ne_zero

theorem ab_cont (s : ℂ) : Continuous fun g : G 𝕜 m => ab (dt g) s := by
  unfold ab
  refine Continuous.cpow (by have := continuous_det_gl₂ (𝕜 := 𝕜) (m := m); fun_prop) continuous_const fun g => ?_
  exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 (det_gl_ne_zero g))

theorem eventually_isInPositiveCone_char_det (h : IsQuasiCharacter₂ χ) {e : ℝ} (he : 0 < e) : ∀ᶠ g in 𝓝 (1 : G 𝕜 m), IsInPositiveCone e (χ (dt g)) := by
  have h1 : Tendsto (fun g : G 𝕜 m => χ (dt g)) (𝓝 1) (𝓝 1) := by
    have := (chi_cont h (m := m)).tendsto 1
    rwa [det_gl_one, h.one] at this
  exact h1.eventually (eventually_isInPositiveCone_nhds_one he)

theorem exists_nhds_isInPositiveCone_char_det (hχ : IsQuasiCharacter₂ χ) {e : ℝ} (he : 0 < e) {V : Set (G 𝕜 n)} (hV : V ∈ 𝓝 (1 : G 𝕜 n)) :
    ∃ Vc ∈ 𝓝 (1 : G 𝕜 (n + 1)), ∃ W ∈ 𝓝 (E0 𝕜 n), ∀ g ∈ Vc, IsInPositiveCone e (χ (dt g)) ∧
      ∀ X ∈ W, ∀ x : G 𝕜 n, x.val * topRows g = X → x⁻¹ ∈ V ∧ IsInPositiveCone e (χ (dt x)) := by
  have hQ : {w : G 𝕜 n | w ∈ V ∧ IsInPositiveCone e (χ (dt w⁻¹))} ∈ 𝓝 (1 : G 𝕜 n) := by
    have h1 : Tendsto (fun w : G 𝕜 n => w⁻¹) (𝓝 1) (𝓝 1) := continuous_inv.tendsto' 1 1 inv_one
    exact inter_mem hV (h1.eventually (eventually_isInPositiveCone_char_det hχ he))
  obtain ⟨A, hA, W, hW, hs⟩ := exists_nhds_inv_mem_of_mul_topRows_eq hQ
  refine ⟨A ∩ {g | IsInPositiveCone e (χ (dt g))}, inter_mem hA (eventually_isInPositiveCone_char_det hχ he), W, hW, fun g hg => ⟨hg.2, fun X hX x ex => ?_⟩⟩
  have := hs g hg.1 X hX x ex
  exact ⟨this.1, by simpa using this.2⟩

theorem isInPositiveCone_godement_integrand {F : G 𝕜 n → ℂ} {Φ : SchwartzMatrixSpace 𝕜 n (n + 1)} {g : G 𝕜 (n + 1)} {e : ℝ} {W : Set (Matrix (Fin n) (Fin (n + 1)) 𝕜)} {V : Set (G 𝕜 n)}
    (he : 0 ≤ e) (hp : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ Φ x = r) (hs : ∀ x, Φ x ≠ 0 → x ∈ W) (hF : ∀ h ∈ V, IsInPositiveCone e (F h))
    (hg : ∀ X ∈ W, ∀ x : G 𝕜 n, x.val * topRows g = X → x⁻¹ ∈ V ∧ IsInPositiveCone e (χ (dt x))) (h : G 𝕜 n) :
    IsInPositiveCone (2 * e) (Φ (hy h 0 g) * F h⁻¹ * (χ (dt h) * ab (dt h) ((n + 1) / 2))) := by
  by_cases h0 : Φ (hy h 0 g) = 0
  · rw [h0, zero_mul, zero_mul]; exact isInPositiveCone_zero
  · obtain ⟨hv, hc⟩ := hg _ (hs _ h0) h (hy_eq h g).symm
    obtain ⟨r, hr, er⟩ := hp (hy h 0 g)
    have h1 := ((er ▸ isInPositiveCone_ofReal hr : IsInPositiveCone 0 (Φ (hy h 0 g))).mul (hF _ hv)).mul
      (hc.mul (isInPositiveCone_abs_cpow (dt h) (((n : ℝ) + 1) / 2) (by push_cast; rfl)))
    exact h1.mono (by linarith)

theorem isInPositiveCone_godementSection {F : G 𝕜 n → ℂ} {Φ : SchwartzMatrixSpace 𝕜 n (n + 1)} {g : G 𝕜 (n + 1)} {e : ℝ} {W : Set (Matrix (Fin n) (Fin (n + 1)) 𝕜)} {V : Set (G 𝕜 n)}
    (he : 0 ≤ e) (he1 : e ≤ 1 / 9) (hp : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ Φ x = r) (hs : ∀ x, Φ x ≠ 0 → x ∈ W) (hF : ∀ h ∈ V, IsInPositiveCone e (F h))
    (hc : IsInPositiveCone e (χ (dt g))) (hg : ∀ X ∈ W, ∀ x : G 𝕜 n, x.val * topRows g = X → x⁻¹ ∈ V ∧ IsInPositiveCone e (χ (dt x))) :
    IsInPositiveCone (9 * e) (GodementSection χ F Φ g) := by
  have h1 := isInPositiveCone_integral (m := μG 𝕜 n) (e := 2 * e) (by linarith) (by linarith) (isInPositiveCone_godement_integrand he hp hs hF hg)
  have h2 := (hc.mul (isInPositiveCone_abs_cpow (dt g) ((n : ℝ) / 2) (by push_cast; rfl))).mul h1
  exact h2.mono (by linarith)

theorem exists_lowerTriangular_mul_of_godementSection_ne_zero {F : G 𝕜 n → ℂ} {Φ : SchwartzMatrixSpace 𝕜 n (n + 1)} {Vb : Set (G 𝕜 (n + 1))} {V : Set (G 𝕜 n)} {W : Set (Matrix (Fin n) (Fin (n + 1)) 𝕜)}
    (hW : ∀ u ∈ V, ∀ X ∈ W, ∃ v ∈ Vb, topRows v = u.val * X) (hF : ∀ g, F g ≠ 0 → ∃ b v, IsLowerTriangularGL₃ b ∧ v ∈ V ∧ g = b * v)
    (hs : ∀ x, Φ x ≠ 0 → x ∈ W) (g : G 𝕜 (n + 1)) (hg : GodementSection χ F Φ g ≠ 0) :
    ∃ b v, IsLowerTriangularGL₃ b ∧ v ∈ Vb ∧ g = b * v := by
  have h1 : ∃ h : G 𝕜 n, Φ (hy h 0 g) ≠ 0 ∧ F h⁻¹ ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hg
    have : (fun h : G 𝕜 n => Φ (hy h 0 g) * F h⁻¹ * (χ (dt h) * ab (dt h) ((n + 1) / 2))) = fun _ => 0 := by
      funext h
      by_cases h0 : Φ (hy h 0 g) = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [hc h h0, mul_zero, zero_mul]
    rw [GodementSection, this]; simp
  obtain ⟨h, h0, h2⟩ := h1
  obtain ⟨b, u, hb, hu, e⟩ := hF _ h2
  obtain ⟨v, hv, ev⟩ := hW u hu _ (hs _ h0)
  refine ⟨g * v⁻¹, v, lb_of hb ?_, hv, by group⟩
  rw [ev, hy_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul, ← e, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

theorem godementSection_one_ne_zero {F : G 𝕜 n → ℂ} {Φ : SchwartzMatrixSpace 𝕜 n (n + 1)} {e : ℝ} {W : Set (Matrix (Fin n) (Fin (n + 1)) 𝕜)} {V Cc : Set (G 𝕜 n)}
    (hχ : IsQuasiCharacter₂ χ) (he : 0 ≤ e) (he1 : e ≤ 1 / 4) (hp : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ Φ x = r) (hs : ∀ x, Φ x ≠ 0 → x ∈ W)
    (hF : ∀ h ∈ V, IsInPositiveCone e (F h)) (hg : ∀ X ∈ W, ∀ x : G 𝕜 n, x.val * topRows (1 : G 𝕜 (n + 1)) = X → x⁻¹ ∈ V ∧ IsInPositiveCone e (χ (dt x)))
    (hFc : Continuous F) (hF1 : F 1 ≠ 0) (hΦ : Φ (E0 𝕜 n) = 1) (hC : IsCompact Cc)
    (hCs : ∀ x, Φ x ≠ 0 → ∃ c ∈ Cc, c.val = LeftSquareBlock x) : GodementSection χ F Φ 1 ≠ 0 := by
  have : (μG 𝕜 n).IsHaarMeasure := by unfold μG; infer_instance
  set z : G 𝕜 n → ℂ := fun h => Φ (hy h 0 1) * F h⁻¹ * (χ (dt h) * ab (dt h) ((n + 1) / 2)) with hz
  have hcz : Continuous z := by
    have h1 : Continuous fun h : G 𝕜 n => hy h 0 (1 : G 𝕜 (n + 1)) := by
      simp only [hy_eq]
      exact Units.continuous_val.matrix_mul continuous_const
    exact ((Φ.continuous.comp h1).mul (hFc.comp continuous_inv)).mul ((chi_cont hχ).mul (ab_cont _))
  have hsz : HasCompactSupport z := by
    refine HasCompactSupport.intro hC fun h hh => ?_
    by_contra h0
    have h1 : Φ (hy h 0 1) = 0 := by
      by_contra h2
      obtain ⟨c, hc, ec⟩ := hCs _ h2
      have : c = h := Units.ext (by rw [ec, hy_eq, squareBlock_mul, topRows_one, LK_E0_eq_one, Matrix.mul_one])
      exact hh (this ▸ hc)
    exact h0 (by simp [hz, h1])
  have h1 : z 1 ≠ 0 := by
    have e1 : hy (1 : G 𝕜 n) 0 (1 : G 𝕜 (n + 1)) = E0 𝕜 n := by
      rw [hy_eq, topRows_one, Units.val_one, Matrix.one_mul]
    simp only [hz, e1, hΦ, det_gl_one, hχ.one, inv_one, ab_one _ (norm_one (α := 𝕜))]
    simpa using hF1
  have hpos : 0 < ∫ h, ‖z h‖ ∂μG 𝕜 n :=
    hcz.norm.integral_pos_of_hasCompactSupport_nonneg_nonzero hsz.norm (fun _ => norm_nonneg _) (norm_ne_zero_iff.2 h1)
  have hlo := int_lo (z := z) (m := μG 𝕜 n) (e := 2 * e) (by linarith) (isInPositiveCone_godement_integrand he hp hs hF hg) (hcz.integrable_of_hasCompactSupport hsz)
  have hI : (∫ h, z h ∂μG 𝕜 n) ≠ 0 := by
    intro e0
    rw [e0, norm_zero] at hlo
    linarith
  show χ (dt 1) * ab (dt 1) (n / 2) * (∫ h, z h ∂μG 𝕜 n) ≠ 0
  rw [det_gl_one, hχ.one, ab_one _ (norm_one (α := 𝕜)), one_mul, one_mul]
  exact hI
end ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity
end
end
section
open Matrix MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜]

theorem iteratedGodementSection_congr (C : CF 𝕜) {Φ Φ' : Tw 𝕜} (i : ℕ → C.I) (μ : ℕ → ℂ) :
    ∀ n, (∀ j < n, Φ j = Φ' j) → IteratedGodementSection C Φ i μ n = IteratedGodementSection C Φ' i μ n
  | 0, _ => rfl
  | n + 1, h => by
    show GodementSection _ (IteratedGodementSection C Φ i μ n) (Φ n) = GodementSection _ (IteratedGodementSection C Φ' i μ n) (Φ' n)
    rw [iteratedGodementSection_congr C i μ n (fun j hj => h j (by omega)), h n (by omega)]

def Pn (C : CF 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ) (n : ℕ) : Prop := ∀ e > (0 : ℝ), ∃ Vc ∈ 𝓝 (1 : G 𝕜 n), ∀ Vb ∈ 𝓝 (1 : G 𝕜 n),
  ∃ Φ : Tw 𝕜, (∀ g, IteratedGodementSection C Φ i μ n g ≠ 0 → ∃ b v, IsLowerTriangularGL₃ b ∧ v ∈ Vb ∧ g = b * v) ∧ (∀ g ∈ Vc, IsInPositiveCone e (IteratedGodementSection C Φ i μ n g)) ∧
    IteratedGodementSection C Φ i μ n 1 ≠ 0

theorem sh_mono {μ : ℕ → ℂ} {n : ℕ} (h : Sh μ (n + 1)) : Sh μ n := fun a b hab hb => h a b hab (by omega)

theorem inductive_statement_all_ranks (hJ : GodementEqJacquetIntegral) (C : CF 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ) : ∀ n, Sh μ n → Pn C i μ n
  | 0, _ => fun e he => ⟨univ, univ_mem, fun Vb hVb => ⟨fun _ => 0, fun g _ =>
      ⟨g, 1, fun r => r.elim0, mem_of_mem_nhds hVb, (mul_one g).symm⟩, fun g _ => by simp [IteratedGodementSection, IsInPositiveCone, he.le], by simp [IteratedGodementSection]⟩⟩
  | n + 1, hs => fun e he => by
    have he1 : 0 < min e 1 / 9 := by positivity
    have he2 : min e 1 / 9 ≤ 1 / 9 := by have := min_le_right e 1; linarith
    have he3 : 9 * (min e 1 / 9) ≤ e := by have := min_le_left e 1; linarith
    generalize min e 1 / 9 = e1 at he1 he2 he3
    have hq := C.qc (i n) (μ n)
    obtain ⟨V1, hV1, H⟩ := inductive_statement_all_ranks hJ C i μ n (sh_mono hs) e1 he1
    obtain ⟨Vc, hVc, W0, hW0, hc⟩ := exists_nhds_isInPositiveCone_char_det hq he1 hV1
    refine ⟨Vc, hVc, fun Vb hVb => ?_⟩
    obtain ⟨V2, hV2, W, hW, hw⟩ := exists_nhds_topRows_eq_mul hVb
    obtain ⟨Φ', h1, h2, h3⟩ := H V2 hV2
    obtain ⟨Cc, hCc, hCn⟩ := exists_compact_mem_nhds (1 : G 𝕜 n)
    obtain ⟨Φn, hp, hsu, h1n⟩ := exB (x0 := E0 𝕜 n) (inter_mem (inter_mem hW hW0) (preimage_LK_mem_nhds_E0 (im_mem hCn)))
    have eT : IteratedGodementSection C (Function.update Φ' n Φn) i μ (n + 1) = GodementSection (C.ch (i n) (μ n)) (IteratedGodementSection C Φ' i μ n) Φn := by
      show GodementSection _ (IteratedGodementSection C (Function.update Φ' n Φn) i μ n) (Function.update Φ' n Φn n) = _
      rw [iteratedGodementSection_congr C i μ n (fun j hj => Function.update_of_ne hj.ne _ _), Function.update_self]
    refine ⟨Function.update Φ' n Φn, ?_, ?_, ?_⟩
    · rw [eT]
      exact fun g hg => exists_lowerTriangular_mul_of_godementSection_ne_zero hw h1 (fun x hx => (hsu x hx).1.1) g hg
    · rw [eT]
      intro g hg
      exact (isInPositiveCone_godementSection he1.le he2 hp (fun x hx => (hsu x hx).1.2) h2 (hc g hg).1 (hc g hg).2).mono he3
    · rw [eT]
      exact godementSection_one_ne_zero hq he1.le (by linarith) hp (fun x hx => (hsu x hx).1.2) h2 (hc 1 (mem_of_mem_nhds hVc)).2
        (hJ 𝕜 C true Φ' i μ n (sh_mono hs)).1.1 h3 h1n hCc (fun x hx => by
          obtain ⟨c, hc', ec⟩ := (hsu x hx).2
          exact ⟨c, hc', ec⟩)

theorem exists_iteratedGodementSection_eq_const_mul (C : CF 𝕜) (Φ : Tw 𝕜) (i : ℕ → C.I) (μ : ℕ → ℂ) (n : ℕ) (c : ℂ) :
    ∃ Φ' : Tw 𝕜, IteratedGodementSection C Φ' i μ (n + 1) = fun g => c * IteratedGodementSection C Φ i μ (n + 1) g := by
  refine ⟨Function.update Φ n (c • Φ n), ?_⟩
  funext g
  show GodementSection _ (IteratedGodementSection C (Function.update Φ n (c • Φ n)) i μ n) (Function.update Φ n (c • Φ n) n) g = c * GodementSection _ (IteratedGodementSection C Φ i μ n) (Φ n) g
  rw [iteratedGodementSection_congr C i μ n (fun j hj => Function.update_of_ne hj.ne _ _), Function.update_self]
  simp only [GodementSection]
  simp_rw [show ∀ x, (c • Φ n) x = c * Φ n x from fun _ => rfl, mul_assoc c, integral_const_mul]
  ring
end ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.C
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem K_lower {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (hl : IsLowerTriangularGL₃ k) : ∃ z, k = dK z := by
  have e : (k⁻¹).val = k.valᴴ := Units.inv_eq_of_mul_eq_one_left (mem_unitaryMaximalCompact.1 hk)
  have h1 : (k⁻¹).val.BlockTriangular id := by
    rw [e]
    intro a b hab
    have : k.val b a = 0 := hl hab
    simp [Matrix.conjTranspose_apply, this]
  obtain ⟨z, hz⟩ := exists_eq_dK_of_blockTriangular (inv_mem hk) h1
  exact ⟨z⁻¹, by rw [map_inv, ← hz, inv_inv]⟩

theorem uz (w : unitary 𝕜) : ‖(w.1 : 𝕜)‖ = 1 := by
  have h := Unitary.coe_star_mul_self w
  rw [RCLike.star_def, RCLike.conj_mul] at h
  have h2 : ‖(w.1 : 𝕜)‖ ^ 2 = 1 := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

theorem ph1 {t : 𝕜} (h : t ≠ 0) : t / (‖t‖ : 𝕜) * (conj t / (‖t‖ : 𝕜)) = 1 := by
  have h1 : ((‖t‖ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
  rw [div_mul_div_comm, RCLike.mul_conj, sq, div_self (mul_ne_zero h1 h1)]

def RowPhaseNormalize (A : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  fun a b => conj (A a a) / (‖A a a‖ : 𝕜) * A a b

theorem Dn_open : IsOpen {A : Matrix (Fin n) (Fin n) 𝕜 | ∀ a, A a a ≠ 0} := by
  have : {A : Matrix (Fin n) (Fin n) 𝕜 | ∀ a, A a a ≠ 0} = ⋂ a, {A | A a a ≠ 0} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun a => isOpen_ne_fun (continuous_id.matrix_elem a a) continuous_const

theorem continuousOn_Qm : ContinuousOn (RowPhaseNormalize : Matrix (Fin n) (Fin n) 𝕜 → _) {A | ∀ a, A a a ≠ 0} := by
  refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
  have h1 : Continuous fun A : Matrix (Fin n) (Fin n) 𝕜 => A a a := continuous_id.matrix_elem a a
  have h2 : Continuous fun A : Matrix (Fin n) (Fin n) 𝕜 => A a b := continuous_id.matrix_elem a b
  have h3 : Continuous fun A : Matrix (Fin n) (Fin n) 𝕜 => ((‖A a a‖ : ℝ) : 𝕜) := RCLike.continuous_ofReal.comp h1.norm
  refine ContinuousOn.mul (ContinuousOn.div (RCLike.continuous_conj.comp h1).continuousOn h3.continuousOn fun A hA => ?_) h2.continuousOn
  exact RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hA a))

theorem isClosed_isLowerTriangularGL : IsClosed {b : G 𝕜 n | IsLowerTriangularGL₃ b} := by
  have : {b : G 𝕜 n | IsLowerTriangularGL₃ b} = ⋂ (a : Fin n) (c : Fin n) (_ : a < c), {b | b.val a c = 0} := by
    ext b
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h a c hac => h hac, fun h a c hac => h c a hac⟩
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun c => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem a c) continuous_const

theorem exists_unitary_diagonal_mul_of_lowerTriangular_mul {U : Set (G 𝕜 n)} (hU : U ∈ 𝓝 (1 : G 𝕜 n)) : ∃ Vb ∈ 𝓝 (1 : G 𝕜 n), ∀ k ∈ MaximalCompactGL 𝕜 n, ∀ b v, IsLowerTriangularGL₃ b → v ∈ Vb → k = b * v →
    ∃ z : Fin n → unitary 𝕜, (∀ a, ((z a).1 : 𝕜) = k.val a a / (‖k.val a a‖ : 𝕜)) ∧ ∃ u ∈ U, k = dK z * u := by
  set O1 : Set (Matrix (Fin n) (Fin n) 𝕜) := (fun g : G 𝕜 n => (g.val : Matrix (Fin n) (Fin n) 𝕜)) '' interior U
  have hO1 : IsOpen O1 := LocalHarmonicAnalysis.Lr.A.isOpenEmbedding_eG.isOpenMap _ isOpen_interior
  set O' : Set (Matrix (Fin n) (Fin n) 𝕜) := {A | ∀ a, A a a ≠ 0} ∩ RowPhaseNormalize ⁻¹' O1
  have hO' : IsOpen O' := continuousOn_Qm.isOpen_inter_preimage Dn_open hO1
  set Cs : Set (G 𝕜 n) := (MaximalCompactGL 𝕜 n : Set (G 𝕜 n)) ∩ ((fun g : G 𝕜 n => (g.val : Matrix (Fin n) (Fin n) 𝕜)) ⁻¹' O')ᶜ
  have hCs : IsCompact Cs := isCompact_unitaryMaximalCompact.inter_right (hO'.preimage Units.continuous_val).isClosed_compl
  have hS : IsOpen {p : G 𝕜 n × G 𝕜 n | ¬ IsLowerTriangularGL₃ (p.1 * p.2⁻¹)} :=
    (isClosed_isLowerTriangularGL.preimage (continuous_fst.mul continuous_snd.inv)).isOpen_compl
  have hsub : Cs ×ˢ ({1} : Set (G 𝕜 n)) ⊆ {p : G 𝕜 n × G 𝕜 n | ¬ IsLowerTriangularGL₃ (p.1 * p.2⁻¹)} := by
    rintro ⟨k, v⟩ ⟨hk, hv⟩ hl
    obtain rfl : v = 1 := hv
    simp only [inv_one, mul_one] at hl
    obtain ⟨z, rfl⟩ := K_lower hk.1 hl
    refine hk.2 ⟨fun a => ?_, ?_⟩
    · show (dK z).val a a ≠ 0
      show diagonal (fun a => ((z a).1 : 𝕜)) a a ≠ 0
      rw [diagonal_apply_eq]
      exact norm_ne_zero_iff.1 (by rw [uz]; exact one_ne_zero)
    · have : RowPhaseNormalize (dK z).val = 1 := by
        ext a b
        show conj (diagonal (fun a => ((z a).1 : 𝕜)) a a) / (‖diagonal (fun a => ((z a).1 : 𝕜)) a a‖ : 𝕜) *
          diagonal (fun a => ((z a).1 : 𝕜)) a b = (1 : Matrix (Fin n) (Fin n) 𝕜) a b
        rw [diagonal_apply_eq, uz]
        by_cases hab : a = b
        · subst hab
          rw [diagonal_apply_eq, one_apply_eq, RCLike.ofReal_one, div_one, RCLike.conj_mul, uz]; simp
        · rw [diagonal_apply_ne _ hab, one_apply_ne hab, mul_zero]
      show RowPhaseNormalize (dK z).val ∈ O1
      rw [this]
      exact ⟨1, mem_interior_iff_mem_nhds.2 hU, rfl⟩
  obtain ⟨A, B, -, hB, hA, h1, hAB⟩ := generalized_tube_lemma hCs isCompact_singleton hS hsub
  refine ⟨B, hB.mem_nhds (h1 rfl), fun k hk b v hb hv e => ?_⟩
  have hk' : k.val ∈ O' := by
    by_contra hc
    have : (k, v) ∈ {p : G 𝕜 n × G 𝕜 n | ¬ IsLowerTriangularGL₃ (p.1 * p.2⁻¹)} := hAB ⟨hA ⟨hk, hc⟩, hv⟩
    exact this (by simpa [e] using hb)
  obtain ⟨hd, u, hu, eu⟩ := hk'
  have hn : ∀ a, ‖k.val a a‖ ≠ 0 := fun a => norm_ne_zero_iff.2 (hd a)
  refine ⟨fun a => ⟨k.val a a / (‖k.val a a‖ : 𝕜), ?_⟩, fun a => rfl, u, interior_subset hu, Units.ext ?_⟩
  · refine Unitary.mem_iff_star_mul_self.2 ?_
    rw [RCLike.star_def, map_div₀, RCLike.conj_ofReal, mul_comm]
    exact ph1 (hd a)
  · ext a b
    have hq : u.val a b = conj (k.val a a) / (‖k.val a a‖ : 𝕜) * k.val a b := congrFun (congrFun eu a) b
    show k.val a b = (diagonal (fun a => k.val a a / (‖k.val a a‖ : 𝕜)) * u.val) a b
    rw [diagonal_mul, hq, ← mul_assoc, ph1 (hd a), one_mul]
end ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.C
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin n → 𝕜 → ℂ} {F f : G 𝕜 n → ℂ}

def wz (χ : Fin n → 𝕜 → ℂ) (k : G 𝕜 n) : ℂ := ∏ a, χ a (k.val a a / (‖k.val a a‖ : 𝕜))

def SpK (F : G 𝕜 n → ℂ) (U : Set (G 𝕜 n)) : Prop := ∀ k : MaximalCompactGL 𝕜 n, F k.1 ≠ 0 → ∃ z : Fin n → unitary 𝕜,
  (∀ a, ((z a).1 : 𝕜) = k.1.val a a / (‖k.1.val a a‖ : 𝕜)) ∧ ∃ u ∈ U, k.1 = dK z * u

theorem apply_dK_mul_of_lsec (h : IsLowerBorelSection χ f) (z : Fin n → unitary 𝕜) (g : G 𝕜 n) : f (dK z * g) = (∏ a, χ a (z a).1) * f g := by
  have hb : (dK z).val.transpose.BlockTriangular id := fun a b hab => by
    show diagonal (fun a => ((z a).1 : 𝕜)) b a = 0
    exact diagonal_apply_ne _ (ne_of_lt hab)
  rw [h.2 _ g hb]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  have e : (dK z).val a a = (z a).1 := diagonal_apply_eq _ a
  rw [e, ab_one _ (uz _), mul_one]

theorem w_norm (hun : ∀ a x, ‖x‖ = 1 → ‖χ a x‖ = 1) (z : Fin n → unitary 𝕜) : ‖∏ a, χ a (z a).1‖ = 1 := by
  rw [norm_prod]; exact Finset.prod_eq_one fun a _ => hun a _ (uz _)

theorem diagonalPhaseChar_eq_prod {y : G 𝕜 n} {z : Fin n → unitary 𝕜} (hz : ∀ a, ((z a).1 : 𝕜) = y.val a a / (‖y.val a a‖ : 𝕜)) :
    wz χ y = ∏ a, χ a (z a).1 := by
  simp only [wz, hz]

theorem measurable_wz (hm : ∀ a, Measurable (χ a)) : Measurable fun k : MaximalCompactGL 𝕜 n => wz χ k.1 := by
  refine Finset.measurable_prod _ fun a _ => (hm a).comp ?_
  have hk : Measurable fun k : MaximalCompactGL 𝕜 n => k.1.val a a :=
    ((Units.continuous_val.comp continuous_subtype_val).matrix_elem a a).measurable
  have h2 : Measurable fun x : 𝕜 => ((‖x‖ : ℝ) : 𝕜) := (RCLike.continuous_ofReal.comp continuous_norm).measurable
  exact hk.div (h2.comp hk)

theorem E_norm (hun : ∀ a x, ‖x‖ = 1 → ‖χ a x‖ = 1) {U : Set (G 𝕜 n)} (hs : SpK F U) (y : MaximalCompactGL 𝕜 n) :
    ‖F y.1 * (wz χ y.1)⁻¹‖ = ‖F y.1‖ := by
  by_cases h0 : F y.1 = 0
  · simp [h0]
  · obtain ⟨z, hz, u, hu, e⟩ := hs y h0
    rw [diagonalPhaseChar_eq_prod hz, norm_mul, norm_inv, w_norm hun, inv_one, mul_one]

theorem F_int (hF : IsLowerBorelSection χ F) : Integrable (fun y : MaximalCompactGL 𝕜 n => F y.1) (hm (MaximalCompactGL 𝕜 n)) := by
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  exact (hF.1.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem E_int (hF : IsLowerBorelSection χ F) (hun : ∀ a x, ‖x‖ = 1 → ‖χ a x‖ = 1) (hme : ∀ a, Measurable (χ a)) {U : Set (G 𝕜 n)} (hs : SpK F U) :
    Integrable (fun y : MaximalCompactGL 𝕜 n => F y.1 * (wz χ y.1)⁻¹) (hm (MaximalCompactGL 𝕜 n)) := by
  refine (F_int hF).norm.mono' ?_ (ae_of_all _ fun y => (E_norm hun hs y).le)
  exact (((hF.1.comp continuous_subtype_val).measurable).mul (measurable_wz hme).inv).aestronglyMeasurable

theorem key (hF : IsLowerBorelSection χ F) (hf : IsLowerBorelSection χ f) (hun : ∀ a x, ‖x‖ = 1 → ‖χ a x‖ = 1) {U : Set (G 𝕜 n)} {δ : ℝ} (hs : SpK F U)
    (hd : ∀ u ∈ U, ∀ k : MaximalCompactGL 𝕜 n, ‖f (u⁻¹ * k) - f k‖ ≤ δ) (hδ : 0 ≤ δ) (k y : MaximalCompactGL 𝕜 n) :
    ‖f (y⁻¹ * k).1 * F y.1 - F y.1 * (wz χ y.1)⁻¹ * f k.1‖ ≤ δ * ‖F y.1‖ := by
  by_cases h0 : F y.1 = 0
  · simp [h0]
  obtain ⟨z, hz, u, hu, e⟩ := hs y h0
  have hw : (∏ a, χ a (z a).1) ≠ 0 := norm_ne_zero_iff.1 (by rw [w_norm hun]; exact one_ne_zero)
  set Dk : MaximalCompactGL 𝕜 n := ⟨dK z, dK_mem_KU z⟩
  have h1 : f k.1 = (∏ a, χ a (z a).1) * f (Dk⁻¹ * k).1 := by
    rw [← apply_dK_mul_of_lsec hf z]
    congr 1
    show k.1 = Dk.1 * (Dk.1⁻¹ * k.1)
    group
  have h2 : (y⁻¹ * k).1 = u⁻¹ * (Dk⁻¹ * k).1 := by
    show y.1⁻¹ * k.1 = u⁻¹ * (Dk.1⁻¹ * k.1)
    rw [e, _root_.mul_inv_rev, mul_assoc]
  have h3 : f (y⁻¹ * k).1 * F y.1 - F y.1 * (wz χ y.1)⁻¹ * f k.1 = (f (u⁻¹ * (Dk⁻¹ * k).1) - f (Dk⁻¹ * k).1) * F y.1 := by
    rw [diagonalPhaseChar_eq_prod hz, h2, h1]
    field_simp
  rw [h3, norm_mul]
  exact mul_le_mul_of_nonneg_right (hd u hu _) (norm_nonneg _)

theorem conv (hF : IsLowerBorelSection χ F) (hf : IsLowerBorelSection χ f) (hun : ∀ a x, ‖x‖ = 1 → ‖χ a x‖ = 1) (hme : ∀ a, Measurable (χ a)) {U : Set (G 𝕜 n)} {δ : ℝ}
    (hs : SpK F U) (hd : ∀ u ∈ U, ∀ k : MaximalCompactGL 𝕜 n, ‖f (u⁻¹ * k) - f k‖ ≤ δ) (hδ : 0 ≤ δ) (k : MaximalCompactGL 𝕜 n) :
    ‖(∫ k₀ : MaximalCompactGL 𝕜 n, f k₀ * F (k * k₀.1⁻¹) ∂hm _) - (∫ y : MaximalCompactGL 𝕜 n, F y.1 * (wz χ y.1)⁻¹ ∂hm _) * f k‖ ≤
      δ * ∫ y : MaximalCompactGL 𝕜 n, ‖F y.1‖ ∂hm _ := by
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  set φ : MaximalCompactGL 𝕜 n → ℂ := fun y => f (y⁻¹ * k).1 * F y.1 with hφ
  have e1 : (∫ k₀ : MaximalCompactGL 𝕜 n, f k₀ * F (k * k₀.1⁻¹) ∂hm _) = ∫ y, φ y ∂hm _ := by
    have e2 : (fun k₀ : MaximalCompactGL 𝕜 n => f k₀ * F (k * k₀.1⁻¹)) = fun k₀ => (fun y => φ (k * y)) k₀⁻¹ := by
      funext k₀
      simp [hφ]
    rw [e2, integral_inv_eq_self (fun y => φ (k * y)), integral_mul_left_eq_self φ k]
  have hc : Continuous φ := (hf.1.comp (continuous_subtype_val.comp (continuous_inv.mul continuous_const))).mul
    (hF.1.comp continuous_subtype_val)
  have hi : Integrable φ (hm (MaximalCompactGL 𝕜 n)) := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE := (E_int hF hun hme hs).mul_const (f k)
  rw [e1, ← integral_mul_const, ← integral_sub hi hE, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((F_int hF).norm.const_mul δ) (ae_of_all _ (key hF hf hun hs hd hδ k))
end ArchimedeanWhittakerTheory.GodementSections.GodementApproximateIdentity
end
end
section
open Matrix MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.C GodementApproximateIdentity

theorem apI (hJ : GodementEqJacquetIntegral) : ApI := by
  intro 𝕜 _ C i μ n hs
  refine ⟨2, fun U hU => ?_⟩
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  obtain ⟨Vc, hVc, H⟩ := inductive_statement_all_ranks hJ C i μ n hs (1 / 2) (by norm_num)
  obtain ⟨Vb, hVb, hK⟩ := exists_unitary_diagonal_mul_of_lowerTriangular_mul (inter_mem hU hVc)
  obtain ⟨Φ, h1, h2, h3⟩ := H Vb hVb
  have hL := (hJ 𝕜 C true Φ i μ n hs).1
  generalize hFd : IteratedGodementSection C Φ i μ n = F at h1 h2 h3 hL
  have hun : ∀ (a : Fin n) x, ‖x‖ = 1 → ‖C.ch (i a) (μ a) x‖ = 1 := fun a x hx => (C.qc _ _).un x hx
  have hme : ∀ a : Fin n, Measurable (C.ch (i a) (μ a)) := fun a => C.ms _ _
  have hs' : SpK F (U ∩ Vc) := fun k hk => by
    obtain ⟨b, v, hb, hv, e⟩ := h1 _ hk
    exact hK k k.2 b v hb hv e
  have hE := E_int hL hun hme hs'
  have hcn : ∀ y : MaximalCompactGL 𝕜 n, IsInPositiveCone (1 / 2) (F y.1 * (wz (fun a : Fin n => C.ch (i a) (μ a)) y.1)⁻¹) := fun y => by
    by_cases h0 : F y.1 = 0
    · rw [h0, zero_mul]; exact isInPositiveCone_zero
    · obtain ⟨z, hz, u, hu, e⟩ := hs' y h0
      have hw : (∏ a : Fin n, C.ch (i a) (μ a) (z a).1) ≠ 0 := norm_ne_zero_iff.1 (by rw [w_norm hun]; exact one_ne_zero)
      rw [diagonalPhaseChar_eq_prod hz, e, apply_dK_mul_of_lsec hL, mul_comm (∏ a : Fin n, C.ch (i a) (μ a) (z a).1), mul_assoc, mul_inv_cancel₀ hw, mul_one]
      exact h2 u hu.2
  set c : ℂ := ∫ y : MaximalCompactGL 𝕜 n, F y.1 * (wz (fun a : Fin n => C.ch (i a) (μ a)) y.1)⁻¹ ∂hm _ with hc
  have hlo : (∫ y : MaximalCompactGL 𝕜 n, ‖F y.1‖ ∂hm _) ≤ 2 * ‖c‖ := by
    have := int_lo (by norm_num) hcn hE
    simpa only [E_norm hun hs'] using this
  have hpos : 0 < ∫ y : MaximalCompactGL 𝕜 n, ‖F y.1‖ ∂hm _ :=
    (hL.1.comp continuous_subtype_val).norm.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun _ => norm_nonneg _) (x := 1) (norm_ne_zero_iff.2 h3)
  have hc0 : 0 < ‖c‖ := by linarith
  have hc1 : c ≠ 0 := norm_pos_iff.1 hc0
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : Tw 𝕜, IteratedGodementSection C Φ' i μ n = fun g => c⁻¹ * F g := by
    cases n with
    | zero =>
      refine ⟨Φ, ?_⟩
      have e1 : F = fun _ => 1 := by rw [← hFd]; rfl
      have e2 : c = 1 := by simp [hc, e1, wz]
      rw [hFd, e1, e2]; simp
    | succ m =>
      rw [← hFd]
      exact exists_iteratedGodementSection_eq_const_mul C Φ i μ m c⁻¹
  have hb : ‖c‖⁻¹ * (∫ y : MaximalCompactGL 𝕜 n, ‖F y.1‖ ∂hm _) ≤ 2 := by
    rw [inv_mul_le_iff₀ hc0]; linarith
  refine ⟨Φ', ?_, fun f δ hf hd k => ?_⟩
  · simp only [hΦ', norm_mul, norm_inv]
    rw [integral_const_mul]
    exact hb
  · have hδ : 0 ≤ δ := (norm_nonneg _).trans (hd 1 (mem_of_mem_nhds hU) k)
    have h4 := conv hL hf hun hme hs' (fun u hu => hd u hu.1) hδ k
    have e3 : (∫ k₀ : MaximalCompactGL 𝕜 n, f k₀ * IteratedGodementSection C Φ' i μ n (k * k₀.1⁻¹) ∂hm _) - f k =
        c⁻¹ * ((∫ k₀ : MaximalCompactGL 𝕜 n, f k₀ * F (k * k₀.1⁻¹) ∂hm _) - c * f k) := by
      simp only [hΦ']
      simp_rw [mul_left_comm _ c⁻¹]
      rw [integral_const_mul, mul_sub, ← mul_assoc c⁻¹, inv_mul_cancel₀ hc1, one_mul]
    rw [e3, norm_mul, norm_inv]
    calc ‖c‖⁻¹ * _ ≤ ‖c‖⁻¹ * (δ * ∫ y : MaximalCompactGL 𝕜 n, ‖F y.1‖ ∂hm _) := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hc0.le)
      _ = δ * (‖c‖⁻¹ * ∫ y : MaximalCompactGL 𝕜 n, ‖F y.1‖ ∂hm _) := by ring
      _ ≤ δ * 2 := mul_le_mul_of_nonneg_left hb hδ
      _ = 2 * δ := by ring
end ArchimedeanWhittakerTheory.GodementSections
end
end
section
open Matrix MeasureTheory Finset Complex BaseChangeAndInduction.Pc
open scoped Real FourierTransform
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections
namespace GindikinKarpelevichCone
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜]

theorem fourier_fin_one_eq_integral (φ : (Fin 1 → 𝕜) → ℂ) (x : 𝕜) :
    ft true φ (fun _ => x) = (dk 𝕜 : ℂ) * ∫ z : 𝕜, φ (fun _ => z) * ps true (z * x) := by
  unfold ft
  rw [Fintype.card_fin, pow_one]
  congr 1
  have := (MeasureTheory.volume_preserving_funUnique (Fin 1) 𝕜).symm.integral_comp'
    (g := fun u : Fin 1 → 𝕜 => φ u * ps true (u ⬝ᵥ (fun _ => x)))
  convert this.symm using 1
  · congr!
  refine integral_congr_ae (.of_forall fun z => ?_)
  have e : (MeasurableEquiv.funUnique (Fin 1) 𝕜).symm z = fun _ => z := rfl
  simp [e, dotProduct]
def sl1 (φ : SchwartzMap (Fin 1 → 𝕜) ℂ) : SchwartzMap 𝕜 ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.funUnique (Fin 1) ℝ 𝕜).symm φ
theorem sl1_ap (φ : SchwartzMap (Fin 1 → 𝕜) ℂ) (z : 𝕜) : sl1 φ z = φ (fun _ => z) := rfl
theorem dkR : dk ℝ = 1 := by simp [dk]
theorem dkC : dk ℂ = 2 := by simp [dk]
theorem ps_R (y : ℝ) : ps true y = psiR y := by
  simp [ps, psiR]
theorem ps_C (y : ℂ) : ps true y = BaseChangeAndInduction.Pc.psi y := by
  simp [ps, BaseChangeAndInduction.Pc.psi]
theorem tcr_schwartz (f : SchwartzMap ℝ ℂ) : TCR f := by
  obtain ⟨B, hB⟩ := sn_ex 2 f
  refine ⟨f.continuous.measurable, 2 ^ 2 * B, fun z => ?_⟩
  have a := hB.ap (k := 2) (n := 0) le_rfl (by omega) z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at a
  linarith
theorem realFourier_eq_fourier_neg (f : SchwartzMap ℝ ℂ) (y : ℝ) : FTR f y = (𝓕 f) (-y) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun z => ?_)
  have : inner ℝ z (-y) = -(z * y) := by simp [mul_comm]
  simp only [this, psiR, smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast; ring
theorem tcr_FTR_schwartz (f : SchwartzMap ℝ ℂ) : TCR (FTR f) := by
  obtain ⟨hm, C, hC⟩ := tcr_schwartz (𝓕 f)
  have e : FTR f = fun y => (𝓕 f) (-y) := funext (realFourier_eq_fourier_neg f)
  rw [e]
  exact ⟨hm.comp measurable_neg, C, fun z => by simpa using hC (-z)⟩
theorem realChar_add (i j : ℕ) (u v : ℂ) {x : ℝ} (hx : x ≠ 0) : chR (i + j) (u + v) x = chR i u x * chR j v x := by
  have : ((|x| : ℝ) : ℂ) ≠ 0 := by simpa using hx
  simp only [chR]
  rw [pow_add, cpow_add _ _ this]; ring
theorem realChar_inv₂ (e : ℕ) (s : ℂ) {x : ℝ} (hx : x ≠ 0) : (chR e s x)⁻¹ = chR e (-s) x := by
  have h := realChar_add e e s (-s) hx
  have o : chR (e + e) (s + -s) x = 1 := by simp [chR, sgn2 hx e]
  rw [o] at h
  exact inv_eq_of_mul_eq_one_right h.symm
theorem complexChar_inv₂ (l : ℤ) (s : ℂ) {x : ℂ} (hx : x ≠ 0) : (chC l s x)⁻¹ = chC (-l) (-s) x := by
  have h := AutomorphicRepresentationsGL.Loc.chC_mul l s (-l) (-s) hx
  have o : chC (l + -l) (s + -s) x = 1 := by simp [chC]
  rw [o] at h
  exact inv_eq_of_mul_eq_one_right h
theorem tate_R (e : ℕ) (s : ℂ) (φ : SchwartzMap (Fin 1 → ℝ) ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    ∫ x : ℝ, ft true φ (fun _ => x) * (chR e s x)⁻¹ = BaseChangeAndInduction.gR e 0 s * ∫ x : ℝ, φ (fun _ => x) * chR e (s - 1) x := by
  have T := BaseChangeAndInduction.tateLocR (tcr_schwartz (sl1 φ)) (tcr_FTR_schwartz (sl1 φ)) e h0 h1
  simp only [TTR] at T
  have a : ∫ x : ℝ, ft true φ (fun _ => x) * (chR e s x)⁻¹ = ∫ x, FTR (sl1 φ) x * chR e (1 - s - 1) x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne0R] with x hx
    rw [fourier_fin_one_eq_integral, dkR, realChar_inv₂ e s hx, show 1 - s - 1 = -s by ring]
    simp [FTR, ps_R, sl1_ap]
  rw [a, T]; rfl
theorem tate_C (l : ℤ) (s : ℂ) (φ : SchwartzMap (Fin 1 → ℂ) ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    ∫ x : ℂ, ft true φ (fun _ => x) * (chC l s x)⁻¹ = BaseChangeAndInduction.gC l 0 s * ∫ x : ℂ, φ (fun _ => x) * chC l (s - 1) x := by
  have T := BaseChangeAndInduction.tateLocC (TC_of_schwartz (sl1 φ)) (TC_fourier_of_schwartz (sl1 φ)) l h0 h1
  simp only [BaseChangeAndInduction.Pc.TT] at T
  have a : ∫ x : ℂ, ft true φ (fun _ => x) * (chC l s x)⁻¹ = 2 * ∫ x, FT (sl1 φ) x * chC (-l) (1 - s - 1) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne0] with x hx
    rw [fourier_fin_one_eq_integral, dkC, complexChar_inv₂ l s hx, show 1 - s - 1 = -s by ring]
    simp [FT, ps_C, sl1_ap]
    ring
  rw [a, T, ← mul_assoc]
  congr 1
  ring
theorem differentiable_inv_gammaReal (e : ℕ) : Differentiable ℂ (RankinSelbergTheory.iR e) :=
  differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)
theorem differentiable_inv_gammaComplex (l : ℤ) : Differentiable ℂ (RankinSelbergTheory.iC l) :=
  differentiable_Gammaℂ_inv.comp (differentiable_id.add_const _)
theorem inv_gammaReal_ne_zero (e : ℕ) {s : ℂ} (h : 0 < s.re) : RankinSelbergTheory.iR e s ≠ 0 :=
  inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (by simp; positivity))
theorem differentiableOn_realGammaFactor_strip (e : ℕ) : DifferentiableOn ℂ (BaseChangeAndInduction.gR e 0) {s | 0 < s.re ∧ s.re < 1} := fun s hs => by
  have h1 : Differentiable ℂ fun s : ℂ => RankinSelbergTheory.iR e (s + 0) := (differentiable_inv_gammaReal e).comp (by fun_prop)
  have h2 : Differentiable ℂ fun s : ℂ => RankinSelbergTheory.iR e (1 - s - 0) := (differentiable_inv_gammaReal e).comp (by fun_prop)
  exact ((h1.const_mul _).differentiableAt.div h2.differentiableAt
    (inv_gammaReal_ne_zero e (by have := hs.2; simp; linarith))).differentiableWithinAt
theorem differentiableOn_complexGammaFactor_strip (l : ℤ) : DifferentiableOn ℂ (BaseChangeAndInduction.gC l 0) {s | 0 < s.re ∧ s.re < 1} := fun s hs => by
  have h1 : Differentiable ℂ fun s : ℂ => RankinSelbergTheory.iC l (s + 0) := (differentiable_inv_gammaComplex l).comp (by fun_prop)
  have h2 : Differentiable ℂ fun s : ℂ => RankinSelbergTheory.iC l (1 - s - 0) := (differentiable_inv_gammaComplex l).comp (by fun_prop)
  exact ((h1.const_mul _).differentiableAt.div h2.differentiableAt
    (iC_ne l (by have := hs.2; simp; linarith))).differentiableWithinAt
def cfR : CF ℝ where
  I := ℕ
  ch := chR
  gam := fun i => BaseChangeAndInduction.gR i 0
  qc := LocalHarmonicAnalysis.Lr.C.qcR
  add i j u v x hx := realChar_add i j u v hx
  sh i u x hx := by
    have : ((|x| : ℝ) : ℂ) ≠ 0 := by simpa using hx
    simp [chR, ab]
  nm i x hx := by rw [chR_norm i 0 hx]; simp
  ms := measurable_chR
  hol := differentiableOn_realGammaFactor_strip
  tate i s φ h0 h1 := tate_R i s φ h0 h1
def cfC : CF ℂ where
  I := ℤ
  ch := chC
  gam := fun i => BaseChangeAndInduction.gC i 0
  qc := LocalHarmonicAnalysis.Lr.C.qcC
  add i j u v x hx := (AutomorphicRepresentationsGL.Loc.chC_mul i u j v hx).symm
  sh i u x hx := by
    have p := norm_pos_iff.2 hx
    simp [chC, ab, dkC]
  nm i x hx := by
    have p := norm_pos_iff.2 hx
    simp [chC, norm_zpow, p.ne']
  ms := LocalHarmonicAnalysis.Lr.Z.measurable_chC₂
  hol := differentiableOn_complexGammaFactor_strip
  tate i s φ h0 h1 := tate_C i s φ h0 h1
end GindikinKarpelevichCone
theorem exC : ExistsCharacterFamilies := ⟨⟨GindikinKarpelevichCone.cfR, AddEquiv.refl ℕ, fun _ _ _ => rfl, fun _ _ => rfl⟩, GindikinKarpelevichCone.cfC, AddEquiv.refl ℤ, fun _ _ _ => rfl, fun _ _ => rfl⟩
end ArchimedeanWhittakerTheory.GodementSections
end
end
