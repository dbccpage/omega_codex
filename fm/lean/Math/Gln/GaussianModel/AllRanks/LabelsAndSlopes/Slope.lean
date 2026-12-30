import Gln.GaussianModel.AllRanks.Chart.Weights
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Constant
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.DualLattices
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.ConcaveTimes
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Smooth

namespace Grand.Chart
open Matrix Set Tube Limit Label RCLike
variable {n : ℕ} [HasField n] {P 𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {N : Window} {k : ℤ}

section
variable [Places n P] (U : Chart n N)

abbrev Supports (D : P → 𝕜) : Prop := Supported (fun p => U.time (chain p)) D

structure IsLabel (w : P → 𝕜) : Prop where
  supports : U.Supports fun p => w p * U.time (chain p)
  lip : ∃ C, ∀ p ∈ placesNotOverInfinity P U, ‖w p‖ ≤ C ∧ ∀ q ∈ placesNotOverInfinity P U, ‖w p - w q‖ ≤ C * dist (cols U (chain p)) (cols U (chain q))

def IsTrivial (v : P → 𝕜) : Prop := (TrivialOn U fun p => re (v p)) ∧ TrivialOn U fun p => im (v p)

variable (P) in
theorem supports_time : U.Supports fun p : P => U.time (chain p) := .self (U.tame_time P) fun _ => U.time_nonneg _

variable {U} {D w w' u v : P → 𝕜}

theorem isSharp_of_ne (h : U.Supports D) {p : P} (ne : D p ≠ 0) (s : z p = 0) : U.IsSharp (chain p) := ⟨U.mem_patch (mt h.eq_zero ne), s⟩

theorem IsLabel.mul (hw : U.IsLabel w) (h : U.Supports D) : U.Supports fun p => w p * D p := h.label (U.tame_time P) (fun _ => U.time_nonneg _) hw.supports

theorem IsLabel.map {𝕜' : Type} [RCLike 𝕜'] (h : U.IsLabel w) (l : 𝕜 →ₗ[ℝ] 𝕜') (b : ∀ x, ‖l x‖ ≤ ‖x‖) : U.IsLabel fun p => l (w p) :=
  ⟨(h.supports.of_le (h.supports.tame.map l) fun _ => b _).congr fun p => by
      rw [mul_comm, ← real_smul_eq_coe_mul, map_smul, real_smul_eq_coe_mul, mul_comm],
    h.lip.imp fun _ h p hp => ⟨(b _).trans (h p hp).1, fun q hq => map_sub l .. ▸ (b _).trans ((h p hp).2 q hq)⟩⟩

theorem IsLabel.re (h : U.IsLabel w) : U.IsLabel fun p => re (w p) := h.map reLm abs_re_le_norm

theorem IsLabel.im (h : U.IsLabel w) : U.IsLabel fun p => im (w p) := h.map imLm abs_im_le_norm

theorem IsLabel.ofReal {w : P → ℝ} (h : U.IsLabel w) : U.IsLabel fun p => (w p : 𝕜) := h.map ofRealLI.toLinearMap (by simp)

theorem IsLabel.prod (h : U.IsLabel w) (h' : U.IsLabel w') : U.IsLabel fun p => w p * w' p := by
  obtain ⟨B, b⟩ := h.lip
  obtain ⟨C, c⟩ := h'.lip
  refine ⟨(h.mul h'.supports).congr fun _ => (mul_assoc ..).symm, 2 * (B * C), fun p hp => ⟨?_, fun q hq => ?_⟩⟩
  · linarith [norm_mul_le_of_le (b p hp).1 (c p hp).1, norm_nonneg (w p * w' p)]
  rw [show w p * w' p - w q * w' q = w p * (w' p - w' q) + (w p - w q) * w' q by ring]
  exact (norm_add_le_of_le (norm_mul_le_of_le (b p hp).1 ((c p hp).2 q hq)) (norm_mul_le_of_le ((b p hp).2 q hq) (c q hq).1)).trans_eq (by ring)

def gLinear : Coord n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := ⟨⟨Coord.g, Coord.g_add⟩, Coord.g_smul⟩

theorem convex_box (b : Box n) : Convex ℝ {x | x ∈ b} := fun x hx y hy s t p q e =>
  ⟨⟨(hx.1.q.smul p).add (hy.1.q.smul q), (hx.1.q'.smul p).add (hy.1.q'.smul q)⟩,
    mem_closedBall_iff_norm.1 (convex_closedBall _ _ (mem_closedBall_iff_norm.2 hx.2) (mem_closedBall_iff_norm.2 hy.2) p q e)⟩

theorem IsBounded.label {ι : Type} {R M : ι → ℝ} {N : ι → Window} {U : ∀ i, Chart n (N i)} (hU : IsBounded R U) (l : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] X)
    {w : ι → X → 𝕜} {D : ι → P → 𝕜} (d : ∀ i, ∀ x ∈ (U i).box, ContDiffAt ℝ 2 (w i) (l x.g)) (hM : Bounded R M)
    (b : ∀ i, ∀ x ∈ (U i).box, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (w i) (l x.g)‖ ≤ M i) (hD : BoundedSupported R (fun i p => (U i).time (chain p)) D) :
    BoundedSupported R (fun i p => (U i).time (chain p)) fun i p => w i (l ((U i).g (chain p))) * D i p := by
  have pos (i) (p : P) := (U i).time_nonneg (chain p)
  refine hD.label (hU.tame_time P) pos <| boundedSupported_smooth (s := fun i => (l ∘ₗ gLinear) '' {x | x ∈ (U i).box}) (hU.tame_time P) pos (fun f => ?_) ?_
    (fun i => (convex_box _).linear_image _) (fun i p => ((U i).exists_g (chain p)).imp fun _ h => ⟨h.1, congrArg l h.2.symm⟩)
    (fun i => forall_mem_image.2 (d i)) hM fun i => forall_mem_image.2 (b i)
  · have t (a b) := hU.tame_E P ((temperate_g a b).smoothOn hU.height)
    refine (BoundedTame.sum (s := .univ) fun a _ => .sum (s := .univ) fun b _ => (t a b).mul (.const (f (l (single a b 1))))).congr fun i p => ?_
    conv_rhs => rw [matrix_eq_sum_single ((U i).g _)]
    simp only [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [(U i).E_comp_g (· a b), show single a b ((U i).g (chain p) a b) = (U i).g (chain p) a b • single a b 1 by simp]
    simp only [map_smul, smul_eq_mul]; ring
  · refine (((Bounded.const ‖(l ∘ₗ gLinear).toContinuousLinearMap‖).mul ((Bounded.const 3).mul hU.height)).comp Prod.fst).of_le fun k => ?_
    obtain ⟨x, m, e⟩ := (U k.1).exists_g (chain k.2)
    rw [e]; exact (l ∘ₗ gLinear).toContinuousLinearMap.le_opNorm_of_le (Box.norm_le _ m.2)

variable (U) in
theorem isLabel (l : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] X) {w : X → 𝕜} (d : ∀ x ∈ U.box, ContDiffAt ℝ 2 w (l x.g)) : U.IsLabel fun p : P => w (l (U.g (chain p))) := by
  have cont := (l ∘ₗ gLinear).continuous_of_finiteDimensional
  choose B hB using fun j : Fin 3 => U.box.isCompact.exists_bound_of_continuousOn (f := fun x => iteratedFDeriv ℝ j w (l x.g)) fun x hx =>
    (((d x hx).continuousAt_iteratedFDeriv (mod_cast j.is_le)).comp (f := l ∘ₗ gLinear) cont.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := Finite.exists_le B
  have b (x) (hx : x ∈ U.box) (j) (hj : j ≤ 2) : ‖iteratedFDeriv ℝ j w (l x.g)‖ ≤ M := (hB ⟨j, by omega⟩ x hx).trans (hM _)
  have time : U.Supports fun p : P => (U.time (chain p) : 𝕜) := (U.supports_time P).of_le ((U.tame_time P).map (ofRealLI (K := 𝕜)).toLinearMap) (by simp)
  refine ⟨((U.isBounded (R := fun _ : Unit => 0)).label l (fun _ => d) (.const M) (fun _ => b) time.bounded).supported (), ?_⟩
  let T : (Fin n → Euc (Fin n)) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := ⟨⟨fun e => Matrix.of fun i j => e j i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let L := (l.comp ((N.den : ℝ) • T)).toContinuousLinearMap
  have e (c) : l (U.g c) = L (cols U c) := congrArg l (Matrix.ext fun _ _ => (mul_inv_cancel_left₀ (den_pos N).ne' _).symm)
  have m (c) : l (U.g c) ∈ (l ∘ₗ gLinear) '' {x | x ∈ U.box} := (U.exists_g c).imp fun _ h => ⟨h.1, congrArg l h.2.symm⟩
  have pos := (norm_nonneg _).trans (b _ U.box.center_mem 2 le_rfl)
  refine ⟨max M (M * ‖L‖), fun p _ => ⟨le_max_of_le_left ?_, fun q _ => le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩⟩
  · obtain ⟨x, hx, e⟩ := U.exists_g (chain p)
    simpa [e] using b x hx 0 (by norm_num)
  refine (((convex_box U.box).linear_image (l ∘ₗ gLinear)).norm_image_sub_le_of_norm_fderiv_le (C := M) (forall_mem_image.2 fun x hx => (d x hx).differentiableAt two_ne_zero)
    (forall_mem_image.2 fun x hx => (norm_iteratedFDeriv_one _).ge.trans (b x hx 1 one_le_two)) (m _) (m _)).trans ?_
  rw [e, e, ← map_sub, mul_assoc, dist_eq_norm]; gcongr; exact L.le_opNorm _

noncomputable def sharpLinear : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Coord n := ⟨⟨(.mk · 0 0), fun _ _ => by ext1 <;> simp⟩, fun _ _ => by ext1 <;> simp⟩

@[simp] theorem sharpLinear_apply (g : Matrix (Fin n) (Fin n) ℝ) : sharpLinear g = .mk g 0 0 := rfl

variable (U) in
theorem isLabel_g {w : Matrix (Fin n) (Fin n) ℝ → 𝕜} (d : ∀ x ∈ U.box, ContDiffAt ℝ 2 (fun x : Coord n => w x.g) x) :
    U.IsLabel fun p : P => w (U.g (chain p)) := by
  simpa using U.isLabel (P := P) sharpLinear (w := fun x => w x.g) fun x hx => by
    simpa [Function.comp_def] using ContDiffAt.comp (g := fun x : Coord n => w x.g) (f := (· + (x - .mk x.g 0 0))) (.mk x.g 0 0)
      (by simpa using d x hx) (contDiffAt_id.add contDiffAt_const)

variable (U) in
theorem isLabel_point {F : Coord n → 𝕜} (d : ContDiff ℝ 2 F) : U.IsLabel fun p : P => F (U.point (chain p)) := U.isLabel sharpLinear fun _ _ => d.contDiffAt

@[simp] theorem isTrivial_ofReal {v : P → ℝ} : U.IsTrivial (fun p => (v p : 𝕜)) ↔ TrivialOn U v := by
  simpa [IsTrivial] using fun _ => Trivial.of_zero fun _ _ => rfl

theorem isTrivial_real {v : P → ℝ} : U.IsTrivial v ↔ TrivialOn U v := isTrivial_ofReal

namespace IsTrivial

protected theorem congr (h : U.IsTrivial u) (e : ∀ p, U.IsSharp (chain p) → u p = v p) : U.IsTrivial v :=
  ⟨h.1.congr fun p hp => by rw [e p hp], h.2.congr fun p hp => by rw [e p hp]⟩

theorem of_zero (e : ∀ p, U.IsSharp (chain p) → v p = 0) : U.IsTrivial v := ⟨.of_zero fun p hp => by simp [e p hp], .of_zero fun p hp => by simp [e p hp]⟩

protected theorem add (h : U.IsTrivial u) (h' : U.IsTrivial v) : U.IsTrivial fun p => u p + v p := by
  simpa only [IsTrivial, map_add] using And.intro (h.1.add h'.1) (h.2.add h'.2)

protected theorem mul (h : U.IsTrivial v) (c : 𝕜) : U.IsTrivial fun p => c * v p := by
  simpa only [IsTrivial, mul_re, mul_im] using And.intro ((h.1.mul (.const (re c))).sub (h.2.mul (.const (im c)))) ((h.2.mul (.const (re c))).add (h.1.mul (.const (im c))))

protected theorem sub (h : U.IsTrivial u) (h' : U.IsTrivial v) : U.IsTrivial fun p => u p - v p := (h.add (h'.mul (-1))).congr fun _ _ => by ring

end IsTrivial

theorem isTrivial_half (A : U.Adapted k) (a : ℝ) {φ : Test (Fin n) ℝ} (f : N.Fits φ) :
    U.IsTrivial fun p : P => (half (exactCut N k a) φ (chain p) - (U.ball (chain p)).mass φ * U.cutTime k (chain p) : 𝕜) :=
  (isTrivial_ofReal.2 (trivialOn_half U A a f)).congr fun _ _ => by push_cast; rfl

theorem isTrivial_hodge' {M : ℕ} [NeZero M] {U : Chart n (.sym M)} (A : U.Adapted k) (φ) :
    U.IsTrivial fun p : P => (hodge' (.sym M) k φ (chain p) + φ 0 * (U.ball (chain p)).density * U.cutTime k (chain p) : 𝕜) := by
  obtain ⟨β, l, b⟩ := exists_narrow U
  refine (isTrivial_ofReal.2 (((Trivial.of_unit (G_mem_units (Test.mirror β))).sub (trivialOn_half U A 0 (fits_mirror l))).mul (.const (φ 0)))).congr fun p hp => ?_
  rw [(b _ hp).hodge'_eq hp A, ((b _ hp).spec hp).1]; push_cast; ring

end

variable [Setting n P] {U : Chart n N} {D w u x : P → 𝕜} {c : Class P} {Z : Set P}

theorem _root_.Grand.Label.livesOn_fibreWeight_ne_zero {d : ℕ} (h : 1 < d) : LivesOn (cls (z : P → ℝ)) {p | (chain p).zp d ≠ 0} := by
  have := (livesOn_cls fun p : P => (chain p).zp d).smul (Real.log d : ℂ)⁻¹
  rwa [class_fibreWeight (by omega), inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (Real.log_pos (mod_cast h)).ne')] at this

theorem _root_.Grand.Label.livesOn_z : LivesOn (cls (z : P → ℝ)) {p | z p = 0} :=
  (livesOn_fibreWeight_ne_zero one_lt_two).mono fun p => (mul_eq_zero.1 ((chain p).z_mul_fibreWeight 2)).resolve_right

theorem _root_.Grand.Label.livesOn_z' : LivesOn (cls (z' : P → ℝ)) {p | z' p = 0} := by
  have := (livesOn_cls fun p : P => (chain p).mirror.zp 2).smul (Real.log (2 : ℕ) : ℂ)⁻¹
  rw [cls_zp' two_ne_zero, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))] at this
  exact this.mono fun p => (mul_eq_zero.1 ((chain p).mirror.z_mul_fibreWeight 2)).resolve_right

private theorem of_real (hD : U.Supports D) (hw : U.IsLabel w) (tu : Tame u) (tx : Tame x)
    (h : ∀ (D' : P → ℝ) (w' u' : Fin 3 → P → ℝ), U.Supports D' → (∀ p, D p = 0 → D' p = 0) → (∀ i, U.IsLabel (w' i)) → (∀ i, Tame (u' i)) →
      (∀ i p, u p = 0 → x p = 0 → u' i p = 0) → ((∀ p, re (u p - w p * x p) = ∑ i, w' i p * u' i p) ∨ ∀ p, im (u p - w p * x p) = ∑ i, w' i p * u' i p) →
      ∑ i, c * cls (u' i) * cls (fun p => w' i p * D' p) = 0) : c * cls D * cls u = c * cls (fun p => w p * D p) * cls x := by
  let w' : Fin 3 → P → ℝ := ![fun _ => 1, fun p => re (w p), fun p => im (w p)]
  have l (i) : U.IsLabel (w' i) := by fin_cases i; exacts [U.isLabel_point (contDiff_const (c := (1 : ℝ))), hw.re, hw.im]
  have a (D' s e) := h D' w' ![fun p => re (u p), fun p => -re (x p), fun p => im (x p)] s e l
    (fun i => by fin_cases i; exacts [tu.map reLm, (tx.map reLm).neg, tx.map imLm]) (fun i p a b => by fin_cases i <;> simp [a, b])
    (.inl fun p => by simp [Fin.sum_univ_three, w']; ring)
  have b (D' s e) := h D' w' ![fun p => im (u p), fun p => -im (x p), fun p => -re (x p)] s e l
    (fun i => by fin_cases i; exacts [tu.map imLm, (tx.map imLm).neg, (tx.map reLm).neg]) (fun i p a b => by fin_cases i <;> simp [a, b])
    (.inr fun p => by simp [Fin.sum_univ_three, w']; ring)
  have r : U.Supports fun p => re (D p) := hD.of_le (hD.tame.map reLm) fun _ => abs_re_le_norm _
  have i : U.Supports fun p => im (D p) := hD.of_le (hD.tame.map imLm) fun _ => abs_im_le_norm _
  have zr (p) (e : D p = 0) : re (D p) = 0 := by simp [e]
  have zi (p) (e : D p = 0) : im (D p) = 0 := by simp [e]
  rw [hD.tame.cls_parts, tu.cls_parts, tx.cls_parts, (hw.mul hD).tame.cls_parts]
  simp only [mul_re, mul_im, cls_sub (hw.re.mul r).tame (hw.im.mul i).tame, cls_add (hw.re.mul i).tame (hw.im.mul r).tame]
  simp only [Fin.sum_univ_three, w', Matrix.cons_val, one_mul, cls_neg] at a b
  have I := congrArg (algebraMap ℂ (Class P)) Complex.I_mul_I
  rw [map_mul, map_neg, map_one] at I
  simp only [Algebra.smul_def]
  generalize algebraMap ℂ (Class P) Complex.I = j at I
  linear_combination a _ r zr + j * a _ i zi + j * b _ r zr + j * j * b _ i zi -
    c * ((cls fun p => im (w p) * re (D p)) * (cls fun p => im (x p)) - (cls fun p => im (w p) * im (D p)) * cls fun p => re (x p)) * I

theorem slope (hc : LivesOn c Z) (hD : U.Supports D) (avoid : ∀ p ∈ Z, D p ≠ 0 → z p = 0) (hw : U.IsLabel w) (tu : Tame u) (tx : Tame x)
    (triv : U.IsTrivial fun p => u p - w p * x p) : c * cls D * cls u = c * cls (fun p => w p * D p) * cls x :=
  of_real hD hw tu tx fun _ _ _ s e l t _ sum => (separation P U).some.sum_eq_zero (U.tame_time P) (fun _ => U.time_nonneg _) s hc
    (fun p hp ne => isSharp_of_ne s ne (avoid p hp (mt (e p) ne))) (fun i => (l i).supports) (fun i => (l i).lip) t <|
    sum.elim (fun e => triv.1.congr fun p _ => e p) fun e => triv.2.congr fun p _ => e p

theorem z_slope (hD : U.Supports D) (hw : U.IsLabel w) (tu : Tame u) (tx : Tame x) (triv : U.IsTrivial fun p => u p - w p * x p) :
    cls (z : P → ℝ) * cls D * cls u = cls (z : P → ℝ) * cls (fun p => w p * D p) * cls x := slope livesOn_z hD (fun _ h _ => h) hw tu tx triv

theorem slope_of_avoids (hD : U.Supports D) (hw : U.IsLabel w) (tu : Tame u) (tx : Tame x) (avoid : ∀ p, U.time (chain p) ≠ 0 → x p ≠ 0 → z p = 0)
    (eq : ∀ p, U.time (chain p) ≠ 0 → u p = w p * x p) : cls D * cls u = cls (fun p => w p * D p) * cls x := by
  simpa only [one_mul] using of_real (c := 1) hD hw tu tx fun _ _ _ s _ l t e sum => by
    simp only [one_mul]
    refine (separation P U).some.sum_eq_zero_of_avoid (U.tame_time P) (fun _ => U.time_nonneg _) s (fun i => (l i).supports) (fun i => (l i).lip) t
      (fun i p m ne => ⟨U.mem_patch m, avoid p m fun a => ne (e i p (by rw [eq p m, a, mul_zero]) a)⟩) fun p m => ?_
    obtain sum | sum := sum <;> rw [← sum, eq p m, sub_self, map_zero]

end Grand.Chart
