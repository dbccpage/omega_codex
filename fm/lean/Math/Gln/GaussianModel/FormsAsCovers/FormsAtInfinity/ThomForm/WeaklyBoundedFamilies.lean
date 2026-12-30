import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Limits
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.SmoothKernels

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Set Topology MeasureTheory Metric
open scoped ContDiff

variable {n : ℕ} {ι κ : Type} {r w : ι → ℝ} {U V : ι → Point n → ExteriorFockSpace (Idx n)}

theorem Bdd.param {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set Z} (o : IsOpen S) (H : ℝ × Z → E) (s : ∀ z : ℝ × Z, z.2 ∈ S → ContDiffAt ℝ ∞ H z)
    (m : ∀ i, r i ∈ Icc 0 1) : Bdd S 1 fun i z => H (r i, z) :=
  (Bdd.const (isOpen_univ.prod o) fun z h => s z h.2).slice o isCompact_Icc (subset_univ _) m

def glide (r : ℝ) (v : Flat n) (x : Point n) : Point n := shift (fun a => (r : ℂ) ^ (Sum.elim 1 0 a : ℕ) * v a) x

@[simp] theorem glide_mem (r v) (x : Point n) : glide r v x ∈ dom n ↔ x ∈ dom n := shift_mem ..

theorem glide_glide (r v u) (x : Point n) : glide r u (glide r v x) = glide r (v + u) x := by
  simp only [glide, shift_shift, Pi.add_apply, mul_add]; rfl

@[simp] theorem glide_zero (r) (x : Point n) : glide r 0 x = x := by
  simp only [glide, Pi.zero_apply, mul_zero]; exact shift_zero x

section
variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : Z → ℝ} {v : Z → Flat n} {x : Z → Point n} {z : Z}

theorem contDiffAt_glide (h : x z ∈ dom n) (a : ContDiffAt ℝ ∞ r z := by fun_prop) (b : ContDiffAt ℝ ∞ v z := by fun_prop)
    (c : ContDiffAt ℝ ∞ x z := by fun_prop) : ContDiffAt ℝ ∞ (fun z => glide (r z) (v z) (x z)) z :=
  ContDiffAt.comp (g := fun z : Point n × Flat n => shift z.2 z.1)
    (f := fun z => (x z, fun a => (r z : ℂ) ^ (Sum.elim 1 0 a : ℕ) * v z a)) z (contDiffAt_shift h)
    (c.prodMk (contDiffAt_pi.2 fun i => ((Complex.ofRealCLM.contDiff.contDiffAt.comp z a).pow _).mul (contDiffAt_pi.1 b i)))

theorem comp_glide {U : Point n → E} (s : Smooth U) (h : x z ∈ dom n) (a : ContDiffAt ℝ ∞ r z := by fun_prop)
    (b : ContDiffAt ℝ ∞ v z := by fun_prop) (c : ContDiffAt ℝ ∞ x z := by fun_prop) :
    ContDiffAt ℝ ∞ (fun z => U (glide (r z) (v z) (x z))) z :=
  ContDiffAt.comp (g := U) z (s _ (by simpa)) (contDiffAt_glide h a b c)

end

structure Weak (r w : ι → ℝ) (U : ι → Point n → ExteriorFockSpace (Idx n)) : Prop where
  smooth (i) : Smooth (U i)
  mean {κ : Type} (j : κ → ι) {c} {φ : κ → Point n × Flat n → ℂ} : Compactly (dom n) 1 c φ →
    Bdd (dom n) (fun k => w (j k)) fun k x => ∫ v, φ k (x, v) • U (j k) (glide (r (j k)) v x)

namespace Compactly

variable {c : ℝ} {φ : κ → Point n × Flat n → ℂ} (h : Compactly (dom n) 1 c φ)
include h

theorem smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {w} {G : κ → Point n × Flat n → E}
    (g : Bdd (Prod.fst ⁻¹' dom n) w G) : Compactly (dom n) w c fun k z => φ k z • G k z :=
  ⟨isOpen_dom, h.bdd.smul g, fun k x hx v l => by simp [h.zero k x hx v l]⟩

theorem single (k) {G : Point n × Flat n → ExteriorFockSpace (Idx n)} (g : ∀ z : Point n × Flat n, z.1 ∈ dom n → ContDiffAt ℝ ∞ G z) :
    Compactly (dom n) 1 c fun (_ : Unit) z => φ k z • G z :=
  smul (φ := fun _ => φ k) ⟨isOpen_dom, h.bdd.reindex _, fun _ => h.zero k⟩ (.const h.bdd.base.isOpen g)

theorem glide (k) (r : ℝ) {U : Point n → ExteriorFockSpace (Idx n)} (s : Smooth U) :
    Compactly (dom n) 1 c fun (_ : Unit) z => φ k z • U (glide r z.2 z.1) := h.single k fun _ m => comp_glide s m

end Compactly

theorem Bdd.weak (h : Bdd (dom n) w U) (m : ∀ i, r i ∈ Icc 0 1) : Weak r w U := ⟨h.base.smooth, fun j _ _ p =>
  (p.smul ((h.reindex j).move (Φ := fun z : ℝ × Point n × Flat n => glide z.1 z.2.2 z.2.1) isOpen_univ p.bdd.base.isOpen
    (fun _ m => contDiffAt_glide m.2) (fun _ m => by simpa using m.2) isCompact_Icc (subset_univ _) fun k => m (j k))).integral⟩

theorem Bdd.conv {Ω : Type} [MeasurableSpace Ω] (k : Kernel n Ω) {t : ι → ℝ} (h : Bdd (dom n) w U) (m : ∀ i, r i ∈ Icc 0 1)
    (l : ∀ i, t i ∈ Icc 0 1) : Bdd (dom n) w fun i x => ∫ a, k.φ a • U i (glide (r i) (t i • k.pos a) x) ∂k.μ := by
  obtain ⟨b, s⟩ := k.bounded
  exact Bdd.kernel k s (F := fun i z => U i (glide (r i) (t i • z.2) z.1)) (fun i _ m => comp_glide (h.base.smooth i) m)
    ((h.reindex Prod.fst).move (Φ := fun z : (ℝ × ℝ × Flat n) × Point n => glide z.1.1 (z.1.2.1 • z.1.2.2) z.2)
      (t := fun a : ι × closedBall (0 : Flat n) b => (r a.1, t a.1, a.2.1)) isOpen_univ isOpen_dom
      (fun _ m => contDiffAt_glide m.2) (fun _ m => by simpa using m.2)
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 b))) (subset_univ _) fun a => ⟨m _, l _, a.2.2⟩)

namespace Weak

variable (h : Weak r w U)
include h

theorem congr (e : ∀ i, ∀ x ∈ dom n, V i x = U i x) : Weak r w V := ⟨fun i => (h.smooth i).congr (e i), fun j _ _ p =>
  (h.mean j p).congr fun k x hx => by simp [e, hx]⟩

theorem index (j : κ → ι) {w' : κ → ℝ} (c : ℝ) (l : ∀ a, |w (j a)| ≤ |c| * |w' a|) : Weak (fun a => r (j a)) w' fun a => U (j a) :=
  ⟨fun _ => h.smooth _, fun j' _ _ p => (h.mean (j ∘ j') p).index id c fun _ => l _⟩

theorem add (v : Weak r w V) : Weak r w fun i x => U i x + V i x :=
  ⟨fun i x hx => (h.smooth i x hx).add (v.smooth i x hx), fun j _ _ p => ((h.mean j p).add (v.mean j p)).congr fun k x hx => by
    simp only [smul_add]
    exact integral_add ((p.glide k _ (h.smooth _)).integrable () hx) ((p.glide k _ (v.smooth _)).integrable () hx)⟩

theorem clm (A : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n)) : Weak r w fun i x => A (U i x) :=
  ⟨fun i x hx => (A.restrictScalars ℝ).contDiff.contDiffAt.comp x (h.smooth i x hx), fun j _ _ p =>
    ((h.mean j p).clm (A.restrictScalars ℝ)).congr fun k x hx => by
      simpa using A.integral_comp_comm ((p.glide k (r (j k)) (h.smooth (j k))).integrable () hx)⟩

theorem scale (c : ι → ℝ) : Weak r (fun i => c i * w i) fun i x => c i • U i x :=
  ⟨fun i x hx => (h.smooth i x hx).const_smul _, fun j _ _ p => ((h.mean j p).scale fun k => c (j k)).congr fun k x _ => by
    simp only [← integral_smul, smul_comm (c (j k))]⟩

variable (m : ∀ i, r i ∈ Icc 0 1)
include m

theorem mul {a : Point n → ℂ} (s : Smooth a) : Weak r w fun i x => a x • U i x :=
  ⟨fun i x hx => (s x hx).smul (h.smooth i x hx), fun j _ _ p => (h.mean j (p.smul (Bdd.param p.bdd.base.isOpen
    (fun z => a (glide z.1 z.2.2 z.2.1)) (fun _ m => comp_glide s m) fun k => m (j k)))).congr fun k x _ => by simp [mul_smul]⟩

theorem along {X : Point n → Point n} (s : Smooth X) : Weak r w fun i x => fderiv ℝ (U i) x (X x) := by
  refine ⟨fun i x hx => ((h.smooth i x hx).fderiv_right (by simp)).clm_apply (s x hx), fun {κ} j c φ p => ?_⟩
  let G (k : κ) (z : Point n × Flat n) := U (j k) (glide (r (j k)) z.2 z.1)
  have g (k) (z : Point n × Flat n) (m : z.1 ∈ dom n) : ContDiffAt ℝ ∞ (G k) z := comp_glide (h.smooth _) m
  have parts {ψ : κ → _ → ℂ} (p : Compactly (dom n) 1 c ψ) (u) :
      Bdd (dom n) (fun k => w (j k)) fun k x => ∫ v, ψ k (x, v) • fderiv ℝ (G k) (x, v) (u, 0) :=
    (((h.mean j p).der u).sub (h.mean j (p.der (u, 0)))).congr fun k x hx => by
      refine .trans ?_ (congrArg (· - _) ((p.single k (g k)).deriv () hx u).symm)
      refine .trans ?_ (integral_sub (((p.single k (g k)).der _).integrable () hx) (((p.der _).single k (g k)).integrable () hx))
      congr 1; funext v
      rw [fderiv_fun_smul (p.bdd.base.diff k hx) ((g k (x, v) hx).differentiableAt (by simp))]
      simp [G]
  let e := Module.finBasis ℝ (Point n)
  let Y (z : ℝ × Point n × Flat n) := fderiv ℝ (glide z.1 (-z.2.2)) (glide z.1 z.2.2 z.2.1) (X (glide z.1 z.2.2 z.2.1))
  have y := Bdd.param p.bdd.base.isOpen Y (fun z (m : z.2.1 ∈ dom n) =>
    (ContDiffAt.fderiv (f := fun z : ℝ × Point n × Flat n => glide z.1 (-z.2.2)) (n := ∞)
      (contDiffAt_glide (Z := (ℝ × Point n × Flat n) × Point n) (r := fun z => z.1.1) (v := fun z => -z.1.2.2)
        (x := fun z => z.2) (by simpa)) (contDiffAt_glide m) (by simp)).clm_apply (comp_glide s m)) fun k => m (j k)
  have q (a) := p.smul (y.clm (Complex.ofRealCLM.comp (e.coord a).toContinuousLinearMap))
  refine (Bdd.sum isOpen_dom .univ fun a _ => parts (q a) (e a)).congr fun k x hx => ?_
  refine .trans ?_ (integral_finsetSum _ fun a _ => ((q a).single k (G := fun z => fderiv ℝ (G k) z (e a, 0))
    fun z m => ((g k z m).fderiv_right (by simp)).clm_apply contDiffAt_const).integrable () hx)
  congr 1; funext v
  have d : DifferentiableAt ℝ (glide (r (j k)) (-v)) (glide (r (j k)) v x) :=
    (contDiffAt_glide (r := fun _ => r (j k)) (v := fun _ => -v) (x := id) (by simpa)).differentiableAt (by simp)
  have d' : HasFDerivAt (G k) (fderiv ℝ (G k) (x, v)) (glide (r (j k)) (-v) (glide (r (j k)) v x), v) := by
    simpa [glide_glide] using ((g k (x, v) hx).differentiableAt (by simp)).hasFDerivAt
  have t : fderiv ℝ (U (j k)) (glide (r (j k)) v x) (X (glide (r (j k)) v x)) =
      (fderiv ℝ (G k) (x, v) ∘L .inl ℝ _ _) (Y (r (j k), x, v)) := by
    rw [((d'.comp (f := fun y => (glide (r (j k)) (-v) y, v)) _ (d.hasFDerivAt.prodMk (hasFDerivAt_const v _))).congr_of_eventuallyEq
      (f₁ := U (j k)) (.of_forall fun y => by simp [G, glide_glide])).fderiv]
    rfl
  rw [t]
  conv_lhs => rw [← e.sum_repr (Y (r (j k), x, v)), map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; simp [mul_smul]

omit m in
theorem conv {Ω : Type} [MeasurableSpace Ω] (K : Kernel n Ω) {t : ι → ℝ} (l : ∀ i, t i ∈ Icc 0 1) :
    Weak r w fun i x => ∫ a, K.φ a • U i (glide (r i) (t i • K.pos a) x) ∂K.μ := by
  refine ⟨fun i x hx => K.contDiffAt_integral (F := fun z => U i (glide (r i) (t i • z.2) z.1)) isOpen_dom
    (fun _ m => comp_glide (h.smooth i) m) hx, fun {κ} j c φ p => ?_⟩
  obtain ⟨b, s⟩ := K.bounded
  have o := p.bdd.base.isOpen
  let H (k) (z : (Point n × Flat n) × Flat n) := φ k (z.1.1, z.2) • U (j k) (glide (r (j k)) (z.2 + t (j k) • z.1.2) z.1.1)
  have sH (k) (z : (Point n × Flat n) × Flat n) (m : z.1.1 ∈ dom n) : ContDiffAt ℝ ∞ (H k) z :=
    .fun_smul (ContDiffAt.comp (g := φ k) (f := fun z : (Point n × Flat n) × Flat n => (z.1.1, z.2)) z
      (p.bdd.base.smooth k _ m) (by fun_prop)) (comp_glide (h.smooth _) m)
  have tu (a : κ × closedBall (0 : Flat n) b) : ‖t (j a.1) • a.2.1‖ ≤ b := by
    rw [norm_smul, Real.norm_of_nonneg (l _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (l _).2).trans (mem_closedBall_zero_iff.1 a.2.2)
  have q : Compactly (dom n) 1 (c + b) fun (a : κ × closedBall (0 : Flat n) b) z => φ a.1 (z.1, z.2 - t (j a.1) • a.2.1) :=
    ⟨isOpen_dom, (p.bdd.reindex Prod.fst).move (Φ := fun z : Flat n × Point n × Flat n => (z.2.1, z.2.2 - z.1)) isOpen_univ o
      (fun _ _ => by fun_prop) (fun _ m => m.2) (isCompact_closedBall 0 b) (subset_univ _) fun a => mem_closedBall_zero_iff.2 (tu a),
      fun a x hx v l => p.zero _ x hx _ (by linarith [tu a, norm_sub_norm_le v (t (j a.1) • a.2.1)])⟩
  have M := h.mean (fun a : κ × closedBall (0 : Flat n) b => j a.1) q
  refine (Bdd.kernel K s (U := dom n) (w := fun k => w (j k)) (F := fun k z => ∫ v, H k (z, v)) (fun k =>
    (Compactly.integral (r := c) (F := fun _ : Unit => H k) ⟨o, .const (o.preimage continuous_fst) (sH k),
      fun _ z m v l => by simp [H, p.zero k z.1 m v l]⟩).base.smooth ())
    (M.congr fun a x _ => ?_)).congr fun k x hx => ?_
  · rw [← integral_sub_right_eq_self _ (t (j a.1) • a.2.1)]; simp [H]
  · refine .trans ?_ (K.swap (H := fun z => H k ((x, z.1), z.2)) (continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (g := H k) (sH k _ hx).continuousAt (by fun_prop))
      fun _ => ⟨c, fun _ v _ z => not_lt.1 fun l => z (by simp [H, p.zero k x hx v l])⟩).symm
    simp only [H, ← integral_smul, glide_glide, smul_comm (φ k _)]

end Weak

end FormsAsCovers.Infinity.Thom
