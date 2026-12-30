import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.Minors
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.ThomPolynomialDivisors

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology FormsAsCovers.Infinity
open FormsAsCovers.Infinity.Patch (FlatAt)
open FormsAsCovers.Infinity.Norm (der hessianMatrix curl der_mul contDiff_der)
open scoped ContDiff ComplexConjugate
variable {k : ℕ} {y : Point k} {f g : Point k → ℂ}

def IsPluriharmonicAt (y : Point k) (f : Point k → ℂ) : Prop := ∃ v d, Patch.Jet y f v d 0

theorem IsPluriharmonicAt.congr : IsPluriharmonicAt y f → f =ᶠ[𝓝 y] g → IsPluriharmonicAt y g | ⟨v, d, h, s, e, rest⟩, eq => ⟨v, d, h, s, eq.symm.trans e, rest⟩

theorem IsPluriharmonicAt.star (h : IsPluriharmonicAt y f) : IsPluriharmonicAt y fun x => conj (f x) := by
  obtain ⟨-, -, f, smooth, e, -, -, zero⟩ := h
  have star {f : Point k → ℂ} (s : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => conj (f x) := Complex.conjCLE.contDiff.comp s
  refine ⟨_, _, _, star smooth, e.fun_comp _, rfl, fun _ _ => rfl, fun a b => ?_⟩
  have := (Norm.curl_swap smooth y a.swap b.swap).trans (neg_eq_zero.2 (zero ..))
  simp only [curl, fun a => funext (Patch.der_conj true a f), Norm.der_const_mul (star (contDiff_der smooth _ _)), Patch.der_conj, Bool.not_true, Bool.not_false, sub_eq_zero.1 this,
    Pi.zero_apply]
  ring

theorem IsPluriharmonicAt.flatAt (h : IsPluriharmonicAt y f) (c : ℂ) : FlatAt y fun x => (c * f x).re :=
  let ⟨⟨_, _, a⟩, _, _, b⟩ := And.intro h h.star
  ⟨_, _, (((Patch.Jet.const (c / 2)).mul a).add ((Patch.Jet.const (starRingEnd ℂ c / 2)).mul b)).congr (fun _ => by rw [Complex.re_eq_add_conj, map_mul]; ring) rfl (fun _ _ => rfl) (by simp)⟩

theorem jet_log {v d H} (j : Patch.Jet y f v d H) (mem : v ∈ Complex.slitPlane) :
    ∃ w e, Patch.Jet y (fun x => (f x).log) w e fun a b => H a b / v - (d false a * d true b - d false b * d true a) / v ^ 2 := by
  obtain ⟨f, smooth, e, rfl, first, second⟩ := j
  have near := smooth.continuous.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds mem)
  obtain ⟨g, sg, eg⟩ := Infinity.Exact.exists_smooth (f := fun x => (f x).log) (near.mono fun x m => ((Complex.contDiffAt_log m).restrict_scalars ℝ).comp x smooth.contDiffAt)
  have key s a : (fun x => f x * der s a g x) =ᶠ[𝓝 y] der s a f := by
    filter_upwards [near, Patch.der_congr eg s a] with x m e
    have := Complex.slitPlane_ne_zero m
    rw [← e, der, der, Newton.wirtingerDeriv, Newton.wirtingerDeriv, HasFDerivAt.fderiv (f := fun x => (f x).log) ((Complex.hasDerivAt_log m).comp_hasFDerivAt x (Norm.diff smooth).hasFDerivAt)]
    simp; field_simp
  refine ⟨_, _, g, sg, (e.fun_comp Complex.log).trans eg, rfl, fun _ _ => rfl, fun a b => ?_⟩
  have := Complex.slitPlane_ne_zero mem
  simp only [← first, ← second, curl, fun a b => (Patch.der_congr (key true b) false a).eq_of_nhds.symm, der_mul smooth (contDiff_der sg _ _), fun a => (key true a).eq_of_nhds.symm]
  field_simp; ring

theorem jet_linear (L : (Vec k × Vec k) →ₗ[ℂ] ℂ) (y : Point k) : ∃ X Y : Idx k → ℂ, Patch.Jet y (L ·.2) (L y.2) (fun s a => if s then 0 else X a) 0 ∧
    Patch.Jet y (fun x => conj (L x.2)) (conj (L y.2)) (fun s a => if s then Y a else 0) 0 := by
  let M : Point k →L[ℝ] ℂ := L.toContinuousLinearMap.restrictScalars ℝ ∘L .snd ..
  have zero a x : der true a M x = 0 := by
    rw [der, Newton.wirtingerDeriv, M.fderiv]
    obtain a | a := a
    · cases a <;> simp [M, Norm.vec, slide, Prod.mk_zero_zero]
    · simp [M, Norm.vec, Newton.tw, ← mul_assoc]
  have other a x : der false a (fun x => conj (M x)) x = 0 := by simp [Patch.der_conj, zero]
  exact ⟨(der false · M y), (der true · (fun x => conj (M x)) y), (Patch.jet_of_zero M.contDiff _ zero).congr (fun _ => rfl) rfl (by simp [zero]) fun _ _ => rfl,
    (Patch.jet_of_zero (h := fun x => conj (M x)) (Complex.conjCLE.contDiff.comp M.contDiff) _ other).congr (fun _ => rfl) rfl (by simp [other]) fun _ _ => rfl⟩

theorem sqLen_pos {v : Fin k → ℂ} (h : v ≠ 0) : 0 < sqLen v := len_sq ▸ pow_pos (len_pos h) 2

theorem sqLen_smul (c : ℂ) (v : Fin k → ℂ) : sqLen (c • v) = ‖c‖ ^ 2 * sqLen v := by simp only [← len_sq, len_smul, mul_pow]

theorem ray_smul {c : ℂ} (ne : c ≠ 0) (v : Fin k → ℂ) : ray (c • v) = ray v := by
  ext i j; rw [ray, ray, sqLen_smul, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', ← mul_div_mul_left _ (sqLen v : ℂ) (c := c * conj c) (by simpa)]; simp; ring

theorem conj_ray (v : Fin k → ℂ) (i j) : conj (ray v i j) = ray v j i := by simp [ray, mul_comm]

variable {V W : (Vec k × Vec k) →ₗ[ℂ] Vec k}

variable (V y) in
theorem jet_sqLen : ∃ d H, Patch.Jet y (fun x => sqLen (V x.2)) (sqLen (V y.2)) d H :=
  ⟨_, _, _, Complex.ofRealCLM.contDiff.comp (.sum (s := .univ) fun j _ => ContDiff.norm_sq ℝ (((LinearMap.proj j ∘ₗ V).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp contDiff_snd)), .rfl, rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

theorem isPluriharmonicAt_flat (ne : V y.2 ≠ 0) (s t : Fin k → ℂ) (c : ℂ) {r : Point k → ℂ} (e : ∀ x, r x = ∑ i, ∑ j, s i * t j * ray (V x.2) i j) :
    IsPluriharmonicAt y fun x => 2 * r y * r x - 2⁻¹ * (r x * r x) + r y ^ 2 * (Real.log (sqLen (V x.2)) + c) := by
  obtain ⟨a, b, e⟩ : ∃ a b : (Vec k × Vec k) →ₗ[ℂ] ℂ, ∀ x, r x = a x.2 * conj (b x.2) * (sqLen (V x.2) : ℂ)⁻¹ :=
    ⟨∑ i, s i • .proj i ∘ₗ V, ∑ j, conj (t j) • .proj j ∘ₗ V, fun x => by
      simp only [e, LinearMap.sum_apply, map_sum, Finset.sum_mul_sum]; simp only [Finset.sum_mul]; congr! 2; simp [ray]; ring⟩
  obtain ⟨⟨_, _, ja, -⟩, ⟨_, _, -, jb⟩, d, H, size⟩ := And.intro (jet_linear a y) (And.intro (jet_linear b y) (jet_sqLen y V))
  have pos : (sqLen (V y.2) : ℂ) ≠ 0 := mod_cast (sqLen_pos ne).ne'
  obtain ⟨_, _, log⟩ := jet_log size (Complex.ofReal_mem_slitPlane.2 (sqLen_pos ne))
  have j := (ja.mul jb).mul (size.inv pos)
  exact ⟨_, _, ((((Patch.Jet.const (2 * r y)).mul j).add ((Patch.Jet.const (-2⁻¹)).mul (j.mul j))).add ((Patch.Jet.const (r y ^ 2)).mul (log.add (.const c)))).congr
    (fun x => by rw [e x, Complex.ofReal_log (by unfold sqLen; positivity)]; ring) rfl (fun _ _ => rfl) fun _ _ => by simp [e]; field_simp; ring⟩

theorem jet_ratio (ne : V y.2 ≠ 0) (i a b) : ∃ (X : Idx k → ℂ) (H : _),
    Patch.Jet y (fun x => ray (V y.2) b i * ray (V x.2) a i - ray (V y.2) a i * ray (V x.2) b i) 0 (fun s a => if s then 0 else X a) H := by
  choose X Y left right using fun i => jet_linear (.proj i ∘ₗ V) y
  obtain ⟨_, _, size⟩ := jet_sqLen y V
  have j a := ((left a).mul (right i)).mul (size.inv (mod_cast (sqLen_pos ne).ne'))
  exact ⟨fun c => (ray (V y.2) b i * X a c - ray (V y.2) a i * X b c) * conj (V y.2 i) / sqLen (V y.2), _,
    (((Patch.Jet.const (ray (V y.2) b i)).mul (j a)).add ((Patch.Jet.const (-ray (V y.2) a i)).mul (j b))).congr (fun _ => by simp [ray]; ring) (by simp [ray]; ring)
      (fun s _ => by cases s <;> simp [ray] <;> ring) fun _ _ => rfl⟩

theorem isPluriharmonicAt_cross (v : V y.2 ≠ 0) (w : W y.2 ≠ 0) (i a b j c d) : IsPluriharmonicAt y fun x =>
    (ray (V y.2) b i * ray (V x.2) a i - ray (V y.2) a i * ray (V x.2) b i) * (ray (W y.2) d j * ray (W x.2) c j - ray (W y.2) c j * ray (W x.2) d j) :=
  let ⟨⟨_, _, x⟩, _, _, y⟩ := And.intro (jet_ratio v i a b) (jet_ratio w j c d); ⟨_, _, (x.mul y).congr (fun _ => rfl) rfl (fun _ _ => rfl) (by simp)⟩

end FormsAsCovers.Summit.Height
