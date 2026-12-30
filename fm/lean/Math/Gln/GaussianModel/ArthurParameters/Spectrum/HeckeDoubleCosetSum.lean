import Gln.GaussianModel.ArthurParameters.Arithmetic.AutomorphicSpace
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Spectrum
open NumberField IsDedekindDomain MeasureTheory Chevalley

section
variable {A X : Type} [Group A] [MeasurableSpace X] (J : Subgroup A)

def cosetSum (x : A) (f : A → ℂ) : ℂ := ∑ᶠ y ∈ MulAction.orbit J (x : A ⧸ J), f y.out

variable {J} in
theorem apply_out {f : A → ℂ} {x} (h : ∀ k ∈ J, f (x * k) = f x) : f (x : A ⧸ J).out = f x := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul J x
  rw [e, h k k.2]

theorem cosetSum_mul_left (x) {f : A → ℂ} (h : ∀ y, ∀ k ∈ J, f (y * k) = f y) (k : J) : cosetSum J x (fun y => f (k * y)) = cosetSum J x f := by
  refine finsum_mem_eq_of_bijOn (k • ·) ((MulAction.toPerm k).bijOn fun y => MulAction.mem_orbit_symm.trans ?_) fun y _ => ?_
  · rw [MulAction.toPerm_apply, MulAction.orbit_smul, MulAction.mem_orbit_symm]
  · exact (apply_out (h (k * y.out))).symm.trans (congrArg (f ·.out) (MulAction.Quotient.mk_smul_out J k.1 y))

theorem finite_cosets [TopologicalSpace A] [IsTopologicalGroup A] (c : IsCompact (J : Set A)) (o : IsOpen (J : Set A)) (x : A ⧸ J) :
    (MulAction.orbit J x).Finite :=
  have := QuotientGroup.discreteTopology o
  have : CompactSpace J := isCompact_iff_compactSpace.1 c
  (isCompact_range (f := fun k : J => k • x) (by fun_prop)).finite_of_discrete

theorem eLpNorm_sq (μ : Measure X) {f : X → ℂ} (m : Measurable f) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero m.aestronglyMeasurable

end

variable {ι n E : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field E] [NumberField E] {C : Cartan ι} (G : Chevalley C n)
  (v : HeightOneSpectrum (𝓞 E)) {g : ι → ℂˣ}

theorem hecke_eq_sum (x) : ∃ s : Finset (_ ⧸ G.integral v), ∀ f, G.hecke v x f = ∑ y ∈ s, f y.out :=
  ⟨_, fun _ => finsum_mem_eq_finite_toFinset_sum _ (finite_cosets _ (G.isCompact_integral v) (G.isOpen_integral v) _)⟩

theorem exists_disc : ∃ D : Disc (v.adicCompletionIntegers E) (v.adicCompletion E), D.IsField ∧ Valued.v D.τ.1 = WithZero.exp (-1 : ℤ) := by
  obtain ⟨t, val⟩ := v.valuedAdicCompletion_surjective E (WithZero.exp (-1 : ℤ))
  have mem : t ∈ v.adicCompletionIntegers E := val.trans_le (WithZero.exp_le_exp (b := 0) |>.2 (by simp))
  have t0 : t ≠ 0 := fun e => WithZero.exp_ne_zero (val.symm.trans (by rw [e, map_zero]))
  have no : ¬IsUnit (⟨t, mem⟩ : v.adicCompletionIntegers E) := by
    simp [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one, val]
  refine ⟨⟨⟨t, mem⟩, .mk0 t t0, rfl, Subtype.val_injective, fun c => ?_⟩, ⟨no, fun c ne => ?_⟩, val⟩
  · simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (_ * -c) (mul_mem_nonunits_left no)
  have one : Valued.v (t ^ (Valued.v c).log * c) = 1 := by
    rw [map_mul, map_zpow₀, val, ← WithZero.exp_zsmul]
    simp [ne, WithZero.exp_neg]
  exact ⟨-(Valued.v c).log, ((HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one (a := ⟨_, one.le⟩)).2 one).unit, by
    simp [inv_mul_cancel_left₀ (zpow_ne_zero _ t0)]⟩

theorem exists_integral {D : Disc (v.adicCompletionIntegers E) (v.adicCompletion E)} {k} (h : k ∈ G.hyper D) : ∃ x ∈ G.integral v, x.1 = k := by
  rw [hyper_eq, scheme_eq_points] at h
  exact ⟨⟨k, by obtain ⟨k, m, rfl⟩ := h; exact G.map_mem_points _ m⟩, h, rfl⟩

variable {G v} in
theorem isPlaneWave_mul_of_mem_integral {f} (h : G.IsPlaneWave v g f) (x k) (m : k ∈ G.integral v) : f (x * k) = f x := by
  obtain ⟨D, _, val⟩ := exists_disc v
  obtain ⟨μ, u, hu, _, p, e⟩ := (G.iwasawa _ D C.isRegular_reg (G.points_le_scheme x.2)).exists
  obtain ⟨j, hj, rfl⟩ := exists_integral G v p
  rw [← isUnipotent_iff] at hu
  rw [h x u μ _ j hj hu val e, h _ u μ _ _ (mul_mem hj m) hu val (by simp [e, mul_assoc])]

def error (f : G.points (v.adicCompletion E) → ℂ) (φ : G.Space E → ℂ) (x : G.points (v.adicCompletion E)) (ω : G.Space E) : ℂ :=
  G.hecke v x (fun y => φ (G.place v y⁻¹ • ω)) - G.hecke v x f * φ ω

theorem measurable_error (f) {φ} (m : Measurable φ) (x) : Measurable (error G v f φ x) := by
  obtain ⟨s, e⟩ := hecke_eq_sum G v x
  refine .sub ?_ (m.const_mul _)
  simp only [e]
  exact s.measurable_sum fun y _ => m.comp (measurable_const_smul _)

theorem inSpectrum_of_lt {f} (wave : G.IsPlaneWave v g f) (h : ∀ S : Finset _, ∀ ε > 0, ∃ φ : G.Space E → ℂ, Measurable φ ∧
    eLpNorm φ 2 (G.measure E) ≠ 0 ∧ eLpNorm φ 2 (G.measure E) ≠ ⊤ ∧ (∀ k ∈ G.integral v, ∀ ω, φ (G.place v k • ω) = φ ω) ∧
      ∀ x ∈ S, eLpNorm (error G v f φ x) 2 (G.measure E) < ε * eLpNorm φ 2 (G.measure E)) : G.InSpectrum v g := by
  refine ⟨G.measure E, f, inferInstance, inferInstance, wave, fun S ε pos => ?_⟩
  obtain ⟨φ, m, ne, fin, fixed, near⟩ := h S ε pos
  obtain ⟨c, e⟩ : ∃ c : ℂ, ‖c‖ₑ = (eLpNorm φ 2 (G.measure E))⁻¹ :=
    ⟨(eLpNorm φ 2 (G.measure E))⁻¹.toReal, by rw [← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by simpa)]⟩
  refine ⟨c • φ, m.const_smul c, by rw [eLpNorm_const_smul, e, ENNReal.inv_mul_cancel ne fin], fun k h ω => congrArg (c * ·) (fixed k h ω), fun x h => ?_⟩
  obtain ⟨s, sum⟩ := hecke_eq_sum G v x
  have : error G v f (c • φ) x = c • error G v f φ x := by
    ext ω
    simp only [error, sum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  change eLpNorm (error G v f (c • φ) x) _ _ < _
  rw [this, eLpNorm_const_smul, e, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_lt_of_lt_mul (near x h)

end ArthurParameters.Spectrum
