import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.CoverMeasure
import Gln.GaussianModel.ArthurParameters.BaseChange.ConvolutionKernel
import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Shift
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.Parabolic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArthurParameters.Change.Cusp
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place arch cube Idele)
open scoped AdeleRing Pointwise MatrixGroups ENNReal
variable {ι ι' n R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
open scoped InnerProductSpace CompactlySupported
open KatoIdentity (orb step unip)

theorem lintegral_norm_sq {X : Type} [MeasurableSpace X] {μ : Measure X} {φ : Lp ℂ 2 μ} {f} (e : φ =ᵐ[μ] f) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ‖φ‖ₑ ^ 2 := by
  rw [Lp.enorm_def, Spectrum.eLpNorm_sq μ (Lp.stronglyMeasurable φ).measurable]
  exact lintegral_congr_ae (e.symm.fun_comp (‖·‖ₑ ^ 2))

theorem sq_lintegral_le {X : Type} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ≥0∞} (m : Measurable f) : (∫⁻ x, f x ∂μ) ^ 2 ≤ 2 * μ .univ * ∫⁻ x, f x ^ 2 ∂μ := by
  rw [sq, ← lintegral_lintegral_mul m.aemeasurable m.aemeasurable]
  refine (lintegral_mono fun x => lintegral_mono fun y => mul_le_sq_add _ _).trans (le_of_eq ?_)
  simp only [lintegral_add_left measurable_const, lintegral_add_right _ measurable_const, lintegral_const, lintegral_mul_const _ (m.pow_const 2)]; ring

theorem le_outside {X : Type} [MeasurableSpace X] {μ : Measure X} {φ ψ : Lp ℂ 2 μ} {f Z} (one : ‖φ‖ = 1) (e : ψ =ᵐ[μ] f) (m : MeasurableSet Z)
    (p : eLpNorm φ 2 (μ.restrict Z) ≤ 4⁻¹) (q : ‖ψ - φ‖ₑ ≤ 4⁻¹ + 4⁻¹) : 4⁻¹ ≤ eLpNorm f 2 (μ.restrict Zᶜ) := by
  have : φ = ((Lp.memLp ψ).indicator m.compl).toLp + (((Lp.memLp φ).indicator m).toLp - ((Lp.memLp (ψ - φ)).indicator m.compl).toLp) := by
    rw [← MemLp.toLp_sub, ← MemLp.toLp_add]
    refine Lp.ext (.symm ((MemLp.coeFn_toLp _).trans ((Lp.coeFn_sub ψ φ).mono fun x e => ?_)))
    classical simp only [Pi.add_apply, Pi.sub_apply, Set.indicator_apply, e]
    by_cases x ∈ Z <;> simp [*]
  have l := congr(‖$this‖ₑ).le
  grw [enorm_add_le, enorm_sub_le] at l
  simp only [Lp.enorm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict m, eLpNorm_indicator_eq_eLpNorm_restrict m.compl] at l
  grw [p, eLpNorm_restrict_le ⇑(ψ - φ), ← Lp.enorm_def, q, eLpNorm_congr_ae e.restrict, ← ofReal_norm, one] at l
  refine ENNReal.le_of_add_le_add_right (by simp) (le_of_eq_of_le ?_ l)
  rw [ENNReal.ofReal_one, ← ENNReal.inv_mul_cancel (a := 4) (by simp) (by simp)]; ring

theorem exists_modulus {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] {Λ : Subgroup A} [DiscreteTopology Λ] [MeasurableSpace (A ⧸ Λ)] [BorelSpace (A ⧸ Λ)] (μ : Measure (A ⧸ Λ))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure A _ μ] [(Arithmetic.lift μ).IsMulRightInvariant] (κ : C_c(A, ℝ)) (φ : ℕ → Lp ℂ 2 μ) (one : ∀ k, ‖φ k‖ ≤ 1) :
    ∃ b : ℕ → _ → ℝ≥0∞, (∀ k, Measurable (b k)) ∧ (∃ c ≠ ⊤, ∀ k, ∫⁻ x, b k x ^ 2 ∂μ ≤ c) ∧ (∀ k x, ‖⟪row κ μ x, φ k⟫_ℂ‖ₑ ≤ b k x) ∧
      ∀ ε > 0, ∀ᶠ h : A in 𝓝 1, ∀ k x, ‖⟪row κ μ (h • x), φ k⟫_ℂ - ⟪row κ μ x, φ k⟫_ℂ‖ₑ ≤ ε * b k x := by
  obtain ⟨W, cW, hW⟩ := exists_compact_mem_nhds (1 : A)
  have cZ := cW.inv.mul κ.hasCompactSupport
  have out {h g} (m : h ∈ W) (no : g ∉ W⁻¹ * tsupport κ) : κ (h * g) = 0 := image_eq_zero_of_notMem_tsupport fun k => no ⟨_, Set.inv_mem_inv.2 m, _, k, by simp⟩
  generalize W⁻¹ * tsupport κ = Z at *
  have out' {g} (no : g ∉ Z) : κ g = 0 := by simpa using out (mem_of_mem_nhds hW) no
  obtain ⟨M, pM, hM⟩ := (κ.continuous.nnnorm.bddAbove_range_of_hasCompactSupport (κ.hasCompactSupport.comp_left nnnorm_zero)).exists_ge 1
  have m (k) := (Lp.stronglyMeasurable (φ k)).measurable
  have ms : Measurable fun p : (A ⧸ Λ) × A => p.2⁻¹ • p.1 := Continuous.measurable (by fun_prop)
  have mm (k) := (((m k).fun_comp ms).enorm.const_mul M)
  let b (k x) := ∫⁻ g in Z, M * ‖φ k (g⁻¹ • x)‖ₑ ∂Arithmetic.lift μ
  have key {a : A → ℝ} (ε) (p : ∀ g ∈ Z, ‖a g‖ₑ ≤ ε * M) (q : ∀ g ∉ Z, a g = 0) (k x) : ∫⁻ g, ‖a g • φ k (g⁻¹ • x)‖ₑ ∂Arithmetic.lift μ ≤ ε * b k x := by
    rw [← lintegral_const_mul _ ((mm k).fun_comp measurable_prodMk_left), ← lintegral_indicator cZ.measurableSet]
    refine lintegral_mono (Set.le_indicator (fun g h => ?_) (by simp +contextual [q]))
    grw [enorm_smul, p g h, mul_assoc]
  have le := key 1 (fun g _ => by simpa using hM _ ⟨g, rfl⟩) @out'
  simp only [one_mul] at le
  simp only [inner_row]
  refine ⟨b, fun k => (mm k).lintegral_prod_right', ⟨2 * Arithmetic.lift μ Z * (M ^ 2 * Arithmetic.lift μ Z), ?_, fun k => ?_⟩,
    fun k x => (enorm_integral_le_lintegral_enorm _).trans (le k x), fun ε pos => ?_⟩
  · have := cZ.measure_ne_top (μ := Arithmetic.lift μ); finiteness
  · refine (lintegral_mono fun x => sq_lintegral_le _ ((mm k).fun_comp measurable_prodMk_left)).trans ?_
    rw [lintegral_const_mul _ ((mm k).pow_const 2).lintegral_prod_right', lintegral_lintegral_swap ((mm k).pow_const 2).aemeasurable, Measure.restrict_apply_univ,
      ← setLIntegral_const Z (M ^ 2)]
    gcongr with g
    simp only [mul_pow]
    rw [lintegral_const_mul' _ _ (by simp), lintegral_norm_sq (coe_regular g (φ k))]
    exact mul_le_of_le_one_right' (pow_le_one' (by simpa [← ofReal_norm] using one k) _)
  wlog lt : ε < ⊤ generalizing ε
  · exact (this 1 one_pos (by simp)).mono fun _ h k x => (h k x).trans (by gcongr; exact le_top.trans (not_lt.1 lt))
  filter_upwards [hW, cZ.eventually_forall_of_forall_eventually (x₀ := 1) (P := fun h g => ‖κ (h * g) - κ g‖ₑ ≤ ε) fun g _ =>
    (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_le_const pos] with h mem near k x
  obtain e | fin := eq_top_or_lt_top (b k x)
  · simp [e, pos.ne']
  have l := key (a := fun g => κ (h * g) - κ g) ε (fun g m => (near g m).trans (le_mul_of_one_le_right' (mod_cast pM))) (fun g no => by simp [out mem no, out' no]) k x
  have i {a : A → ℝ} (c : Continuous a) : AEStronglyMeasurable (fun g => a g • φ k (g⁻¹ • x)) (Arithmetic.lift μ) :=
    (c.measurable.smul (((m k).fun_comp ms).fun_comp measurable_prodMk_left)).aestronglyMeasurable
  refine le_of_eq_of_le (congrArg _ ?_) ((enorm_integral_le_lintegral_enorm _).trans l)
  rw [sub_eq_iff_eq_add, ← integral_add ⟨i (by fun_prop), l.trans_lt (ENNReal.mul_lt_top lt fin)⟩ ⟨i (by fun_prop), (le k x).trans_lt fin⟩,
    ← integral_mul_left_eq_self _ h]
  simp [mul_smul, sub_mul]

section
variable {A K J X : Type} [Group A] [TopologicalSpace A] [Group K] [MulAction A X] [MeasurableSpace X] (pl : K →* A) {I : Subgroup K}

def defect (O : Finset (K ⧸ I)) (c : ℂ) (f : X → ℂ) (x : X) : ℂ := ∑ y ∈ O, f (pl y.out⁻¹ • x) - c * f x

structure IsApproxEigenSequence (O : J → Finset (K ⧸ I)) (c : J → ℂ) (m : Measure X) where
  f : ℕ → X → ℂ
  b : ℕ → X → ℝ≥0∞
  measurable (k) : Measurable (f k)
  measurable' (k) : Measurable (b k)
  bounded : ∃ c ≠ ⊤, ∀ k, ∫⁻ x, b k x ^ 2 ∂m ≤ c
  le (k x) : ‖f k x‖ₑ ≤ b k x
  level {j} : j ∈ I → ∀ k x, f k (pl j • x) = f k x
  smooth : ∀ ε > 0, ∀ᶠ p : A × ℕ in 𝓝 1 ×ˢ atTop, ∀ x, ‖f p.2 (p.1 • x) - f p.2 x‖ₑ ≤ ε * b p.2 x
  eigen (μ) : TendstoZeroL2 m fun k x => ‖defect pl (O μ) (c μ) (f k) x‖ₑ

theorem exists_isApproxEigenSequence [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A] [MeasurableSpace A] [BorelSpace A] {Λ : Subgroup A}
    [DiscreteTopology Λ] [MeasurableSpace (A ⧸ Λ)] [BorelSpace (A ⧸ Λ)] {m : Measure (A ⧸ Λ)} [IsProbabilityMeasure m] [SMulInvariantMeasure A _ m]
    [(Arithmetic.lift m).IsMulRightInvariant] {O : J → Finset (K ⧸ I)} {z : J → ℂ} (split : ∀ᶠ g in 𝓝 1, ∃ j ∈ I, ∀ y, Commute (g * pl j) (pl y)) {π φ}
    (hπ : π = (regular A m).comp pl) (smooth : IsSmooth (regular A m) φ) (unit : ∀ k, ‖φ k‖ = 1) (null : IsNull φ)
    (lim : Tendsto (fun k => proj π I (φ k) - φ k) atTop (𝓝 0)) (stable : ∀ μ x, ∑ y ∈ O μ, π y.out (proj π I x) ∈ fixed π I)
    (eigen : ∀ μ, Tendsto (fun k => ∑ y ∈ O μ, π y.out (proj π I (φ k)) - z μ • proj π I (φ k)) atTop (𝓝 0)) :
    ∃ w : IsApproxEigenSequence pl O z m, ∀ Z, IsCompact Z → ∀ᶠ k in atTop, 4⁻¹ ^ 2 ≤ ∫⁻ x in Zᶜ, ‖w.f k x‖ₑ ^ 2 ∂m := by
  have := isOpenPosMeasure m
  replace hπ (y) : π y = regular A m (pl y) := congr($hπ y)
  obtain ⟨κ, -, pos, one, supp⟩ := exists_bump (Arithmetic.lift m) ((smooth 4⁻¹ (by simp)).and split)
  obtain ⟨B, hB⟩ : ∃ B, B = conv (regular A m) (Arithmetic.lift m) κ := ⟨_, rfl⟩
  have comm {x} (f : x ∈ fixed π I) (T : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) (f' : T x ∈ fixed π I)
      (h : ∀ u : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 m, (∀ y x, π y (u x) = u (π y x)) → T (u x) = u (T x)) : T (B x) = B (T x) := by
    rw [hB, map_conv, conv_apply]
    refine integral_congr_ae (.of_forall fun g => ?_)
    obtain e | ne := eq_or_ne (κ g) 0
    · simp only [e, zero_smul]
    obtain ⟨j, mem, c⟩ := (supp g ne).2
    have e {x} (f : x ∈ fixed π I) : regular A m g x = regular A m (g * pl j) x := by rw [map_mul, ← hπ]; exact congrArg _ (f _ mem).symm
    beta_reduce
    rw [e f, e f', h _ fun y x => hπ y ▸ congr($(((c y).map (regular A m)).eq) x).symm]
  have fix (x) : B (proj π I x) ∈ fixed π I := fun j mem => by
    have := comm (proj_mem π I x) (op π j)
    simp only [op_apply, proj_mem π I x j mem] at this
    exact this (proj_mem π I x) fun u c => by rw [c, proj_mem π I x j mem]
  obtain ⟨b, mb, bounded, le, near⟩ := exists_modulus m κ (proj π I <| φ ·) fun k => (norm_proj_le ..).trans (unit k).le
  let f (k x) := ⟪row κ m x, proj π I (φ k)⟫_ℂ
  have c (k) : Continuous (f k) := (continuous_row κ m).inner continuous_const
  have e (k) : B (proj π I (φ k)) =ᵐ[m] f k := hB ▸ coe_conv κ m _
  have e' (y k) : π y (B (proj π I (φ k))) =ᵐ[m] fun x => f k (pl y⁻¹ • x) := by
    rw [map_inv, hπ]; exact (coe_regular _ _).trans ((measurePreserving_smul (pl y)⁻¹ m).quasiMeasurePreserving.ae_eq_comp (e k))
  refine ⟨⟨f, b, fun k => (c k).measurable, mb, bounded, le, fun {j} mem k => ?_, fun ε pos => ((near ε pos).prod_inl _).mono fun _ h => h _, fun μ => ?_⟩, fun Z cZ => ?_⟩
  · refine congrFun ((((c k).comp' (continuous_const_smul (pl j))).ae_eq_iff_eq m (c k)).1 (.trans ?_ (e k)))
    simpa only [inv_inv, fix _ _ (inv_mem mem)] using (e' j⁻¹ k).symm
  · have (k : ℕ) : ⇑(B (∑ y ∈ O μ, π y.out (proj π I (φ k)) - z μ • proj π I (φ k))) =ᵐ[m] defect pl (O μ) (z μ) (f k) := by
      have := comm (proj_mem π I (φ k)) (∑ y ∈ O μ, op π y.out)
      simp only [_root_.sum_apply, op_apply] at this
      rw [map_sub, map_smul, ← this (stable μ _) fun u c => by simp only [c, map_sum]]
      refine (Lp.coeFn_sub _ _).trans (.sub ?_ ((Lp.coeFn_smul _ _).trans ((e k).const_smul _)))
      exact (Lp.coeFn_finsetSum _ _).trans ((eventuallyEq_sum fun y _ => e' _ k).trans (.of_eq (Finset.sum_fn ..)))
    refine ⟨_, le_rfl, fun k => (Continuous.sub (continuous_finsetSum _ fun _ _ => (c k).comp' (continuous_const_smul _)) ((c k).const_mul _)).measurable.enorm, ?_⟩
    simp only [lintegral_norm_sq (this _)]
    simpa only [enorm_zero, zero_pow two_ne_zero] using! ENNReal.Tendsto.pow (n := 2) ((B.continuous.tendsto' 0 0 (map_zero _)).comp (eigen μ)).enorm
  filter_upwards [(((B.continuous.tendsto' 0 0 (map_zero _)).comp lim).enorm).eventually_le_const (u := 4⁻¹) (by simp),
    (smooth.escapes null (unit · |>.le) cZ).eventually_le_const (u := 4⁻¹) (by simp)] with k p q
  have r : ‖B (φ k) - φ k‖ₑ ≤ 4⁻¹ := by
    simpa [hB, ENNReal.ofReal_inv_of_pos] using ENNReal.ofReal_le_ofReal (norm_conv_sub pos one fun g ne => (supp g ne).1 k)
  rw [← Spectrum.eLpNorm_sq _ (c k).measurable]
  refine pow_le_pow_left' (le_outside (unit k) (e k) cZ.measurableSet q ((le_of_eq ?_).trans ((enorm_add_le _ _).trans (add_le_add p r)))) 2
  simp only [Function.comp, map_sub, sub_add_sub_cancel]

end

variable {v : Place E} (ℓ : Tame v) (χ : ι → ℂˣ)

def scale (μ : ι → ℤ) : ℂ := ((v.asIdeal.absNorm : ℂ) ^ ℓ.d) ^ ∑ i, μ i

omit [DecidableEq ι] in
theorem scale_ne (μ : ι → ℤ) : scale ℓ μ ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ (mod_cast Spectrum.absNorm_ne_zero v))

abbrev Waves {X : Type} [MulAction (G.points 𝔸[E]) X] [MeasurableSpace X] (m : Measure X) :=
  IsApproxEigenSequence (G.place v) (fun μ : Subtype (Contracts C) => orb (iwahori G ℓ) (step G ℓ μ : _ ⧸ iwahori G ℓ)) (fun μ => scale ℓ μ.1 * char μ χ) m

variable {G ℓ χ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H}

theorem sum_orb {μ} (d : Contracts C μ) (x) :
    ∑ y ∈ orb (iwahori G ℓ) (step G ℓ μ : _ ⧸ iwahori G ℓ), π y.out (proj π (iwahori G ℓ) x) = scale ℓ μ • proj π (iwahori G ℓ) (shift G ℓ π μ x) := by
  obtain ⟨S, -, b, e⟩ := KatoIdentity.exists_shift_eq G ℓ d.isDominant
  rw [proj_eq_self (x := shift G ℓ π μ x).2 (Submodule.smul_mem _ _ (proj_mem π _ _)), e, ← scale, smul_inv_smul₀ (scale_ne ℓ μ)]
  exact (Finset.sum_nbij _ b.1 b.2.1 b.2.2 fun u _ => (KatoIdentity.rep_out (proj_mem π _ x) _).symm).symm

theorem tendsto_proj {φ} (h : IsEigen G ℓ π χ φ) : Tendsto (fun k => proj π (iwahori G ℓ) (φ k) - φ k) atTop (𝓝 0) :=
  ((((char C.reg χ).1⁻¹ • (1 - proj π (iwahori G ℓ))).continuous.tendsto' 0 0 (map_zero _)).comp (h.tendsto C.reg C.A_reg_pos)).congr
    (by simp [shift, coset_apply, smul_sub])

theorem tendsto_orb {φ μ} (h : IsEigen G ℓ π χ φ) (d : Contracts C μ) : Tendsto (fun k => ∑ y ∈ orb (iwahori G ℓ) (step G ℓ μ : _ ⧸ iwahori G ℓ),
    π y.out (proj π (iwahori G ℓ) (φ k)) - (scale ℓ μ * char μ χ) • proj π (iwahori G ℓ) (φ k)) atTop (𝓝 0) :=
  (((scale ℓ μ • proj π (iwahori G ℓ)).continuous.tendsto' 0 0 (map_zero _)).comp (h.tendsto μ d)).congr (by simp [sum_orb d, smul_sub, mul_smul])

theorem exists_waves (h : Escapes G ℓ χ) :
    ∃ w : Waves G ℓ χ (G.measure E), ∀ Z, IsCompact Z → ∀ᶠ k in atTop, 4⁻¹ ^ 2 ≤ ∫⁻ x in Zᶜ, ‖w.f k x‖ₑ ^ 2 ∂G.measure E := by
  obtain ⟨φ, smooth, eigen, null⟩ := h
  refine exists_isApproxEigenSequence (G.place v) ?_ rfl smooth eigen.norm null (tendsto_proj eigen) (fun μ x => ?_) fun μ => tendsto_orb eigen μ.2
  · filter_upwards [((KatoIdentity.isOpen_iwahori G ℓ).preimage (G.continuous_component v)).mem_nhds (x := 1) (by simp)] with g m
    exact ⟨_, (iwahori G ℓ).inv_mem m, G.commute_place v (by simp)⟩
  rw [sum_orb μ.2]; exact Submodule.smul_mem _ _ (proj_mem _ _ _)

end ArthurParameters.Change.Cusp
