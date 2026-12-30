import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PoissonSummation
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RootExchange₂
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
@[reducible] local instance ra' : AddAction (ι → K) (AdelicRowVector K ι) := ra
local instance : MeasurableConstVAdd (ι → K) (AdelicRowVector K ι) := ⟨fun ξ => measurable_const_add (rv ξ)⟩
local instance (μ : Measure (AdelicRowVector K ι)) [μ.IsAddLeftInvariant] : VAddInvariantMeasure (ι → K) (AdelicRowVector K ι) μ :=
  ⟨fun ξ s _ => measure_preimage_add μ (rv ξ) s⟩
instance : SigmaFinite (μV K ι) := by unfold μV; infer_instance
theorem igV {g : AdelicRowVector K ι → ℂ} (hg : Continuous g) : IntegrableOn g (AdelicVectorFundamentalDomain K ι) (μV K ι) :=
  let ⟨_, hT, e⟩ := exists_isCompact_superset_DV (K := K) (ι := ι); (hg.continuousOn.integrableOn_compact hT).mono_set e
instance probV : IsProbabilityMeasure ((μV K ι).restrict (AdelicVectorFundamentalDomain K ι)) := ⟨by simp [measure_DV_eq_one]⟩
theorem eq_zero_of_adelic_fourierCoeff_eq_zero {f : AdelicRowVector K ι → ℂ} (fc : Continuous f) (fp : ∀ q x, f (rv q + x) = f x)
    (h : ∀ ξ, ∫ x in AdelicVectorFundamentalDomain K ι, f x * χK K (rv ξ ⬝ᵥ x) ∂μV K ι = 0) (x) : f x = 0 := by
  obtain ⟨T, hT, e⟩ := exists_isCompact_superset_DV (K := K) (ι := ι)
  have z := psK.complete ((μV K ι).restrict (AdelicVectorFundamentalDomain K ι)) (p := id) (fun g hg => hg.aestronglyMeasurable) fc fp h
  simp only [id, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at z
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) ((fc.norm.pow 2).continuousOn.integrableOn_compact hT |>.mono_set e)] at z
  have o : IsOpen {x | f x ≠ 0} := isOpen_ne_fun fc continuous_const
  have m := fdV.measure_zero_of_invariant {x | f x ≠ 0} (fun q => by
    ext y
    rw [mem_vadd_set_iff_neg_vadd_mem]
    exact (fp (-q) y).congr_left.not) (by
      rw [← Measure.restrict_apply o.measurableSet]
      exact measure_mono_null (fun y hy (e : ‖f y‖ ^ 2 = 0) => hy (by simpa using e)) (ae_iff.1 z))
  exact not_not.1 fun c => (o.measure_eq_zero_iff _).1 m ▸ (show x ∈ {x | f x ≠ 0} from c) |> notMem_empty x
theorem adelic_fourier_inversion_at_zero {h : AdelicRowVector K ι → ℂ} (c1 : Continuous h) (hp : ∀ q x, h (rv q + x) = h x)
    (hs : Summable fun η => ∫ x in AdelicVectorFundamentalDomain K ι, h x * χK K (rv η ⬝ᵥ x) ∂μV K ι) :
    h 0 = ∑' η, ∫ x in AdelicVectorFundamentalDomain K ι, h x * χK K (rv η ⬝ᵥ x) ∂μV K ι := by
  set a := fun η => ∫ x in AdelicVectorFundamentalDomain K ι, h x * χK K (rv η ⬝ᵥ x) ∂μV K ι with ha
  have c2 : Continuous fun x => ∑' η, a η * χK K (rv (-η) ⬝ᵥ x) :=
    continuous_tsum (fun η => continuous_const.mul (χ_cont continuous_const continuous_id)) hs.norm
      fun η x => by simp [psK.nrm]
  have := eq_zero_of_adelic_fourierCoeff_eq_zero (f := fun x => h x - ∑' η, a η * χK K (rv (-η) ⬝ᵥ x)) (c1.sub c2) (fun q x => by simp only [hp, χ_per])
    (fun ξ => by
      have cc : Continuous fun x : AdelicRowVector K ι => χK K (rv ξ ⬝ᵥ x) := χ_cont continuous_const continuous_id
      simp only [sub_mul]
      rw [integral_sub (igV (c1.fun_mul cc)) (igV (c2.fun_mul cc)), sub_eq_zero]
      simp only [← tsum_mul_right, mul_assoc, ← AddChar.map_add_eq_mul, ← add_dotProduct, ← rationalVector_add₃]
      rw [four hs (fun η => -η + ξ) (η := ξ) fun η => neg_add_eq_zero]) 0
  simpa [sub_eq_zero] using this
theorem shiftV {h : AdelicRowVector K ι → ℂ} (hp : ∀ q x, h (rv q + x) = h x) (t) :
    ∫ s in AdelicVectorFundamentalDomain K ι, h (t + s) ∂μV K ι = ∫ s in AdelicVectorFundamentalDomain K ι, h s ∂μV K ι := by
  have f2 : IsAddFundamentalDomain (ι → K) ((fun s => t + s) ⁻¹' AdelicVectorFundamentalDomain K ι) (μV K ι) :=
    fdT _ (.refl _) (measurable_const_add t) fun ξ x => add_left_comm _ _ _
  rw [fdV.setIntegral_eq f2 (f := fun s => h (t + s)) fun q x => by
    show h (t + (rv q + x)) = _; rw [add_left_comm, hp]]
  exact (measurePreserving_add_left _ t).setIntegral_preimage_emb (MeasurableEquiv.addLeft t).measurableEmbedding h _
theorem bd_cpt {Φ : AdelicRowVector K ι → ℂ} (hc : Continuous Φ) (hs : HasCompactSupport Φ) (k : ℝ) : ∃ N C, 0 < N ∧ Bd N k C Φ := by
  obtain ⟨N, h0, h⟩ := lev_cpt hs
  have p : ∀ x : AdelicRowVector K ι, 0 < 1 + ‖inf x‖ := fun x => by positivity
  have c : Continuous fun x => ‖Φ x‖ * (1 + ‖inf x‖) ^ k :=
    hc.norm.mul ((continuous_const.add inf_cont.norm).rpow_const fun x => .inl (p x).ne')
  obtain ⟨C, hC⟩ := c.bounded_above_of_compact_support hs.norm.mul_right
  refine ⟨N, C, h0, fun x => ⟨?_, fun e => h x (subset_tsupport _ e)⟩⟩
  rw [Real.rpow_neg (p x).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (p x) _)]
  exact (le_abs_self _).trans (hC x)
theorem contV {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X] {f : X → AdelicRowVector K ι → ℂ}
    (hf : Continuous f.uncurry) : Continuous fun x => ∫ t in AdelicVectorFundamentalDomain K ι, f x t ∂μV K ι := by
  obtain ⟨T, hT, e⟩ := exists_isCompact_superset_DV (K := K) (ι := ι)
  have := continuous_parametric_integral_of_continuous (μ := (μV K ι).restrict (AdelicVectorFundamentalDomain K ι)) hf hT
  simpa only [Measure.restrict_restrict hT.measurableSet, inter_eq_right.2 e] using this
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
theorem heis {f : H → ℂ} {x y : AdelicRowVector K ι → H} (fc : Continuous f) (xc : Continuous x) (yc : Continuous y)
    (xa : ∀ s t, x (s + t) = x s * x t) (y0 : y 0 = 1) (yp : ∀ ξ t g, f (y (rv ξ + t) * g) = f (y t * g))
    (e : (ι → K) ≃ (ι → K)) (hc : ∀ ξ t g, f (y t * (x (rv ξ) * g)) = f (y t * g) * χK K (rv (e ξ) ⬝ᵥ t)) (g : H)
    (hs : HasCompactSupport fun s => ∫ t in AdelicVectorFundamentalDomain K ι, f (y t * (x s * g)) ∂μV K ι) :
    ∫ s in AdelicVectorFundamentalDomain K ι, f (x s * g) ∂μV K ι = ∫ s, ∫ t in AdelicVectorFundamentalDomain K ι, f (y t * (x s * g)) ∂μV K ι ∂μV K ι := by
  set P := fun s => ∫ t in AdelicVectorFundamentalDomain K ι, f (y t * (x s * g)) ∂μV K ι with hP
  have c : Continuous P := contV (by unfold Function.uncurry; fun_prop)
  have k : nd K ι < nd K ι + 1 := lt_add_one _
  obtain ⟨N, C, h0, hb⟩ := bd_cpt c hs (nd K ι + 1)
  rw [← integral_tsum_fundamentalDomain_eq_integral c hb h0 k]
  refine integral_congr_ae (.of_forall fun s => ?_)
  obtain ⟨N', C', h0', hb'⟩ := hb.tr h0 (zero_le_nd.trans k.le) s 1
  have sm : Summable fun ξ => P (rv ξ + s) := by simpa only [act_one, add_comm] using hb'.sum h0' k
  have ee : ∀ ξ, P (rv ξ + s) = ∫ t in AdelicVectorFundamentalDomain K ι, f (y t * (x s * g)) * χK K (rv (e ξ) ⬝ᵥ t) ∂μV K ι := fun ξ => by
    simp only [hP, xa, mul_assoc, hc]
  simp only [ee] at sm ⊢
  have := adelic_fourier_inversion_at_zero (h := fun t => f (y t * (x s * g))) (by fun_prop) (fun q t => yp q t _) ((e.summable_iff).1 sm)
  rw [y0, one_mul] at this
  rw [this, ← e.tsum_eq]
variable {Γ C D : Subgroup H} [Countable Γ] [DiscreteTopology Γ]
theorem cover [LocallyCompactSpace C] {ν E} (q : IsQ Γ C ν E) : ∃ T : Set C, IsCompact T ∧ ∀ u : C, ∃ γ : C, γ.1 ∈ Γ ∧ γ * u ∈ T := by
  obtain ⟨T, hT, e⟩ := q.2.2.2
  have := q.1
  obtain ⟨N, hN, h1⟩ := exists_compact_mem_nhds (1 : C)
  refine ⟨T * N⁻¹, hT.mul hN.inv, fun u => ?_⟩
  obtain ⟨w, ⟨γ, h3⟩, h2⟩ := (Measure.dense_of_ae q.2.1.ae_covers).inter_nhds_nonempty
    ((continuous_const_mul u⁻¹).continuousAt.preimage_mem_nhds (x := u) (t := N) (by simpa using h1))
  exact ⟨γ.1, γ.2, _, e h3, (u⁻¹ * w)⁻¹, by simpa using h2, by simp [Subgroup.smul_def, mul_assoc]⟩
variable (Γ) in
structure RootExchangeData (C D : Subgroup H) (ψ : H → ℂ) (p : H → AdelicRowVector K ι) (y : AdelicRowVector K ι → H) : Prop where
  cl : IsClosed (C : Set H)
  ψc : Continuous ψ
  ψm : ∀ u ∈ C, ∀ v ∈ C, ψ (u * v) = ψ u * ψ v
  ψr : ∀ γ ∈ Γ, ψ γ = 1
  pc : Continuous p
  pa : ∀ u ∈ C, ∀ v ∈ C, p (u * v) = p u + p v
  pr : ∀ γ ∈ Γ, ∃ ξ, p γ = rv ξ
  yc : Continuous y
  ya : ∀ s t, y (s + t) = y s * y t
  ym : ∀ t, y t ∈ C
  py : ∀ t, p (y t) = t
  yr : ∀ ξ, y (rv ξ) ∈ Γ
  ψy : ∀ t, ψ (y t) = 1
  mem : ∀ u, u ∈ D ↔ u ∈ C ∧ p u = 0
variable {ψ : H → ℂ} {p : H → AdelicRowVector K ι} {y : AdelicRowVector K ι → H} {Φ : H → ℂ}
namespace RootExchangeData
variable (h : RootExchangeData Γ C D ψ p y)
include h
theorem y0 : y 0 = 1 := mul_eq_left.1 ((h.ya 0 0).symm.trans (by rw [add_zero]))
theorem le : D ≤ C := fun u hu => ((h.mem u).1 hu).1
theorem p1 : p 1 = 0 := by rw [← h.y0, h.py]
theorem pinv {u} (hu : u ∈ C) : p u⁻¹ = -p u := eq_neg_of_add_eq_zero_left (by
  rw [← h.pa _ (inv_mem hu) _ hu, inv_mul_cancel, h.p1])
theorem nrm : ∀ x ∈ C, ∀ u ∈ D, x * u * x⁻¹ ∈ D := fun x hx u hu => (h.mem _).2
  ⟨mul_mem (mul_mem hx (h.le hu)) (inv_mem hx), by
    rw [h.pa _ (mul_mem hx (h.le hu)) _ (inv_mem hx), h.pa _ hx _ (h.le hu), h.pinv hx, ((h.mem u).1 hu).2]; simp⟩
theorem clD : IsClosed (D : Set H) := by
  convert h.cl.inter (isClosed_eq h.pc continuous_const) using 1
  ext u; exact h.mem u
theorem exD {ν E} (q : IsQ Γ C ν E) : ∃ ν E, IsQ Γ D ν E := by
  have := h.cl.locallyCompactSpace
  have := h.clD.locallyCompactSpace
  obtain ⟨T, hT, e⟩ := cover q
  have yc := h.yc
  have pc := h.pc
  refine WhittakerFunctionals.exists_quotient_measure_of_cocompact (h.clD.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hT.image (f := fun k : C => (y (p k.1))⁻¹ * k.1) (by fun_prop))) fun u => ?_
  obtain ⟨γ, h1, h2⟩ := e ⟨u.1, h.le u.2⟩
  obtain ⟨ξ, hξ⟩ := h.pr _ h1
  refine ⟨⟨(y (p γ.1))⁻¹ * γ.1, (h.mem _).2 ⟨mul_mem (inv_mem (h.ym _)) γ.2, ?_⟩⟩,
    mul_mem (inv_mem (hξ ▸ h.yr ξ)) h1, _, h2, ?_⟩
  · rw [h.pa _ (inv_mem (h.ym _)) _ γ.2, h.pinv (h.ym _), h.py, neg_add_cancel]
  · simp [h.pa _ γ.2 _ (h.le u.2), ((h.mem _).1 u.2).2, mul_assoc]
end RootExchangeData
def co (ψ Φ : H → ℂ) (ν : Measure D) (E : Set D) (g : H) : ℂ := ∫ d in E, Φ (d.1 * g) * ψ d.1 ∂ν
theorem co_cont [LocallyCompactSpace D] {ν : Measure D} {E} (q : IsQ Γ D ν E) (hψ : Continuous ψ) (hΦ : Continuous Φ) : Continuous (co ψ Φ ν E) :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont q (by unfold Function.uncurry; fun_prop)
namespace RootExchangeData
variable (h : RootExchangeData Γ C D ψ p y) (hΦ : Continuous Φ) (hi : ∀ γ ∈ Γ, ∀ g, Φ (γ * g) = Φ g) {ν : Measure D} {E} (q : IsQ Γ D ν E)
include h hi
theorem inv (g) : ∀ γ ∈ Γ, γ ∈ C → ∀ u ∈ C, Φ (γ * u * g) * ψ (γ * u) = Φ (u * g) * ψ u := fun γ a b u c => by
  rw [mul_assoc, hi _ a, h.ψm _ b _ c, h.ψr _ a, one_mul]
include q
theorem coD {d} (hd : d ∈ D) (g) : ψ d * co ψ Φ ν E (d * g) = co ψ Φ ν E g := by
  have := h.clD.locallyCompactSpace
  rw [co, co, ← q.integral_mul_right (f := fun u => Φ (u.1 * g) * ψ u.1)
    (fun γ a u => h.inv hi g _ a (h.le γ.2) _ (h.le u.2)) ⟨d, hd⟩, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [Subgroup.coe_mul, h.ψm _ (h.le u.2) _ (h.le hd), mul_assoc]; ring
theorem coΓ {γ} (a : γ ∈ Γ) (b : γ ∈ C) (g) : co ψ Φ ν E (γ * g) = co ψ Φ ν E g := by
  have := h.clD.locallyCompactSpace
  rw [co, co, ← q.integral_conj q (g := γ) (fun u => ⟨h.nrm _ b u, fun e => by
      simpa [mul_assoc] using h.nrm _ (inv_mem b) _ e⟩) (fun u _ => conj_mem_iff a u)
    (f := fun u => Φ (u * (γ * g)) * ψ u) fun δ a b u c => h.inv hi _ δ a (h.le b) u (h.le c)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only
  rw [h.ψm _ (mul_mem b (h.le u.2)) _ (inv_mem b), h.ψm _ b _ (h.le u.2), h.ψr _ a, h.ψr _ (inv_mem a)]
  simp [mul_assoc, hi _ a]
theorem per (ξ t g) : co ψ Φ ν E (y (rv ξ + t) * g) = co ψ Φ ν E (y t * g) := by
  rw [h.ya, mul_assoc, h.coΓ hi q (h.yr ξ) (h.ym _)]
include hΦ
theorem split {ν' : Measure C} {E'} (q' : IsQ Γ C ν' E') (g) :
    co ψ Φ ν' E' g = ∫ t in AdelicVectorFundamentalDomain K ι, co ψ Φ ν E (y t * g) ∂μV K ι := by
  have := h.cl.locallyCompactSpace
  have := h.clD.locallyCompactSpace
  have := q'.prob
  have ψc := h.ψc
  have yc := h.yc
  have pc := h.pc
  have c := co_cont q ψc hΦ
  let f := fun t => co ψ Φ ν E (y t * g)
  have fp : ∀ ξ t, f (rv ξ + t) = f t := fun ξ t => h.per hi q ξ t g
  have e1 : co ψ Φ ν' E' g = ∫ z in E', f (p z.1) ∂ν' := by
    rw [co, LocalHarmonicAnalysis.Four.avg h.clD h.cl h.le h.nrm q q' (D := fun z => Φ (z * g) * ψ z) (by fun_prop) (h.inv hi g)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have m := mul_mem z.2 (inv_mem (h.ym (p z.1)))
    have d : z.1 * (y (p z.1))⁻¹ ∈ D := (h.mem _).2 ⟨m, by
      rw [h.pa _ z.2 _ (inv_mem (h.ym _)), h.pinv (h.ym _), h.py, add_neg_cancel]⟩
    have e := h.ψm _ m _ (h.ym (p z.1))
    rw [h.ψy, mul_one, inv_mul_cancel_right] at e
    simp only [f]
    rw [← h.coD hi q d, ← e, ← mul_assoc, inv_mul_cancel_right, co, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [h.ψm _ (h.le u.2) _ z.2, mul_assoc]; ring
  have e2 : ∀ s, ∫ z in E', f (p z.1 + s) ∂ν' = ∫ z in E', f (p z.1) ∂ν' := fun s => by
    rw [← q'.integral_mul_right (f := fun z => f (p z.1)) (fun γ a u => by
      obtain ⟨ξ, e⟩ := h.pr _ a
      rw [Subgroup.coe_mul, h.pa _ γ.2 _ u.2, e, fp]) ⟨_, h.ym s⟩]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Subgroup.coe_mul, h.pa _ z.2 _ (h.ym s), h.py]
  obtain ⟨T, hT, e⟩ := exists_isCompact_superset_DV (K := K) (ι := ι)
  obtain ⟨T', hT', e'⟩ := q'.2.2.2
  have := q'.1
  have i : Integrable (Function.uncurry fun (z : C) s => f (p z.1 + s)) ((ν'.restrict E').prod ((μV K ι).restrict (AdelicVectorFundamentalDomain K ι))) := by
    rw [Measure.prod_restrict]
    exact (ContinuousOn.integrableOn_compact (hT'.prod hT) (Continuous.continuousOn (by
      unfold Function.uncurry; fun_prop))).mono_set (prod_mono e' e)
  have := integral_integral_swap i
  simp only [shiftV fp, e2] at this
  simpa [e1] using this.symm
end RootExchangeData
theorem step {C' : Subgroup H} {p' : H → AdelicRowVector K ι} {x : AdelicRowVector K ι → H} (h : RootExchangeData Γ C D ψ p y) (h' : RootExchangeData Γ C' D ψ p' x)
    (hΦ : Continuous Φ) (hi : ∀ γ ∈ Γ, ∀ g, Φ (γ * g) = Φ g) {ν : Measure C} {E} (q : IsQ Γ C ν E)
    {ν' : Measure C'} {E'} (q' : IsQ Γ C' ν' E') (e : (ι → K) ≃ (ι → K))
    (hc : ∀ ξ t, ∃ d ∈ D, x (rv ξ) * y t = d * (y t * x (rv ξ)) ∧ ψ d = χK K (rv (e ξ) ⬝ᵥ t)) (g : H)
    (hs : HasCompactSupport fun s => co ψ Φ ν E (x s * g)) :
    co ψ Φ ν' E' g = ∫ s, co ψ Φ ν E (x s * g) ∂μV K ι := by
  obtain ⟨l, B, r⟩ := h.exD q
  have := h.clD.locallyCompactSpace
  simp only [h.split hΦ hi r q] at hs ⊢
  rw [h'.split hΦ hi r q']
  refine heis (co_cont r h.ψc hΦ) h'.yc h.yc h'.ya h.y0 (h.per hi r) e (fun ξ t g => ?_) g hs
  obtain ⟨d, h1, h2, h3⟩ := hc ξ t
  rw [← h.coD hi r h1, ← mul_assoc (y t), ← mul_assoc d, ← h2, mul_assoc, h'.coΓ hi r (h'.yr _) (h'.ym _), h3, mul_comm]
theorem iter {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [MeasurableSpace V]
    (μ : Measure V) [SigmaFinite μ] : ∀ (j : ℕ) (u : ℕ → (Fin j → V) → ℂ), Integrable (u 0) (Measure.pi fun _ => μ) →
    HasCompactSupport (u 0) → (∀ (k : Fin j) x, HasCompactSupport (fun s => u k (x + Pi.single k s)) →
      u (k + 1) x = ∫ s, u k (x + Pi.single k s) ∂μ) → u j 0 = ∫ x, u 0 x ∂Measure.pi fun _ => μ := by
  intro j
  induction j with
  | zero => intro u _ _ _; rw [integral_unique]; simp [Subsingleton.elim (default : Fin 0 → V) 0, Measure.real, Measure.pi_univ]
  | succ j ih =>
    intro u i c h
    have m := (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => μ) 0).symm
    have e0 : ∀ (s : V) (x : Fin j → V), (Fin.cons 0 x + Pi.single 0 s : Fin (j + 1) → V) = Fin.cons s x := fun s x => by
      funext a; cases a using Fin.cases <;> simp
    have e1 : ∀ (k : Fin j) (s : V) (x : Fin j → V), (Fin.cons 0 x + Pi.single k.succ s : Fin (j + 1) → V) =
        Fin.cons 0 (x + Pi.single k s) := fun k s x => by
      funext a; cases a using Fin.cases <;> simp [Pi.single_apply, (Fin.succ_ne_zero _).symm]
    have e2 : ∀ z, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => V) 0).symm z = Fin.cons z.1 z.2 := fun z => by
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    have e3 : ∀ x, u 1 (Fin.cons 0 x) = ∫ s, u 0 (Fin.cons s x) ∂μ := fun x => by
      have := h 0 (Fin.cons 0 x)
      simp only [e0] at this
      refine this (.intro (c.image (continuous_apply 0)) fun s hs => image_eq_zero_of_notMem_tsupport fun a => hs ⟨_, a, rfl⟩)
    have i' : Integrable (fun z : V × (Fin j → V) => u 0 (Fin.cons z.1 z.2)) (μ.prod (Measure.pi fun _ => μ)) := by
      simpa only [Function.comp_def, e2] using m.integrable_comp_of_integrable i
    have := ih (fun k x => u (k + 1) (Fin.cons 0 x)) (by simpa only [zero_add, e3] using i'.integral_prod_right)
      (.intro (c.image (f := Fin.tail) (by unfold Fin.tail; fun_prop)) fun x hx => by
        rw [zero_add, e3, integral_eq_zero_of_ae (.of_forall fun s => image_eq_zero_of_notMem_tsupport fun a => hx ⟨_, a, rfl⟩)])
      fun k x hs => by simpa only [e1, Fin.val_succ] using h k.succ (Fin.cons 0 x) (by simpa only [e1, Fin.val_succ] using hs)
    rw [← m.integral_comp' , integral_prod_symm _ (by simpa only [e2] using i')]
    simp only [zero_add, e3, e2] at this ⊢
    rw [← this]; congr 1; funext a; cases a using Fin.cases <;> rfl
end RankinSelbergTheory.RootExchange₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RootExchange₂
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.MirabolicRankinSelberg CellEstimates.MirabolicSeriesAndConstantTerms LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG adelicEmbedding_rational_eq_map)
variable {K : Type} [Field K] [NumberField K] {m n j : ℕ} {χ : AddChar (AdeleRingProduct K) ℂ} {Φ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m → ℂ}
variable (K m n) in
abbrev RootExchangeRadical (k : ℕ) := adelicUnipotentRadicalGL₂ m K (wk m n k)
def ψ (χ : AddChar (AdeleRingProduct K) ℂ) (u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m) : ℂ := conj (χ (sA u))
theorem det_columnUnipotent_eq_one {A : Type} [CommRing A] {c} (h : c < m) (u : Fin c → A) : (xk h u).val.det = 1 :=
  Rad.det (wt := fun a => -(a.val : ℤ)) fun a b l => uniT_xk h u a b (by simpa using l)
theorem det_lw₂ {A : Type} [CommRing A] (h : n ≤ m) (x : Matrix (Fin j) (Fin n) A) : (lw h x).val.det = 1 :=
  Rad.det (wt := fun a => if a.val < n then 0 else 1) fun a b l => by
    rw [lowerUnipotent_val₃, Matrix.add_apply, lowerBlockMatrix_apply, dif_neg, add_zero]
    rintro ⟨h1, h2, -⟩
    simp [h1, h2.not_gt] at l
def Y (c : Fin m) (t : AdelicRowVector K (Fin n)) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m := mk1 (yk c t) (det_columnUnipotent_eq_one _ _)
def LowerUnipotentElement (h : n ≤ m) (x : Fin j → AdelicRowVector K (Fin n)) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m := mk1 (lw h (of x)) (det_lw₂ _ _)
theorem jH_Y_eq_yk (c : Fin m) (t : AdelicRowVector K (Fin n)) : jH (Y c t) = yk c t := jH_mk1_eq_self _ _
theorem jH_LW_eq_lw (h : n ≤ m) (x : Fin j → AdelicRowVector K (Fin n)) : jH (LowerUnipotentElement h x) = lw h (of x) := jH_mk1_eq_self _ _
theorem lowerUnipotentElement_add (h : n ≤ m) (x y : Fin j → AdelicRowVector K (Fin n)) : LowerUnipotentElement h (x + y) = LowerUnipotentElement h x * LowerUnipotentElement h y := adelicGL_embedding_injective (by
  rw [map_mul, jH_LW_eq_lw, jH_LW_eq_lw, jH_LW_eq_lw, ← lowerUnipotent_add₃]; rfl)
theorem continuous_LW₂ (h : n ≤ m) : Continuous (LowerUnipotentElement h : (Fin j → AdelicRowVector K (Fin n)) → _) :=
  isClosedEmbedding_jH.isInducing.continuous_iff.2 ((continuous_lw_adelic h).congr fun x => (jH_LW_eq_lw h x).symm)
theorem LW_val_eq_block (h : n ≤ m) (x : Fin j → AdelicRowVector K (Fin n)) : (LowerUnipotentElement h x).1 = adelicBlockElement m 1 x := isClosedEmbedding_jG.injective (by
  rw [jG_block_eq_emb_mul_lw h, map_one, map_one, one_mul]; exact jH_LW_eq_lw h x)
theorem lowerUnipotentElement_zero (h : n ≤ m) : LowerUnipotentElement h (0 : Fin j → AdelicRowVector K (Fin n)) = 1 :=
  mul_eq_left.1 ((lowerUnipotentElement_add h 0 0).symm.trans (by rw [add_zero]))
theorem Y_add (c : Fin m) (s t : AdelicRowVector K (Fin n)) : Y c (s + t) = Y c s * Y c t := adelicGL_embedding_injective (by
  rw [map_mul, jH_Y_eq_yk, jH_Y_eq_yk, jH_Y_eq_yk, yk_map_add])
theorem Y_cont {c : Fin m} (h : n ≤ c) : Continuous (Y c : AdelicRowVector K (Fin n) → _) := by
  have k : Continuous fun t : AdelicRowVector K (Fin n) => (yk c t).val := continuous_matrix fun a b => by
    simp only [yk_apply h]; split_ifs <;> fun_prop
  refine isClosedEmbedding_jH.isInducing.continuous_iff.2 (Continuous.congr (f := yk c) (Units.continuous_iff.2 ⟨k, ?_⟩)
    fun x => (jH_Y_eq_yk c x).symm)
  simp only [yk, columnUnipotent_inv, ← mulVec_neg]; exact k.comp continuous_neg
theorem ψ_cont (h : IsNondegenerateAdeleCharacter χ) : Continuous (ψ χ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m → ℂ) := Complex.continuous_conj.comp (h.cont.comp sA_cont)
theorem sA_CC {k} {u v} (hu : u ∈ RootExchangeRadical K m n k) (hv : v ∈ RootExchangeRadical K m n k) : sA (u * v) = sA u + sA v := by
  rw [sA, map_mul]; exact sup_add (mem_adelicUnipotentRadicalGL.1 hu) (mem_adelicUnipotentRadicalGL.1 hv)
theorem ψ_mul (k) : ∀ u ∈ RootExchangeRadical K m n k, ∀ v ∈ RootExchangeRadical K m n k, ψ χ (u * v) = ψ χ u * ψ χ v := fun u hu v hv => by
  rw [ψ, sA_CC hu hv, AddChar.map_add_eq_mul, map_mul]; rfl
theorem ψ_rat (h : IsNondegenerateAdeleCharacter χ) : ∀ γ ∈ Γ1 K (Fin m), ψ χ γ = 1 := fun γ a => by
  obtain ⟨δ, rfl⟩ := mem_ΓL.1 a
  rw [ψ, sA_rat, h.rat, map_one]
theorem entry_mul_eq_add_of_mem_radical {wt} {u v} (hu : u ∈ adelicUnipotentRadicalGL₂ m K wt) (hv : v ∈ adelicUnipotentRadicalGL₂ m K wt) {a b} (h : a ≠ b) (l : wt a ≤ wt b + 1) :
    en (u * v) a b = en u a b + en v a b := by
  rw [en, map_mul]; exact rad_add (mem_adelicUnipotentRadicalGL.1 hu) (mem_adelicUnipotentRadicalGL.1 hv) h l
theorem exY (h : IsNondegenerateAdeleCharacter χ) (hn : n ≤ m) {k} {c : Fin m} (hc : c.val = n + k + 1) :
    RootExchangeData (Γ1 K (Fin m)) (RootExchangeRadical K m n k) (RootExchangeRadical K m n k ⊓ RootExchangeRadical K m n (k + 1)) (ψ χ) (fun u a => en u (a.castLE hn) c) (Y c) where
  cl := isClosed_adelicUnipotentRadicalGL _
  ψc := ψ_cont h
  ψm := ψ_mul k
  ψr := ψ_rat h
  pc := continuous_pi fun _ => continuous_adelicEntry₂ _ _
  pa u hu v hv := funext fun a => have := a.2
    entry_mul_eq_add_of_mem_radical hu hv (by simp [Fin.ext_iff]; omega) (by simp only [wk, Fin.val_castLE]; split_ifs <;> omega)
  pr γ a := by
    obtain ⟨δ, rfl⟩ := mem_ΓL.1 a
    exact ⟨fun a => δ.val (a.castLE hn) c, rfl⟩
  yc := Y_cont (by omega)
  ya := Y_add c
  ym t := mem_adelicUnipotentRadicalGL.2 fun a b l => by
    rw [jH_Y_eq_yk, yk_apply (by omega), dif_neg]
    rintro ⟨h1, rfl⟩
    simp only [wk] at l; split_ifs at l <;> omega
  py t := funext fun a => by rw [en, jH_Y_eq_yk, yk_apply (by omega), dif_pos ⟨a.2, rfl⟩]; rfl
  yr ξ := mem_ΓL.2 ⟨yk c ξ, adelicGL_embedding_injective (by rw [jH_rG_eq_map, jH_Y_eq_yk]; exact map_yk _ (by omega) _)⟩
  ψy t := by
    rw [ψ, sA, sup_zero fun a b e => ?_]; · simp
    rw [jH_Y_eq_yk, yk_apply (by omega), dif_neg (by rintro ⟨h1, rfl⟩; omega), one_apply_ne (by simp [Fin.ext_iff]; omega)]
  mem u := by
    refine and_congr_right fun hu => ⟨fun e => funext fun a => ?_, fun e => mem_adelicUnipotentRadicalGL.2 fun a b l => ?_⟩
    · have := a.2
      rw [en, mem_adelicUnipotentRadicalGL.1 e _ _ (by simp only [wk, Fin.val_castLE]; split_ifs <;> omega),
        one_apply_ne (by simp [Fin.ext_iff]; omega)]; rfl
    · by_cases z : a.val < n ∧ b = c
      · obtain ⟨z, rfl⟩ := z
        rw [one_apply_ne (by simp [Fin.ext_iff]; omega)]; exact congrFun e ⟨a, z⟩
      · refine mem_adelicUnipotentRadicalGL.1 hu a b ?_
        simp only [wk, Fin.ext_iff] at l z ⊢; split_ifs at l ⊢ <;> omega
theorem exX (h : IsNondegenerateAdeleCharacter χ) (hn : n ≤ m) (k : Fin j) {r : Fin m} (hr : r.val = n + k) :
    RootExchangeData (Γ1 K (Fin m)) (RootExchangeRadical K m n (k + 1)) (RootExchangeRadical K m n k ⊓ RootExchangeRadical K m n (k + 1)) (ψ χ) (fun u a => en u r (a.castLE hn))
      fun s => LowerUnipotentElement hn (Pi.single k s) where
  cl := isClosed_adelicUnipotentRadicalGL _
  ψc := ψ_cont h
  ψm := ψ_mul _
  ψr := ψ_rat h
  pc := continuous_pi fun _ => continuous_adelicEntry₂ _ _
  pa u hu v hv := funext fun a => have := a.2
    entry_mul_eq_add_of_mem_radical hu hv (by simp [Fin.ext_iff]; omega) (by simp only [wk, Fin.val_castLE]; split_ifs <;> omega)
  pr γ a := by
    obtain ⟨δ, rfl⟩ := mem_ΓL.1 a
    exact ⟨fun a => δ.val r (a.castLE hn), rfl⟩
  yc := (continuous_LW₂ hn).comp (continuous_single (A := fun _ => AdelicRowVector K (Fin n)) k)
  ya s t := by rw [Pi.single_add, lowerUnipotentElement_add]
  ym t := mem_adelicUnipotentRadicalGL.2 fun a b l => by
    rw [jH_LW_eq_lw, lw_single_apply, dif_neg]
    rintro ⟨h1, h2⟩
    simp only [wk] at l; split_ifs at l <;> omega
  py t := funext fun a => by rw [en, jH_LW_eq_lw, lw_single_apply, dif_pos ⟨hr, a.2⟩]; rfl
  yr ξ := mem_ΓL.2 ⟨lw hn (of (Pi.single k ξ : Fin j → Fin n → K)), adelicGL_embedding_injective (by
    rw [jH_rG_eq_map, jH_LW_eq_lw]; refine (map_lw _ hn _).trans (congrArg (fun x => lw hn (of x)) (funext fun a => funext fun b => ?_))
    by_cases e : a = k <;> simp [e, rv])⟩
  ψy t := by
    rw [ψ, sA, sup_zero fun a b e => ?_]; · simp
    rw [jH_LW_eq_lw, lw_single_apply, dif_neg (by omega), one_apply_ne (by simp [Fin.ext_iff]; omega)]
  mem u := by
    refine and_comm.trans (and_congr_right fun hu => ⟨fun e => funext fun a => ?_, fun e => mem_adelicUnipotentRadicalGL.2 fun a b l => ?_⟩)
    · have := a.2
      rw [en, mem_adelicUnipotentRadicalGL.1 e _ _ (by simp only [wk, Fin.val_castLE]; split_ifs <;> omega),
        one_apply_ne (by simp [Fin.ext_iff]; omega)]; rfl
    · by_cases z : a = r ∧ b.val < n
      · obtain ⟨rfl, z⟩ := z
        rw [one_apply_ne (by simp [Fin.ext_iff]; omega)]; exact congrFun e ⟨b, z⟩
      · refine mem_adelicUnipotentRadicalGL.1 hu a b ?_
        simp only [wk, Fin.ext_iff] at l z ⊢; split_ifs at l ⊢ <;> omega
variable (K m n) in
def νC (k : ℕ) : Measure (RootExchangeRadical K m n k) := (quot (F := K) (wk m n k)).choose
variable (K m n) in
def RootExchangeFundamentalDomain (k : ℕ) : Set (RootExchangeRadical K m n k) := (quot (F := K) (wk m n k)).choose_spec.choose
theorem qC (k : ℕ) : IsQ (Γ1 K (Fin m)) (RootExchangeRadical K m n k) (νC K m n k) (RootExchangeFundamentalDomain K m n k) :=
  (quot (wk m n k)).choose_spec.choose_spec
variable (n) in
def PartialFourierCoefficient (χ : AddChar (AdeleRingProduct K) ℂ) (Φ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m → ℂ) (k : ℕ) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m → ℂ := co (ψ χ) Φ (νC K m n k) (RootExchangeFundamentalDomain K m n k)
theorem aut' (hΦ : Aut Φ) : ∀ γ ∈ Γ1 K (Fin m), ∀ g, Φ (γ * g) = Φ g := fun γ a g => by
  obtain ⟨δ, rfl⟩ := mem_ΓL.1 a
  exact hΦ.2 _ _
theorem FF_succ_eq_integral (h : IsNondegenerateAdeleCharacter χ) (e : (Fin n → K) ≃ (Fin n → K)) (he : ∀ ξ t, conj (χ (rv ξ ⬝ᵥ t)) = χK K (rv (e ξ) ⬝ᵥ t))
    (hΦ : Aut Φ) (hn : n ≤ m) (hm : m = n + 1 + j) (k : Fin j) (g)
    (hs : HasCompactSupport fun s => PartialFourierCoefficient n χ Φ k (LowerUnipotentElement hn (Pi.single k s) * g)) :
    PartialFourierCoefficient n χ Φ (k + 1) g = ∫ s, PartialFourierCoefficient n χ Φ k (LowerUnipotentElement hn (Pi.single k s) * g) ∂μV K _ := by
  have := k.2
  let c : Fin m := ⟨n + k + 1, by omega⟩
  refine step (exY h hn (c := c) rfl) (exX h hn k (r := ⟨n + k, by omega⟩) rfl) hΦ.1 (aut' hΦ) (qC _) (qC _) e
    (fun ξ t => ?_) g hs
  have r : ∀ i : ℕ, mk1 (xk c.2 (Pi.single ⟨n + k, Nat.lt_succ_self _⟩ (rv ξ ⬝ᵥ t))) (det_columnUnipotent_eq_one _ _) ∈ RootExchangeRadical K m n i := fun i =>
    mem_adelicUnipotentRadicalGL.2 fun a b l => by
      rw [jH_mk1_eq_self, xk_val_eq_xM, xM_apply_eq_dite]
      split_ifs with z
      · simp only [wk, c] at l z
        rw [Pi.single_eq_of_ne (by simp only [ne_eq, Fin.ext_iff]; split_ifs at l <;> omega),
          one_apply_ne (by simp only [ne_eq, Fin.ext_iff]; omega)]
      · rfl
  refine ⟨_, ⟨r _, r _⟩, adelicGL_embedding_injective ?_, ?_⟩
  · simp only [map_mul, jH_LW_eq_lw, jH_Y_eq_yk, jH_mk1_eq_self]; exact comm hn k rfl _ _
  · rw [ψ, sA, jH_mk1_eq_self, supA_xk_eq_dotProduct, single_dotProduct, ← he]; simp [eA, c]
theorem partialFourierCoefficient_zero (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) (g) : PartialFourierCoefficient n χ Φ 0 g = AdelicPartialWhittaker χ (n + 1) Φ g := by
  have := (qC (K := K) (m := m) (n := n) 0).integral_conj (qV (n + 1)) (g := 1) (fun u => by
    simp only [one_mul, inv_one, mul_one, LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL]
    exact forall₂_congr fun a b => imp_congr_left (by simp only [wk, LocalHarmonicAnalysis.Four.wV]; split_ifs <;> omega)) (by simp)
    (f := fun u => Φ (u * g) * conj (χ (sA u))) fun γ a b u c => adelicWhittakerIntegrand_rational_mul h hΦ g γ a b u c
  simp only [one_mul, inv_one, mul_one] at this
  exact this
theorem FF_one_eq_integral_Wk (h : IsNondegenerateAdeleCharacter χ) (e : (Fin n → K) ≃ (Fin n → K)) (he : ∀ ξ t, conj (χ (rv ξ ⬝ᵥ t)) = χK K (rv (e ξ) ⬝ᵥ t))
    (hΦ : Aut Φ) (hn : n ≤ m) (hm : m = n + 1 + j)
    (hs : HasCompactSupport fun x : Fin j → AdelicRowVector K (Fin n) => AdelicPartialWhittaker χ (n + 1) Φ (LowerUnipotentElement hn x)) :
    PartialFourierCoefficient n χ Φ j 1 = ∫ x : Fin j → AdelicRowVector K (Fin n), AdelicPartialWhittaker χ (n + 1) Φ (LowerUnipotentElement hn x) ∂Measure.pi fun _ => μV K _ := by
  have := iter (μV K (Fin n)) j (fun k x => PartialFourierCoefficient n χ Φ k (LowerUnipotentElement hn x)) (by
    simp only [partialFourierCoefficient_zero h hΦ]
    exact ((W_cont h hΦ.1 _).comp (continuous_LW₂ hn)).integrable_of_hasCompactSupport hs) (by simpa only [partialFourierCoefficient_zero h hΦ] using hs)
    fun k x c => by
      simp only [add_comm x, lowerUnipotentElement_add] at c ⊢
      exact FF_succ_eq_integral h e he hΦ hn hm k _ c
  simpa only [partialFourierCoefficient_zero h hΦ, lowerUnipotentElement_zero] using this
theorem vanish (h : IsNondegenerateAdeleCharacter χ) (hΦ : Aut Φ) (h0 : HasVanishingConstantTerms₂ Φ) (hn : n < m) (hW : ∀ γ ∈ rowGrp m n K, AdelicPartialWhittaker χ 1 Φ (rG γ) = 0) :
    ∀ k ≤ n, ∀ γ ∈ rowGrp m n K, AdelicPartialWhittaker χ (k + 1) Φ (rG γ) = 0 := fun k => by
  induction k with
  | zero => exact fun _ => hW
  | succ k ih =>
    intro hk γ hγ
    let b : Fin m := ⟨k, by omega⟩
    let c : Fin m := ⟨k + 1, by omega⟩
    have hbc : (c : ℕ) = b + 1 := rfl
    refine (adelicPartialWhittaker_column_zero (b := b) (c := c) _).symm.trans (inj h (qV c) (isRationalAdditiveSurjection_columnCoord hbc) (periodic_adelicPartialWhittaker_column h hΦ hbc _) (fun ξ => ?_) 0)
    by_cases e : ξ = 0
    · exact e ▸ fourierCoeff_zero_of_vanishingConstantTerms h hΦ h0 hbc _
    · obtain ⟨δ, a, rfl⟩ := LocalHarmonicAnalysis.Four.row_surj hbc e
      refine (fourierCoeff_row_eq_adelicPartialWhittaker h hΦ hbc a _).trans ?_
      rw [← map_mul]
      exact ih (by omega) _ (mul_mem (show δ ∈ rowGrp m n K from fun x y l => a x y (hk.trans l)) hγ)
end RankinSelbergTheory.RootExchange₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RootExchange₂
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.MirabolicRankinSelberg CellEstimates.MirabolicSeriesAndConstantTerms LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG adelicEmbedding_rational_eq_map)
variable {K : Type} [Field K] [NumberField K] {m n j : ℕ} {χ χ' : AddChar (AdeleRingProduct K) ℂ}
instance : BorelSpace (Fin j → AdelicRowVector K (Fin n)) := inferInstance
instance : SecondCountableTopology (Fin j → AdelicRowVector K (Fin n)) := inferInstance
instance : LocallyCompactSpace (Fin j → AdelicRowVector K (Fin n)) := inferInstance
instance (l : Measure (Fin j → AdelicRowVector K (Fin n))) [l.IsAddHaarMeasure] : SigmaFinite l := inferInstance
def iT1 : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m →* LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m := (inverseTransposeHom₃.comp (AutomorphicRepresentationsGL.G1 K _).subtype).codRestrict _ fun g => AutomorphicRepresentationsGL.mem_normOneSubgroup.2 (by
  have := absDet_adelicInvTranspose g.1
  rw [show ad g.1 = 1 from AutomorphicRepresentationsGL.mem_normOneSubgroup.1 g.2, inv_one] at this; exact this)
variable (n) in
def τ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m →* LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m := (MulAut.conj (rG (wm K m n))).toMonoidHom.comp iT1
theorem τ_val (g : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m) : (τ n g).1 = rationalToAdelicGL₄ K _ (wm K m n) * iT g.1 * (rationalToAdelicGL₄ K _ (wm K m n))⁻¹ := rfl
theorem iT_ratG_wm_eq_inv (h : n ≤ m) : iT (rationalToAdelicGL₄ K _ (wm K m n)) = (rationalToAdelicGL₄ K _ (wm K m n))⁻¹ := isClosedEmbedding_jG.injective (by
  rw [toAdelicGL_invTranspose, map_inv, jG_ratG_wm h, invTranspose_weylElement h])
theorem τ_τ (h : n ≤ m) (g : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m) : τ n (τ n g) = g := Subtype.ext (by
  simp only [τ_val, adelicInvTranspose_mul, adelicInvTranspose_inv, adelicInvTranspose_adelicInvTranspose, iT_ratG_wm_eq_inv h]; group)
theorem τ_cont : Continuous (τ n : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m → _) :=
  ((continuous_const.mul (continuous_adelicInvTranspose.comp continuous_subtype_val)).mul continuous_const).subtype_mk _
theorem τ_ap (h : n ≤ m) (g : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m) (a b) : (jH (τ n g)).val a b = (jH g⁻¹).val (sg h b) (sg h a) := by
  show (jG (τ n g).1).val a b = _
  rw [τ_val, map_mul, map_mul, map_inv, jG_ratG_wm h, wm_conj_apply h, toAdelicGL_invTranspose, map_inv]; rfl
theorem τ_rad (h : n ≤ m) {wt wt'} (hw : ∀ a b, wt' a ≤ wt' b → wt (sg h b) ≤ wt (sg h a)) {u} (hu : u ∈ adelicUnipotentRadicalGL₂ m K wt) :
    τ n u ∈ adelicUnipotentRadicalGL₂ m K wt' := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL.2 fun a b l => by
  rw [τ_ap h, LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL.1 (inv_mem hu) _ _ (hw a b l)]; simp [one_apply, eq_comm]
theorem τ_Γ {u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m} (hu : u ∈ Γ1 K (Fin m)) : τ n u ∈ Γ1 K (Fin m) := by
  obtain ⟨δ, rfl⟩ := mem_ΓL.1 hu
  exact mem_ΓL.2 ⟨wm K m n * rationalInverseTranspose δ * (wm K m n)⁻¹, Subtype.ext (by
    rw [τ_val, show (rG δ).1 = rationalToAdelicGL₄ K _ δ from rfl, iT_ratG, ← map_inv, ← map_mul, ← map_mul]; rfl)⟩
def τE (h : n ≤ m) (hm : m = n + 1 + j) : RootExchangeRadical K m n j ≃ₜ* AdelicColumnRadical m K (n + 1) where
  toFun u := ⟨τ n u.1, τ_rad h (fun a b l => by
    have := a.2; have := b.2; simp only [wk, LocalHarmonicAnalysis.Four.wV, tailReversal_val] at l ⊢; split_ifs <;> omega) u.2⟩
  invFun u := ⟨τ n u.1, τ_rad h (fun a b l => by
    have := a.2; have := b.2; simp only [wk, LocalHarmonicAnalysis.Four.wV, tailReversal_val] at l ⊢; split_ifs at l ⊢ <;> omega) u.2⟩
  left_inv u := Subtype.ext (τ_τ h _)
  right_inv u := Subtype.ext (τ_τ h _)
  map_mul' u v := Subtype.ext (map_mul (τ n) _ _)
  continuous_toFun := (τ_cont.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (τ_cont.comp continuous_subtype_val).subtype_mk _
theorem sA_τ (h : n ≤ m) (hm : m = n + 1 + j) {u} (hu : u ∈ RootExchangeRadical K m n j) : sA (τ n u) = -sA u := by
  have e := sA_CC (inv_mem hu) hu
  rw [inv_mul_cancel, sA_one] at e
  rw [← eq_neg_of_add_eq_zero_left e.symm, sA, sA, ← superdiagonalSum_transpose_perm h hm (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL.1 (inv_mem hu))]
  exact congrArg _ (Matrix.ext (τ_ap h u))
theorem aut_res {φ : G K m → ℂ} (h : Au φ) (g) : Aut (res1 (rt g φ)) :=
  ⟨h.cont.comp (continuous_subtype_val.mul continuous_const), fun γ x => by
    show φ (rationalToAdelicGL₄ K _ γ * x.1 * g) = φ (x.1 * g)
    rw [mul_assoc, h.inv]⟩
theorem Wk_res1_rt (k) (φ : G K m → ℂ) (g) (y : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m) : AdelicPartialWhittaker χ k (res1 (rt g φ)) y = PartialWhittakerCoefficient χ k φ (y.1 * g) := by
  simp only [PartialWhittakerCoefficient, AdelicPartialWhittaker, ← mul_assoc]; rfl
theorem partialFourierCoefficient_top (h : IsNondegenerateAdeleCharacter χ) (hχ : ∀ x, χ (-x) = χ' x) (hn : n ≤ m) (hm : m = n + 1 + j) {φ : G K m → ℂ} (hφ : Au φ) (g : G K n) :
    PartialFourierCoefficient n χ' (res1 (rt (em hn g) (du n φ))) j 1 = PartialWhittakerCoefficient χ (n + 1) φ (em hn (iT g)) := by
  have q := (qC (K := K) (m := m) (n := n) j).iso (Γ' := Γ1 K (Fin m)) (τE hn hm) fun u =>
    ⟨τ_Γ, fun e => τ_τ hn u.1 ▸ τ_Γ e⟩
  rw [WK_eq_Wk_res1_rt, AdelicPartialWhittaker, (qV _).integral_eq q fun γ a u => adelicWhittakerIntegrand_rational_mul h (aut_res hφ _) 1 _ a γ.2 _ u.2]
  refine .trans ?_ (integral_transport (τE hn hm).toHomeomorph _).symm
  refine integral_congr_ae (.of_forall fun u => ?_)
  show φ (iT (u.1.1 * 1 * em hn g * rationalToAdelicGL₄ K _ (wm K m n))) * conj (χ' (sA u.1)) =
    φ ((τ n u.1).1 * 1 * em hn (iT g)) * conj (χ (sA (τ n u.1)))
  have e : rationalToAdelicGL₄ K _ (wm K m n) * em hn (iT g) * (rationalToAdelicGL₄ K _ (wm K m n))⁻¹ = em hn (iT g) := isClosedEmbedding_jG.injective (by
    rw [map_mul, map_mul, map_inv, jG_ratG_wm hn, toAdelicGL_blockEmbedding_eq, wm_conj_emb hn])
  rw [sA_τ hn hm u.2, hχ, τ_val, ← hφ.inv (wm K m n), adelicInvTranspose_mul, adelicInvTranspose_mul, mul_one, iT_em_comm, iT_ratG_wm_eq_inv hn]
  congr 2
  have e2 := eq_mul_of_mul_inv_eq e
  rw [mul_one, mul_assoc, mul_assoc, mul_assoc]; congr 2
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, e]
theorem ps_b (b : Bool) : IsNondegenerateAdeleCharacter (χb K b) := by
  cases b
  · exact ⟨psK.cont.comp continuous_neg, fun x => psK.nrm (-x), fun q => by
      show χK K (-_) = 1; rw [← map_neg, psK.rat], fun x h => psK.nd x fun y => by
        have := h (-y); rwa [neg_mul, show χb K false = (χK K)⁻¹ from rfl, AddChar.inv_apply, neg_neg] at this⟩
  · exact psK
theorem neg_b (b : Bool) (x) : χb K b (-x) = χb K (!b) x := by
  cases b
  · exact congrArg (χK K) (neg_neg x)
  · rfl
theorem ex_e (b : Bool) : ∃ e : (Fin n → K) ≃ (Fin n → K), ∀ ξ t, conj (χb K b (rv ξ ⬝ᵥ t)) = χK K (rv (e ξ) ⬝ᵥ t) := by
  cases b
  · exact ⟨.refl _, fun ξ t => by rw [← (ps_b _).neg, neg_b]; rfl⟩
  · exact ⟨.neg _, fun ξ t => by rw [← (ps_b _).neg, Equiv.neg_apply, rv_map_neg, neg_dotProduct]; rfl⟩
theorem van (h : IsNondegenerateAdeleCharacter χ) (hn : n < m) (h0 : 0 < n) {φ : G K m → ℂ} (hφ : Cu φ) {x : Fin j → AdelicRowVector K (Fin n)}
    (hx : ∀ g, PartialWhittakerCoefficient χ 1 φ (adelicBlockElement m g x) = 0) (g) : PartialWhittakerCoefficient χ (n + 1) φ (adelicBlockElement m g x) = 0 := by
  have a := aut_res hφ.toAu (adelicBlockElement m g x)
  have := vanish h a (hφ.cuspidalTranslate _) hn (fun γ hγ => by
    obtain ⟨δ, u, hu, rfl⟩ := row_dec hn.le hγ
    rw [map_mul, W_N h a (k' := n) (mem_adelicColumnRadical.2 fun a b l => by
      rw [jH_rG_eq_map]; show φK K (u.val a b) = _; rw [hu a b l]; split_ifs <;> simp), Wk_res1_rt]
    rw [show (rG (emb hn.le δ)).1 = rationalToAdelicGL₄ K _ (emb hn.le δ) from rfl, ← em_rat, blockEmbedding_mul_adelicBlockElement, hx]) n le_rfl 1 (one_mem _)
  rwa [map_one, ← WK_eq_Wk_res1_rt] at this
theorem int_rows (f : (Fin j → AdelicRowVector K (Fin n)) → ℂ) (g : G K n) :
    ∫ x, f (fun a => act (x a) g) ∂(Measure.pi fun _ => μV K _) = ((ad g : ℂ)⁻¹) ^ j * ∫ x, f x ∂(Measure.pi fun _ => μV K _) := by
  let E : AdelicRowVector K (Fin n) ≃ₜ AdelicRowVector K (Fin n) := ⟨⟨fun x => act x g, fun x => act x g⁻¹, fun x => act_inv x g, fun x => act_inv' x g⟩,
    act_cont continuous_id continuous_const, act_cont continuous_id continuous_const⟩
  have p := (inv_pos.2 (ad_pos g)).le
  have e : (μV K (Fin n)).map E = ENNReal.ofReal (ad g)⁻¹ • μV K _ := by
    have : (μV K (Fin n)).Regular := inferInstance
    have := Measure.Regular.map (μ := μV K (Fin n)) E
    have := Measure.Regular.smul (μ := μV K (Fin n)) (x := ENNReal.ofReal (ad g)⁻¹) ENNReal.ofReal_ne_top
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    have := int_act (fun x => (f x : ℂ)) g
    rw [integral_complex_ofReal, integral_complex_ofReal] at this
    rw [E.measurableEmbedding.integral_map, integral_smul_measure, ENNReal.toReal_ofReal p, smul_eq_mul]
    exact_mod_cast this
  have e2 : (Measure.pi fun _ : Fin j => μV K (Fin n)).map (Homeomorph.piCongrRight fun _ => E) =
      ENNReal.ofReal (ad g)⁻¹ ^ j • Measure.pi fun _ => μV K _ := by
    have : SigmaFinite ((μV K (Fin n)).map E) := E.toMeasurableEquiv.sigmaFinite_map
    rw [show ⇑(Homeomorph.piCongrRight fun _ : Fin j => E) = fun x i => E (x i) from rfl,
      Measure.pi_map_pi fun _ => E.measurable.aemeasurable]
    refine Measure.pi_eq fun s hs => ?_
    simp [e, Finset.prod_mul_distrib]
  have := (Homeomorph.piCongrRight fun _ : Fin j => E).measurableEmbedding.integral_map
    (μ := Measure.pi fun _ => μV K _) f
  rw [e2, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal p] at this
  refine this.symm.trans ?_
  simp
def ScInt : Prop := ∀ (K : Type) [Field K] [NumberField K] (m n j : ℕ) (l : Measure (Fin j → AdelicRowVector K (Fin n))) [l.IsAddHaarMeasure]
  (p : (Fin j → AdelicRowVector K (Fin n)) → G K m) (η : (Fin j → AdelicRowVector K (Fin n)) → ℂ) (φ : G K m → ℂ), Continuous p → Continuous η →
  HasCompactSupport η → IsSmoothBoundedCuspidal φ → IsSmoothBoundedCuspidal fun g => ∫ x, φ (g * p x) * η x ∂l
theorem WK_integral (h : IsNondegenerateAdeleCharacter χ) (l : Measure (Fin j → AdelicRowVector K (Fin n))) [l.IsAddHaarMeasure] {p : (Fin j → AdelicRowVector K (Fin n)) → G K m} {η}
    {φ : G K m → ℂ} (hp : Continuous p) (hη : Continuous η) (hs : HasCompactSupport η) (hφ : Continuous φ) (k g) :
    PartialWhittakerCoefficient χ k (fun g => ∫ x, φ (g * p x) * η x ∂l) g = ∫ x, PartialWhittakerCoefficient χ k φ (g * p x) * η x ∂l := by
  have c := ψ_cont (m := m) h
  have := ConstantTermBlocks.SymplecticTransfer.IsQ.swap (qV (F := K) (n := m) k) l (f := fun u x => φ (u.1.1 * (g * p x)) * ψ χ u.1)
    (by unfold Function.uncurry; fun_prop) hη hs
  refine .trans (integral_congr_ae (.of_forall fun u => ?_)) this
  simp only [← integral_mul_const, mul_assoc, mul_comm (η _)]; rfl
theorem rootExchange_of_hypotheses (hI : Inv) (hS : ScInt) : RootExchange₃ := fun K _ _ n j b l h0 hl => by
  let π : Measure (Fin j → AdelicRowVector K (Fin n)) := Measure.pi fun _ => μV K _
  have hn : n < n + 1 + j := by omega
  refine ⟨π.addHaarScalarFactor l, by exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure π l,
    fun φ hφ ⟨Ω, hΩ, h⟩ => ?_⟩
  have sd : IsSmoothBoundedCuspidal (du n φ) := (hI K _ _ (hI K _ _ hφ).1).2.2.1 _
  obtain ⟨η, e1, -, e2, -⟩ := exists_continuous_one_zero_of_isCompact hΩ isClosed_empty (disjoint_empty _)
  have c : Continuous fun x => (η x : ℂ) := by fun_prop
  have s : HasCompactSupport fun x => (η x : ℂ) := e2.comp_left (g := fun r : ℝ => (r : ℂ)) rfl
  have cb := continuous_adelicBlockElement (j := j) hn.le (1 : G K n)
  have W : ∀ k g, (∀ x ∉ Ω, PartialWhittakerCoefficient (χb K !b) k (du n φ) (adelicBlockElement _ g x) = 0) →
      PartialWhittakerCoefficient (χb K !b) k (fun g => ∫ x, du n φ (g * adelicBlockElement _ 1 x) * η x ∂l) (em hn.le g) =
        ∫ x, PartialWhittakerCoefficient (χb K !b) k (du n φ) (adelicBlockElement _ g x) ∂l := fun k g z => by
    rw [WK_integral (ps_b _) l cb c s sd.cont]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [← adelicBlockElement_eq_blockEmbedding_mul]
    by_cases a : x ∈ Ω
    · simp [e1 a]
    · simp [z x a]
  have v : ∀ g, ∀ x ∉ Ω, PartialWhittakerCoefficient (χb K !b) (n + 1) (du n φ) (adelicBlockElement _ g x) = 0 := fun g x a =>
    van (ps_b _) hn h0 sd.toCu (fun g => h g x a) g
  refine ⟨_, hS K _ n j l _ _ _ cb c s sd, fun g => W 1 g (h g), fun g => ?_⟩
  obtain ⟨e, he⟩ := ex_e (K := K) (n := n) (!b)
  have k : ∀ x : Fin j → AdelicRowVector K (Fin n), AdelicPartialWhittaker (χb K !b) (n + 1) (res1 (rt (em hn.le g) (du n φ))) (LowerUnipotentElement hn.le x) =
      PartialWhittakerCoefficient (χb K !b) (n + 1) (du n φ) (adelicBlockElement _ g fun a => act (x a) g) := fun x => by rw [Wk_res1_rt, LW_val_eq_block, adelicBlockElement_mul_blockEmbedding]
  rw [W _ g (v g), ← partialFourierCoefficient_top (ps_b b) (neg_b b) hn.le rfl hφ.toAu, FF_one_eq_integral_Wk (ps_b _) e he (aut_res sd.toAu _) hn.le rfl]
  · simp only [k]
    rw [int_rows fun x => PartialWhittakerCoefficient (χb K !b) (n + 1) (du n φ) (adelicBlockElement _ g x)]
    show _ * ∫ x, _ ∂π = _
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul π l, integral_smul_nnreal_measure]
    rw [Complex.cpow_neg, Complex.cpow_natCast, inv_pow, NNReal.smul_def, Complex.real_smul]; ring
  · refine .intro (hΩ.image (f := fun x a => act (x a) g⁻¹)
      (continuous_pi fun a => act_cont (continuous_apply a) continuous_const)) fun x a => ?_
    rw [k]
    exact v _ _ fun z => a ⟨_, z, funext fun a => act_inv _ _⟩
end RankinSelbergTheory.RootExchange₂
end
end
