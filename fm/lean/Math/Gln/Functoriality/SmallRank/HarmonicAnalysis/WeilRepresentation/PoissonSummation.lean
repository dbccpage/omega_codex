import Gln.Functoriality.SmallRank.AutomorphicForms.FourierExpansion.PartialWhittaker
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ENNReal NNReal ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.PoissonWeilSplitting
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Red LocalHarmonicAnalysis.Four WhittakerFunctionals SymplecticTransfer.AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
abbrev H (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) := Multiplicative (X F S0 n)
instance : MeasurableSpace (H F S0 n) := borel _
instance : BorelSpace (H F S0 n) := ⟨rfl⟩
instance : LocallyCompactSpace (H F S0 n) := inferInstanceAs (LocallyCompactSpace (X F S0 n))
instance : SecondCountableTopology (H F S0 n) := inferInstanceAs (SecondCountableTopology (X F S0 n))
instance : T2Space (H F S0 n) := inferInstanceAs (T2Space (X F S0 n))
def iq (r : Fin n → F) : X F S0 n := fun i => toA F S0 (r i)
def iH : Multiplicative (Fin n → F) →* H F S0 n :=
  AddMonoidHom.toMultiplicative ⟨⟨iq, funext fun _ => map_zero _⟩, fun _ _ => funext fun _ => map_add _ _ _⟩
theorem poisson {χ : AddChar (AA F S0) ℂ} (h : IsNondegenerateAdeleCharacter₂ χ) : ∃ μ : Measure (X F S0 n), μ.IsAddHaarMeasure ∧
    ∀ f : X F S0 n → ℂ, Continuous f → (∀ K, IsCompact K → ∃ u : (Fin n → F) → ℝ, Summable u ∧
      ∀ x ∈ K, ∀ r, ‖f (iq r + x)‖ ≤ u r) → (Summable fun ξ => ∫ x, f x * ch χ ξ x ∂μ) →
      ∑' ξ, ∫ x, f x * ch χ ξ x ∂μ = ∑' r, f (iq r) := by
  let Γ := (iH : _ →* H F S0 n).range
  have inj : Function.Injective (iH : _ → H F S0 n) := fun a b e => funext fun i =>
    (toA F S0).injective (congrFun e i)
  have : Countable (Multiplicative (Fin n → F)) := inferInstanceAs (Countable (Fin n → F))
  have : Countable Γ := (Set.countable_range _).to_subtype
  have : DiscreteTopology Γ := disc_of_inter fun K hK => ((Set.Finite.pi' fun i => F_discrete
    (hK.image (continuous_apply i : Continuous fun x : X F S0 n => x i))).image iH).subset (by
      rintro _ ⟨a, r, rfl⟩; exact ⟨r, fun i => ⟨_, a, rfl⟩, rfl⟩)
  have : LocallyCompactSpace (⊤ : Subgroup (H F S0 n)) := locallyCompactSpace_closed_subgroup (by simp)
  obtain ⟨C, c1, -, -, c3⟩ := cocompact_A (F := F) (S0 := S0)
  let e : (⊤ : Subgroup (H F S0 n)) ≃ₜ X F S0 n := ⟨⟨fun u => u.1, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩,
    continuous_subtype_val, continuous_id.subtype_mk _⟩
  obtain ⟨ν, E, q⟩ := exists_quotient_measure_of_cocompact (Γ := Γ) (U := ⊤) (e.isCompact_preimage.2 (isCompact_univ_pi fun _ => c1)) fun u => by
    choose r hr using fun i => c3 (e u i)
    exact ⟨⟨iH (.ofAdd r), trivial⟩, ⟨_, rfl⟩, fun i _ => by
      have := hr i; rwa [add_comm] at this⟩
  have P : IsRationalAdditiveSurjection₂ Γ ⊤ e := ⟨e.continuous, fun _ _ => rfl, by rintro ⟨_, -⟩ ⟨r, rfl⟩; exact ⟨r, rfl⟩, e.surjective⟩
  have := q.1
  have me := e.measurableEmbedding
  refine ⟨ν.map e, { lt_top_of_isCompact := fun K hK => ?_, map_add_left_eq_self := fun x => ?_
                     open_pos := (e.continuous.isOpenPosMeasure_map e.surjective).open_pos }, fun f fc fb fs => ?_⟩
  · rw [me.map_apply]; exact (e.isCompact_preimage.2 hK).measure_lt_top
  · rw [Measure.map_map (measurable_const_add _) me.measurable]
    conv_rhs => rw [← map_mul_left_eq_self ν (e.symm x), Measure.map_map me.measurable (measurable_const_mul _)]
    rfl
  obtain ⟨K, k1, k2⟩ := q.2.2.2
  obtain ⟨u, u1, u2⟩ := fb _ (k1.image e.continuous)
  let g : X F S0 n → ℂ := fun x => ∑' r, f (iq r + x)
  have gp : Per g := ⟨continuous_iff_continuousAt.2 fun x => by
      obtain ⟨K, k1, k2⟩ := exists_compact_mem_nhds x
      obtain ⟨u, u1, u2⟩ := fb K k1
      exact (continuousOn_tsum (fun r => (by fun_prop : Continuous _).continuousOn) u1
        fun r y hy => u2 y hy r).continuousAt k2, fun a x => by
      simp only [g, ← add_assoc]
      exact (Equiv.addRight a).tsum_eq (fun r => f (iq r + x)) ▸ tsum_congr fun r =>
        congrArg (fun y => f (y + x)) (funext fun i => (map_add _ _ _).symm)⟩
  let eq : (Fin n → F) ≃ Γ.subgroupOf ⊤ := Equiv.ofBijective (fun r => ⟨⟨iH (.ofAdd r), trivial⟩, _, rfl⟩)
    ⟨fun a b k => inj (congrArg (·.1.1) k), fun x => let ⟨r, k⟩ := x.2; ⟨r, Subtype.ext (Subtype.ext k)⟩⟩
  have fin := q.prob
  have bd : ∀ r, ∫⁻ x in E, ‖f (iq r + e x)‖ₑ ∂ν ≤ ENNReal.ofReal (u r) := fun r => by
    refine (lintegral_mono_ae ((ae_restrict_mem₀ q.2.1.nullMeasurableSet).mono fun x hx => ?_)).trans
      (le_of_eq (by rw [lintegral_const, measure_univ, mul_one]))
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (u2 _ ⟨x, k2 hx, rfl⟩ r)
  have u0 : ∀ r, 0 ≤ u r := fun r => by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (q.2.2.1 ▸ one_ne_zero : ν E ≠ 0)
    exact (norm_nonneg _).trans (u2 _ ⟨x, k2 hx, rfl⟩ r)
  have bs : ∑' r, ∫⁻ x in E, ‖f (iq r + e x)‖ₑ ∂ν ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [← ENNReal.ofReal_tsum_of_nonneg u0 u1]; exact ENNReal.ofReal_ne_top) (ENNReal.tsum_le_tsum bd)
  have co : ∀ ξ, ∫ x in E, conj (ch χ ξ (e x)) * g (e x) ∂ν = ∫ x, f x * ch χ (-ξ) x ∂ν.map e := fun ξ => by
    have c := h.continuous_ch₄ (-ξ)
    have i : Integrable (fun x => f (e x) * ch χ (-ξ) (e x)) ν := ⟨(by fun_prop : Continuous _).aestronglyMeasurable, by
      rw [HasFiniteIntegral, q.2.1.lintegral_eq_tsum'', ← eq.tsum_eq]
      simp only [enorm_mul, ← ofReal_norm (ch _ _ _), h.norm_ch₂, ENNReal.ofReal_one, mul_one]
      exact bs.lt_top⟩
    rw [me.integral_map, q.2.1.integral_eq_tsum'' _ i, ← eq.tsum_eq]
    change _ = ∑' r, ∫ x in E, f (iq r + e x) * ch χ (-ξ) (iq r + e x) ∂ν
    rw [← integral_tsum (fun r => (Continuous.aestronglyMeasurable (by fun_prop))) (by
        simp only [enorm_mul, ← ofReal_norm (ch _ _ _), h.norm_ch₂, ENNReal.ofReal_one, mul_one]; exact bs)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [g, ← h.ch_neg_eq_conj, ← tsum_mul_left]
    exact tsum_congr fun r => by
      rw [mul_comm]; exact congrArg _ ((h.per (-ξ)).2 r (e x)).symm
  have := inversion h q P gp (by simp only [co]; exact (Equiv.neg _).summable_iff.2 fs)
  simp only [co] at this
  rw [← (Equiv.neg _).tsum_eq]
  simpa [g] using this.tsum_eq
variable {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
variable (C M) in
def wH : AdelicMetaplecticGroup C M := ((fun w => (C.re w).wt, fun v => (C.fin v).wt), ⟨(wSp n _, fun v => (M v).wt),
  mem_Ghf.2 ⟨fun v => by rw [Mp.proj_weylLift, spMap_wSp], (GlobalWeilRepresentation.ae_good ψ).mono fun v h => GlobalWeilRepresentation.wt_s (M v) h⟩⟩)
theorem projection_weylLift_eq_weylElement : prH C M (wH C M) = ιG S0 (wSp n F) :=
  Prod.ext (Prod.ext (funext fun w => ((C.re w).proj_weylLift).trans (spMap_wSp _).symm)
    (funext fun v => ((C.fin v).proj_weylLift).trans (spMap_wSp _).symm)) (spMap_wSp _).symm
def semilocalDualCharacter (ψ : GlobalAddCharacter F S0) (T : Finset (Pf F S0)) (ξ : Fin n → F) (y : Y n T) : ℂ :=
  (∏ w, ψ.re w (y.1 w ⬝ᵥ fun i => re w (ξ i))) * ((∏ v, (ψ.ψS v (y.2.1 v ⬝ᵥ fun i => toV v.1 (ξ i)) : ℂ)) *
    ∏ v : T, (ψ.loc v (y.2.2 v ⬝ᵥ fun i => toV v.1.1 (ξ i)) : ℂ))
theorem GT_int (ΦR : SR F S0 n) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1) (T : Finset (Pf F S0)) (ξ : Fin n → F) :
    ∫ y, ProductTestFunction₂ ΦR Φ T y * semilocalDualCharacter ψ T ξ y ∂productVectorMeasure n T = (∏ w, ∫ y, ΦR.1 w y * ψ.re w (y ⬝ᵥ fun i => re w (ξ i))) *
      ((∏ v, ∫ y, (ΦR.2 v).1 y * (ψ.ψS v (y ⬝ᵥ fun i => toV v.1 (ξ i)) : ℂ) ∂integralVectorHaar n v.1) *
      ∏ v : T, ∫ y, (Φ v).1 y * (ψ.loc v (y ⬝ᵥ fun i => toV v.1.1 (ξ i)) : ℂ) ∂integralVectorHaar n v.1.1) := by
  have e : ∀ y : Y n T, ProductTestFunction₂ ΦR Φ T y * semilocalDualCharacter ψ T ξ y = (∏ w, ΦR.1 w (y.1 w) * ψ.re w (y.1 w ⬝ᵥ fun i => re w (ξ i))) *
      ((∏ v, (ΦR.2 v).1 (y.2.1 v) * (ψ.ψS v (y.2.1 v ⬝ᵥ fun i => toV v.1 (ξ i)) : ℂ)) *
      ∏ v : T, (Φ v).1 (y.2.2 v) * (ψ.loc v (y.2.2 v ⬝ᵥ fun i => toV v.1.1 (ξ i)) : ℂ)) := fun y => by
    rw [ProductTestFunction₂, semilocalDualCharacter, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
  rw [funext e, productVectorMeasure, integral_prod_mul (f := fun y : InfinitePlace F → Fin n → ℝ => ∏ w, ΦR.1 w (y w) * ψ.re w (y w ⬝ᵥ fun i => re w (ξ i)))
    (g := fun y : (∀ v : S0, Fin n → Fv F v.1) × ∀ v : T, Fin n → Fv F v.1.1 =>
      (∏ v, (ΦR.2 v).1 (y.1 v) * (ψ.ψS v (y.1 v ⬝ᵥ fun i => toV v.1 (ξ i)) : ℂ)) *
      ∏ v : T, (Φ v).1 (y.2 v) * (ψ.loc v (y.2 v ⬝ᵥ fun i => toV v.1.1 (ξ i)) : ℂ)),
    integral_prod_mul (f := fun y : ∀ v : S0, Fin n → Fv F v.1 =>
      ∏ v, (ΦR.2 v).1 (y v) * (ψ.ψS v (y v ⬝ᵥ fun i => toV v.1 (ξ i)) : ℂ))
      (g := fun y : ∀ v : T, Fin n → Fv F v.1.1 => ∏ v : T, (Φ v).1 (y v) * (ψ.loc v (y v ⬝ᵥ fun i => toV v.1.1 (ξ i)) : ℂ)),
    integral_fintype_prod_eq_prod (f := fun w y => ΦR.1 w y * ψ.re w (y ⬝ᵥ fun i => re w (ξ i))),
    integral_fintype_prod_eq_prod (f := fun (v : S0) y => (ΦR.2 v).1 y * (ψ.ψS v (y ⬝ᵥ fun i => toV v.1 (ξ i)) : ℂ)),
    integral_fintype_prod_eq_prod (f := fun (v : T) y => (Φ v).1 y * (ψ.loc v (y ⬝ᵥ fun i => toV v.1.1 (ξ i)) : ℂ))]
variable (C M) in
def gam : ℂ := (∏ w, (C.re w).γ0) * ((∏ v, (C.fin v).γ0) * ∏ᶠ v, (M v).γ0)
theorem gam_ne : gam C M ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => (C.re w).γ0_ne) (mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun w _ => (C.fin w).γ0_ne) (finprod_induction (· ≠ 0) one_ne_zero
      (fun _ _ => mul_ne_zero) fun v => (M v).γ0_ne))
theorem key {μ : Measure (X F S0 n)} {c : ℝ≥0} (c1 : ((c : ℝ) : ℂ) ≠ 0)
    (hc : ∀ T : Finset (Pf F S0), (μ.restrict (IntegralOutsideVectors n T)).map (pT T) = c • productVectorMeasure n T)
    (ΦR : SR F S0 n) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1) (hΦ : IsPureSchwartzTensor Φ) (ξ) :
    fA (fun w => (C.re w).ω (C.re w).wt (ΦR.1 w), fun v => (C.fin v).ω (C.fin v).wt (ΦR.2 v))
      (fun v => (M v).ω (M v).wt (Φ v)) (iq ξ) = gam C M / c * ∫ x, fA ΦR Φ x * ch (x1psi0 ψ) ξ x ∂μ := by
  classical
  have g1 : ∀ᶠ v in cofinite, (M v).γ0 = 1 := (GlobalWeilRepresentation.ae_good ψ).mono fun v h => ((M v).good h).2.1
  obtain ⟨T, hT⟩ : ∃ T : Finset (Pf F S0), ∀ v ∉ T, ((Φ v).1 = integralVectorIndicator n v.1 ∧ (M v).γ0 = 1) ∧
      (M v).ω (M v).wt (Φ v) = Φ v ∧ ∀ i, ‖toV v.1 (ξ i)‖ ≤ 1 :=
    ⟨(eventually_cofinite.1 ((hΦ.and g1).and ((ω_pure hΦ (wH C M)).and
      (eventually_all.2 fun i => eventually_norm_finiteAdeleEval_le_one (toFiniteAdelesAway F S0 (ξ i)))))).toFinset, fun v hv => not_not.1 fun k => hv ((Set.Finite.mem_toFinset _).2 k)⟩
  let χ : Y n T → ℂ := semilocalDualCharacter ψ T ξ
  have e1 : ∀ x ∈ IntegralOutsideVectors n T, ch (x1psi0 ψ) ξ x = χ (pT T x) := fun x hx => by
    change ψ.rr _ * ψ.af _ = _
    rw [GlobalAddCharacter.af, GlobalWeilRepresentation.fp_eq T fun v hv => by
      rw [ψ.loc_triv]; · rfl
      rw [Prod.snd_sum, map_sum]
      exact norm_sum_le_of_le_local _ _ zero_le_one fun i _ => by
        rw [Prod.snd_mul, map_mul, norm_mul]; exact mul_le_one₀ ((hT v hv).2.2 i) (norm_nonneg _) (hx i v hv),
      GlobalAddCharacter.rr, mul_assoc]
    simp only [χ, semilocalDualCharacter, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, map_sum, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
      map_mul, dotProduct, mul_comm (_ : ℝ), mul_comm (_ : Fv F _)]
    rfl
  have χc : Continuous χ := (continuous_finsetProd _ fun w _ => by unfold GlobalAddCharacter.re; fun_prop).mul
    ((continuous_finsetProd _ fun v _ => continuous_subtype_val.comp ((ψ.cont v).comp (by fun_prop))).mul
      (continuous_finsetProd _ fun v _ => continuous_subtype_val.comp ((ψ.loc_cont v).comp (by fun_prop))))
  have e2 : ∫ x, fA ΦR Φ x * ch (x1psi0 ψ) ξ x ∂μ = (c : ℝ) * ∫ y, ProductTestFunction₂ ΦR Φ T y * χ y ∂productVectorMeasure n T := by
    rw [← Complex.real_smul, ← NNReal.smul_def, ← integral_smul_nnreal_measure, ← hc T, integral_map (f := fun y => ProductTestFunction₂ ΦR Φ T y * χ y)
      (pT_cont T).measurable.aemeasurable ((GT_cont ΦR Φ T).mul χc).aestronglyMeasurable,
      ← integral_indicator (isOpen_UT T).measurableSet, adelicTestFunction_eq_indicator ΦR fun v hv => (hT v hv).1.1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ IntegralOutsideVectors n T
    · simp only [Set.indicator_of_mem (show x ∈ (IntegralOutsideVectors n T : Set _) from hx), e1 x hx]
    · simp only [Set.indicator_of_notMem (show x ∉ (IntegralOutsideVectors n T : Set _) from hx), zero_mul]
  rw [e2, ← mul_assoc, div_mul_cancel₀ _ c1, gam, GlobalWeilRepresentation.fp_eq T fun v hv => (hT v hv).1.2, fA,
    GlobalWeilRepresentation.fp_eq T fun v hv => by
      rw [(hT v hv).2.1, (hT v hv).1.1]; exact if_pos ((pi_norm_le_iff_of_nonneg zero_le_one).2 (hT v hv).2.2)]
  rw [GT_int]
  simp only [MpR.ω_w, Mp.ω_w, Finset.prod_mul_distrib]
  change _ * (∏ w, ∫ y, ΦR.1 w y * ψ.re w (y ⬝ᵥ fun i => re w (ξ i))) *
    (_ * ∏ v, ∫ y, (ΦR.2 v).1 y * (ψ.ψS v (y ⬝ᵥ fun i => toV v.1 (ξ i)) : ℂ) ∂integralVectorHaar n v.1) *
    (_ * ∏ v : T, ∫ y, (Φ v).1 y * (ψ.loc v (y ⬝ᵥ fun i => toV v.1.1 (ξ i)) : ℂ) ∂integralVectorHaar n v.1.1) = _
  ring
theorem theta_w : ∃ c : ℂ, c ≠ 0 ∧ ∀ ΦR Φ x, IsPureSchwartzTensor Φ → theta C M ΦR Φ (wH C M * x) = c * theta C M ΦR Φ x := by
  obtain ⟨μ, hμ, P⟩ := poisson (n := n) (ps0 ψ)
  obtain ⟨c, c0, hc⟩ := push μ
  have c1 : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast c0
  have Γ0 := gam_ne (C := C) (M := M)
  refine ⟨gam C M / c, div_ne_zero Γ0 c1, fun ΦR Φ x hΦ => ?_⟩
  have pu : ∀ y : AdelicMetaplecticGroup C M, IsPureSchwartzTensor fun v => (M v).ω (y.2.1.2 v) (Φ v) := fun y =>
    ((ω_pure hΦ y).and hΦ).mono fun v h => (congrArg Subtype.val h.1).trans h.2
  have bad : ∀ {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}, IsPureSchwartzTensor Φ → ∃ T : Finset (Pf F S0), ∀ v ∉ T, (Φ v).1 = integralVectorIndicator n v.1 :=
    fun h => ⟨(eventually_cofinite.1 h).toFinset, fun v hv => by simpa using hv⟩
  let R : AdelicMetaplecticGroup C M → SR F S0 n := fun y => (fun w => (C.re w).ω (y.1.1 w) (ΦR.1 w), fun v => (C.fin v).ω (y.1.2 v) (ΦR.2 v))
  have th : ∀ y r, ωH C M ΦR Φ y r = fA (R y) (fun v => (M v).ω (y.2.1.2 v) (Φ v)) (iq r) := fun _ _ => rfl
  have k : ∀ r, ωH C M ΦR Φ (wH C M * x) r = gam C M / c * ∫ y, fA (R x) (fun v => (M v).ω (x.2.1.2 v) (Φ v)) y *
      ch (x1psi0 ψ) r y ∂μ := fun r => by
    rw [← key (C := C) (M := M) c1 hc (R x) _ (pu x) r]
    simp only [th, R, wH, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  obtain ⟨T, hT⟩ := bad (pu x)
  obtain ⟨T', hT'⟩ := bad (pu (wH C M * x))
  obtain ⟨u, u1, u2⟩ := exists_summable_bound_fA_on_compact (R (wH C M * x)) hT' (isCompact_singleton (x := 0))
  have s : Summable (ωH C M ΦR Φ (wH C M * x)) := .of_norm_bounded u1 fun r => by
    have := u2 0 rfl r
    rw [add_zero] at this; exact this
  rw [funext k, summable_mul_left_iff (div_ne_zero Γ0 c1)] at s
  simp only [theta, k, tsum_mul_left]
  rw [P _ (continuous_adelicTestFunction _ hT) (fun K hK => exists_summable_bound_fA_on_compact _ hT hK) s]; rfl
theorem symplectic_mem_of_unipotent_mem_of_weyl_mem {K : Type} [Field K] (L : Subgroup (Sp n K)) (h1 : ∀ b, nS b ∈ L) (h2 : wSp n K ∈ L) (g) : g ∈ L := by
  have sy : ∀ a : GL (Fin n) K, a.val.IsSymm → mS a ∈ L := fun a ha => by
    have := WeilRepresentationPresentation.symplectic_weyl_unipotent_weyl_relation (⟨-(a⁻¹).val, by rw [coe_units_inv]; exact ha.inv.neg⟩ : Sym n K) ⟨a.val, ha⟩ a rfl (by simp)
    have k := this ▸ mul_mem (mul_mem h2 (h1 _)) h2
    exact (L.mul_mem_cancel_left (h1 _)).1 ((L.mul_mem_cancel_right h2).1 ((L.mul_mem_cancel_right (h1 _)).1 k))
  refine mem_of_siegelParabolic_weyl_mem L (fun a => ?_) h1 h2 g
  refine diagonal_transvection_induction_of_det_ne_zero (fun A : Matrix (Fin n) (Fin n) K =>
    ∀ x : GL (Fin n) K, x.val = A → mS x ∈ L) a.val a.det_ne_zero (fun D _ x e => sy x (e ▸ isSymm_diagonal D))
    (fun t x e => ?_) (fun A B a b hA hB x e => ?_) a rfl
  · let σ := Equiv.swap t.i t.j
    refine (L.mul_mem_cancel_right (sy (permGL K σ) ?_)).1 (siegelLevi_mul x (permGL K σ) ▸ sy (x * permGL K σ) ?_)
    · ext a b
      simp only [permGL, transpose_apply, submatrix_apply, id, one_apply, σ]
      exact if_congr ⟨fun e => by simp [e], fun e => by simp [e]⟩ rfl rfl
    · ext a b
      simp only [transpose_apply, mul_permGL, e, TransvectionStruct.toMatrix, transvection, Matrix.add_apply, one_apply,
        single_apply, σ]
      congr 1
      · exact if_congr ⟨fun e => by simp [e], fun e => by simp [e]⟩ rfl rfl
      · have k : ∀ a, t.j = Equiv.swap t.i t.j a ↔ t.i = a := fun a => by
          rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm]
        simp only [k, and_comm]
  · rw [show x = GeneralLinearGroup.mkOfDetNeZero A a * GeneralLinearGroup.mkOfDetNeZero B b from Units.ext e, siegelLevi_mul]
    exact mul_mem (hA _ rfl) (hB _ rfl)
end LocalHarmonicAnalysis.PoissonWeilSplitting
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.AdelicThetaCover PoissonWeilSplitting
theorem exists_eps {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {ψ : GlobalAddCharacter F S0}
    (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n) : ∃ ε, IsEps C M ε := by
  obtain ⟨Φ0, Φ1, p0, e0⟩ := theta_ne C M
  let Q : AdelicMetaplecticGroup C M → ℂ → Prop := fun γ c => ∀ ΦR Φ x, IsPureSchwartzTensor Φ → theta C M ΦR Φ (γ * x) = c * theta C M ΦR Φ x
  have mul : ∀ {a b c d}, Q a c → Q b d → Q (a * b) (c * d) := fun h h' _ _ x p => by
    rw [mul_assoc, h _ _ _ p, h' _ _ _ p, mul_assoc]
  have inv : ∀ {a c}, c ≠ 0 → Q a c → Q a⁻¹ c⁻¹ := fun {a} _ c0 h _ _ x p => by
    rw [eq_inv_mul_iff_mul_eq₀ c0, ← h _ _ _ p, mul_inv_cancel_left]
  let L : Subgroup (Sp n F) :=
    { carrier := {g | ∃ γ c, prH C M γ = ιGH S0 g ∧ c * c = 1 ∧ Q γ c}
      one_mem' := ⟨1, 1, by rw [map_one]; exact metaplecticProjection_one, by simp, fun _ _ _ _ => by simp⟩
      mul_mem' := fun ⟨a, c, a1, a2, a3⟩ ⟨b, d, b1, b2, b3⟩ => ⟨a * b, c * d, by rw [metaplecticProjection_mul, a1, b1, map_mul],
        by rw [mul_mul_mul_comm, a2, b2, mul_one], mul a3 b3⟩
      inv_mem' := fun ⟨a, c, a1, a2, a3⟩ => ⟨a⁻¹, c⁻¹, by rw [metaplecticProjection_inv, a1, map_inv], by rw [← mul_inv, a2, inv_one],
        inv (left_ne_zero_of_mul_eq_one a2) a3⟩ }
  have h1 : ∀ b, nS b ∈ L := fun b => ⟨_, 1, metaplecticProjection_unipotentLift (u := ιG S0 (nS b)) (adelicSiegelUnipotent_rational b ▸ nA_mem_siegelRadical _ _), by simp, fun _ _ x p => by
    rw [one_mul]; exact theta_n p b x⟩
  have h2 : wSp n F ∈ L := by
    obtain ⟨c, c0, hc⟩ := theta_w (C := C) (M := M)
    let o : Sym n F := ⟨1, isSymm_one⟩
    obtain ⟨a, d, a1, a2, a3⟩ := h1 o
    have : wSp n F * nS o * (wSp n F)⁻¹ ∈ L := ⟨wH C M * a * (wH C M)⁻¹, c * d * c⁻¹,
      by rw [metaplecticProjection_mul, metaplecticProjection_mul, metaplecticProjection_inv, projection_weylLift_eq_weylElement, a1, map_mul, map_mul, map_inv]; rfl,
      by rw [mul_right_comm c d, mul_inv_cancel₀ c0, one_mul, a2], mul (mul hc a3) (inv c0 hc)⟩
    convert mul_mem (mul_mem (h1 o) this) (h1 o) using 1
    exact Subtype.ext (by simp [wSp_inv_val, wSp_val, siegelUnipotent_val, fromBlocks_multiply, o])
  refine ⟨fun γ => theta C M Φ0 Φ1 γ, fun γ hγ => ?_⟩
  obtain ⟨g, hg⟩ := mem_ΓG.1 hγ
  obtain ⟨a, c, a1, a2, a3⟩ := symplectic_mem_of_unipotent_mem_of_weyl_mem L h1 h2 g
  obtain ⟨z, e, z1, rfl⟩ := lift_eq (x := γ) (y := a) (hg.symm.trans a1.symm)
  have q := mul (fun _ _ x p => theta_Z p z1 x) a3
  have k := q Φ0 Φ1 1 p0
  rw [mul_one, e0, mul_one] at k
  simp only [k]
  exact ⟨mul_self_eq_one_iff.1 (by rw [mul_mul_mul_comm, isKernelSign_mul_self z1, a2, mul_one]), q⟩
end LocalHarmonicAnalysis
