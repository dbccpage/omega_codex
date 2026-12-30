import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.Main
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.InducedSubquotients
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerCompleteness
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
section
open scoped NumberField Topology ComplexConjugate
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ ev rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.Gb
open SimpleTraceFormula SimpleTraceFormula.Glob
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem ex_c {ι : Type} [Countable ι] (f : ι → ℂ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i (k : ℤ), k ≠ 0 → f i * Complex.exp c ^ k ≠ 1 := by
  have cnt : (⋃ p : ι × ℤ, {c : ℝ | p.2 ≠ 0 ∧ f p.1 * Complex.exp c ^ p.2 = 1}).Countable := by
    refine Set.countable_iUnion fun p => Set.Subsingleton.countable fun a ha b hb => ?_
    have f0 : f p.1 ≠ 0 := fun e => by simpa [e] using ha.2
    have e : Complex.exp a ^ p.2 = Complex.exp b ^ p.2 := mul_left_cancel₀ f0 (ha.2.trans hb.2.symm)
    rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj, Real.exp_eq_exp] at e
    exact mul_left_cancel₀ (by exact_mod_cast ha.1) e
  obtain ⟨c, hc, hn⟩ : ∃ c ∈ Set.Ioi (0 : ℝ), c ∉ ⋃ p : ι × ℤ, {c : ℝ | p.2 ≠ 0 ∧ f p.1 * Complex.exp c ^ p.2 = 1} := by
    by_contra h
    push Not at h
    exact absurd (Cardinal.le_aleph0_iff_set_countable.2 (cnt.mono h)) (by
      rw [Cardinal.mk_Ioi_real]; exact not_le.2 Cardinal.aleph0_lt_continuum)
  exact ⟨c, hc, fun i k k0 e => hn (Set.mem_iUnion.2 ⟨(i, k), k0, e⟩)⟩
theorem sc1 {R : Type} [Field R] (f : K →+* R) (x : Rˣ) (k : ℤ) (hn : 0 < n) {γ : GL (Fin n) K}
    (h : GeneralLinearGroup.map f γ * GeneralLinearGroup.scalar _ x ^ k = 1) :
    ∃ t : K, γ.val = Matrix.diagonal (fun _ => t) ∧ f t * (x ^ k).val = 1 := by
  have h2 : (GeneralLinearGroup.map f γ).val * (Matrix.diagonal fun _ => (x ^ k).val) = 1 := by
    have := congrArg Units.val h
    rw [← map_zpow] at this
    exact this
  have e : ∀ i j, f (γ.val i j) * (x ^ k).val = (1 : Matrix (Fin n) (Fin n) R) i j := fun i j => by
    have := congrFun (congrFun h2 i) j
    rwa [Matrix.mul_diagonal] at this
  have y0 : (x ^ k).val ≠ 0 := (x ^ k).ne_zero
  let i0 : Fin n := ⟨0, hn⟩
  have e0 := e i0 i0
  rw [Matrix.one_apply_eq] at e0
  refine ⟨γ.val i0 i0, ?_, e0⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have := e i i
    rw [Matrix.one_apply_eq, ← e0] at this
    simpa using f.injective (mul_right_cancel₀ y0 this)
  · have := e i j
    rw [Matrix.one_apply_ne hij] at this
    have := (mul_eq_zero.1 this).resolve_right y0
    simpa [hij] using f.injective (this.trans (map_zero f).symm)
def ExpPowersAvoidInfiniteValues (K : Type) [Field K] [NumberField K] (c : ℝ) : Prop := ∀ (t : K) (k : ℤ), k ≠ 0 →
  (∀ w : RP K, ((AutomorphicRepresentationsGL.reE w t : ℝ) : ℂ) * Complex.exp c ^ k ≠ 1) ∧ ∀ w : CP K, AutomorphicRepresentationsGL.coE w t * Complex.exp c ^ k ≠ 1
theorem ex_good : ∃ c : ℝ, 0 < c ∧ ExpPowersAvoidInfiniteValues K c := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable
  obtain ⟨c, hc, h⟩ := ex_c (ι := (K × RP K) ⊕ (K × CP K))
    (Sum.elim (fun p => ((AutomorphicRepresentationsGL.reE p.2 p.1 : ℝ) : ℂ)) fun p => AutomorphicRepresentationsGL.coE p.2 p.1)
  exact ⟨c, hc, fun t k k0 => ⟨fun w => h (.inl (t, w)) k k0, fun w => h (.inr (t, w)) k k0⟩⟩
theorem lattice_eq_one_of_infinite_eq_one (hn : 0 < n) {c : ℝ} (hg : ExpPowersAvoidInfiniteValues K c) {δ : GA K (Fin n)} (h : δ ∈ Gam K n c) (h1 : δ.1 = 1) : δ = 1 := by
  obtain ⟨⟨γ, k⟩, rfl⟩ := Soft.mem_Gam.1 h
  have key : ∃ t : K, γ.val = Matrix.diagonal (fun _ => t) ∧ k = 0 ∧ t = 1 := by
    obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
    by_cases hw : w.IsReal
    · have := congrFun (congrArg (·.1) h1) ⟨w, hw⟩
      obtain ⟨t, hd, e⟩ := sc1 (AutomorphicRepresentationsGL.reE ⟨w, hw⟩) (Units.mk0 (Real.exp c) (Real.exp_ne_zero c)) k hn this
      have k0 : k = 0 := by
        by_contra k0
        refine (hg t k k0).1 ⟨w, hw⟩ ?_
        have e' := congrArg (Complex.ofReal) e
        simpa [Units.val_zpow_eq_zpow_val] using e'
      subst k0
      exact ⟨t, hd, rfl, (AutomorphicRepresentationsGL.reE ⟨w, hw⟩).injective (by simpa using e)⟩
    · have hw' := NumberField.InfinitePlace.not_isReal_iff_isComplex.1 hw
      have := congrFun (congrArg (·.2) h1) ⟨w, hw'⟩
      obtain ⟨t, hd, e⟩ := sc1 (AutomorphicRepresentationsGL.coE ⟨w, hw'⟩) (Units.mk0 (Complex.exp c) (Complex.exp_ne_zero c)) k hn this
      have k0 : k = 0 := by
        by_contra k0
        exact (hg t k k0).2 ⟨w, hw'⟩ (by simpa [Units.val_zpow_eq_zpow_val] using e)
      subst k0
      exact ⟨t, hd, rfl, (AutomorphicRepresentationsGL.coE ⟨w, hw'⟩).injective (by simpa using e)⟩
  obtain ⟨t, hd, k0, t1⟩ := key
  have g1 : γ = 1 := Units.ext (by rw [hd, t1]; simp)
  simp [g1, k0]
theorem kr1 (hn : 0 < n) {c : ℝ} (hg : ExpPowersAvoidInfiniteValues K c) {S : Finset (Pl K)} {f : ∀ v : Pl K, GLv (Fin n) v → ℂ} {A : ArchimedeanGL₄ K n → ℂ}
    (hA : ∀ δ ∈ Gam K n c, δ.2 ∈ tsupport (FiniteTestFunction S f) → A δ.1 ≠ 0 → δ.1 = 1) :
    AutomorphicKernel (Gam K n c) (fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2) 1 1 = A 1 * FiniteTestFunction S f 1 := by
  refine (tsum_eq_single (1 : Gam K n c) fun δ hδ => ?_).trans (by simp)
  by_contra ne
  simp only [inv_one, one_mul, mul_one] at ne
  have ⟨a, b⟩ := mul_ne_zero_iff.1 ne
  exact hδ (Subtype.ext (lattice_eq_one_of_infinite_eq_one hn hg δ.2 (hA δ.1 δ.2 (subset_tsupport _ b) a)))
theorem op_smul {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
    {ρ : Rp G} {f : G → ℂ} (hs : SymplecticTransfer.Smooth ρ.π) (hf : IsLocallyConstantCompactSupport₂ f) (r : NNReal) [NeZero r] (h : opR (r • μ) ρ f ≠ 0) : opR μ ρ f ≠ 0 := by
  intro e
  refine h (SmoothConvolutionOperator.uniq hs hf (A := 0) fun l y => ?_).symm
  have := SmoothConvolutionOperator.isOp (μ := μ) hs hf l y
  rw [e] at this
  rw [integral_smul_nnreal_measure, ← this]
  simp
theorem globalisation_with_test_functions (soft : AdelicGroupProperties) (smt : SmoothedCuspFormsBounded₂) (brg : CuspidalModelComparison) (K : Type) [Field K] [NumberField K] (n : ℕ) (S : Finset (Pl K))
    (f : ∀ v : Pl K, GLv (Fin n) v → ℂ) (hn : 0 < n) (hl : ∀ w ∈ S, IsLocallyConstantCompactSupport₂ (f w)) (f1 : ∀ w ∈ S, f w 1 = 1) {v₀ : Pl K}
    (hv₀ : v₀ ∈ S) (cuv : CuspLoc (f v₀)) : ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin n), π.Unitary ∧ (∀ v, v ∉ S → (π.loc v).Sph) ∧
      ∀ v ∈ S, (π.loc v).Good ∧ ∀ μ' : Measure (GLv (Fin n) v), μ'.IsHaarMeasure → opR μ' (π.loc v) (f v) ≠ 0 := by
  obtain ⟨c, hc, hg⟩ := ex_good (K := K)
  have sf := soft K n
  have lA := sf.lgA
  have lI := sf.lgI
  have lF := sf.lgF
  have lv := sf.hasCompactOpenSubgroupBasis_local
  have cnt := sf.cnt c
  obtain ⟨μ, uμ⟩ : ∃ μ : Measure (GA K (Fin n)), IsTwoSidedHaarMeasure μ := ⟨Measure.haar, sf.uhA _ inferInstance⟩
  obtain ⟨⟨D, hD⟩, hf⟩ := sf.fd hn c hc μ inferInstance
  have fin := hf D hD
  have b := brg K n c μ D hD hn hc
  have hF := finiteTestFunction_isLocallyConstantCompactSupport sf hl
  obtain ⟨m, um⟩ : ∃ m : Measure (ArchimedeanGL₄ K n), IsTwoSidedHaarMeasure m := ⟨Measure.haar, sf.uhI _ inferInstance⟩
  obtain ⟨A, hT, A1, hA⟩ := ex_A sf m hn hc hF.2
  have cc := hT.cc sf
  let e0 : GA K (Fin n) ≃ₜ* ArchimedeanGL₄ K n × GF K n := ContinuousMulEquiv.refl _
  have c1 : Continuous fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2 := TensorTestFunction.continuous_tensorTestFunction e0 cc.1 hF.1.continuous
  have c2 : HasCompactSupport fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2 := TensorTestFunction.hasCompactSupport_tensorTestFunction e0 cc.2 hF.2
  have cu := Fg_cusp sf hv₀ cuv c1 c2
  have ad := TensorTestFunction.adm_gl sf smt hn hc hD hT hF cu
  have F1 : FiniteTestFunction S f 1 = 1 := by
    have h : ∀ w ∉ S, cp w (1 : GF K n) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := fun w _ => by rw [map_one]; exact one_mem _
    simp only [FiniteTestFunction, In, map_one]
    rw [if_pos h, one_mul]
    exact Finset.prod_eq_one f1
  have k : AutomorphicKernel (Gam K n c) (fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2) 1 1 ≠ 0 := by
    rw [kr1 hn hg hA, F1, mul_one]; exact A1
  have op := op_ne hD fin (sf.disc hn c hc) c1 c2 ad.cusp k
  obtain ⟨Z, hZ, z, hz, hne⟩ := irr_ne (LC (AdelicUnipotentRadicals K n) hD) b.2.2.2.2.1 _ op
  obtain ⟨π, tr, rfl⟩ := (b.2.2.1 Z).1 hZ
  have ia := c1.integrable_of_hasCompactSupport (μ := μ) c2
  refine ⟨π, b.2.1 π tr, fun v hv => ?_, fun v hv => ?_⟩
  · refine (b.2.2.2.2.2.2.2.1 π tr S).2 ?_ v hv
    obtain ⟨x, hx, x0, fx⟩ := fix_vec (LC (AdelicUnipotentRadicals K n) hD) hZ.1 ia hz hne
      {g | ∃ k : FiniteAdelicGLAwayFrom₂ n S, one S k = 1 ∧ g = (1, k.1)} (by
        rintro _ ⟨k, hk, rfl⟩ g
        show A (1⁻¹ * g.1) * FiniteTestFunction S f (k.1⁻¹ * g.2) = _
        rw [inv_one, one_mul, Fg_left hk])
    exact ⟨x, hx, x0, fun k hk => fx _ ⟨k, hk, rfl⟩⟩
  · obtain ⟨il, φ, φ0, iφ, it⟩ := b.2.2.2.2.2.2.1 π tr v
    refine ⟨il.1, fun μ' hμ' => ?_⟩
    have uμ' : IsTwoSidedHaarMeasure μ' := sf.localHaarTwoSided v μ' hμ'
    obtain ⟨E, e1, e2, e3, e4⟩ := ex_E sf v
    have lS := sf.lgS {v}
    obtain ⟨mS, uS⟩ : ∃ m : Measure (FiniteAdelicGLAwayFrom₂ n {v}), IsTwoSidedHaarMeasure m := ⟨Measure.haar, sf.uhS _ _ inferInstance⟩
    obtain ⟨r, r0, hm⟩ := TensorTestFunction.ex_prod E μ (m.prod mS) μ'
    have : NeZero r := ⟨r0⟩
    have j2 : ∀ g, TensorTestFunction.j2 E g = finitePlaceEmbeddingGL v g := fun g => by
      show E.symm (1, g) = _
      rw [e4]; exact one_mul _
    have j1 : ∀ p, TensorTestFunction.j1 E p = (p.1, p.2.1) := fun p => by
      show E.symm (p, 1) = _
      rw [e4, map_one, mul_one]
    have hs : ∀ x : GA K (Fin n), (fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2) x =
        (fun g : GA K (Fin n) => A g.1 * FiniteTestFunction S f g.2) (TensorTestFunction.j1 E (E x).1) * f v (E x).2 := fun x => by
      simp only [j1, e1, e2]
      rw [Fg_split (f := f) hv (g := x.2) (g' := (E x).1.2.1) (fun w hw => e3 x w hw)
        (component_awayFrom_eq_one _ (Finset.mem_singleton_self v)) (f1 v hv), mul_assoc]
    have ne := loc_ne E (fac traceCalculus_holds) lGrp_GLv hm (LC (AdelicUnipotentRadicals K n) hD) hZ il.1 (adm_gl il.1) φ0 iφ
      (fun g y => by rw [j2]; exact it g y) c1 c2 (hl v hv) hs hz hne
    exact op_smul il.1.1 (hl v hv) r ne
end AutomorphicTensorProduct.Gb
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.Gb
open SimpleTraceFormula WeilDeligneTheory BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {x : Pt} {N : ℕ}
section fn
variable {ρ : Rp (GLv (Fin N) x.v)} {𝒱 : Submodule ℂ (SymplecticTransfer.FnL N x.v)} (hI : SymplecticTransfer.IrrAdmFn 𝒱) {T : ρ.Y →ₗ[ℂ] 𝒱}
theorem fn_inj (g : ρ.Good) (hT : Function.Surjective T) (e : LocalHarmonicAnalysis.Jac.EqOn ρ.π hI.1.rep ⊤ T) : Function.Injective T := by
  refine LinearMap.ker_eq_bot.1 ((g.2.2 (LinearMap.ker T) fun h y hy => ?_).resolve_right fun k => hI.2.1 ?_)
  · rw [LinearMap.mem_ker] at hy ⊢
    rw [e h y trivial, hy, map_zero]
  · refine eq_bot_iff.2 fun f hf => ?_
    obtain ⟨y, hy⟩ := hT ⟨f, hf⟩
    have t : T y = 0 := LinearMap.ker_eq_top.1 k ▸ rfl
    rw [t] at hy
    exact (Submodule.mem_bot ℂ).2 (congrArg Subtype.val hy).symm
theorem subQ_Pi_of_surjective (𝔤 : SymplecticTransfer.Fam N x.v) {z} (g : ρ.Good) (hT : Function.Surjective T) (e : LocalHarmonicAnalysis.Jac.EqOn ρ.π hI.1.rep ⊤ T)
    (q : 𝔤.SubQ z 𝒱) : AutomorphicComparison.IsSubquotientRep (𝔤.InducedFamilySpace z) ρ := by
  obtain ⟨A, a, b, S, c, d⟩ := q
  have inj := fn_inj hI g hT e
  obtain ⟨r, hr⟩ := (𝒱.subtype ∘ₗ T).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp inj))
  have hr : ∀ y, r (T y).1 = y := LinearMap.congr_fun hr
  refine ⟨A, a, b, r ∘ₗ S, ?_, fun h ξ hξ => ?_⟩
  · refine eq_top_iff.2 fun y _ => ?_
    have m : (T y).1 ∈ A.map S := c ▸ (T y).2
    obtain ⟨ξ, hξ, e'⟩ := m
    exact ⟨ξ, hξ, by simp only [LinearMap.comp_apply, e', hr]⟩
  · have m : S ξ ∈ 𝒱 := c ▸ ⟨ξ, hξ, rfl⟩
    obtain ⟨y, hy⟩ := hT ⟨_, m⟩
    have hy' : (T y).1 = S ξ := congrArg Subtype.val hy
    have t : SymplecticTransfer.rt h (T y).1 = (T (ρ.π h y)).1 := by rw [e h y trivial]; rfl
    simp only [LinearMap.comp_apply]
    rw [d h ξ hξ, ← hy', t, hr, hr]
variable [LG (GLv (Fin N) x.v)] [IsTwoSidedHaarMeasure (SymplecticTransfer.localHaarGL N x.v)]
theorem op_act (g : ρ.Good) {h} (hh : IsLocallyConstantCompactSupport₂ h) (e : LocalHarmonicAnalysis.Jac.EqOn ρ.π hI.1.rep ⊤ T) (y) :
    (T (opR (SymplecticTransfer.localHaarGL N x.v) ρ h y)).1 = SymplecticTransfer.rightConvolution₂ h (T y).1 := funext fun u => by
  have := SmoothConvolutionOperator.isOp (μ := SymplecticTransfer.localHaarGL N x.v) g.1 hh ((LinearMap.proj u) ∘ₗ 𝒱.subtype ∘ₗ T) y
  refine this.trans (integral_congr_ae (.of_forall fun t => ?_))
  show h t * (T (ρ.π t y)).1 u = h t * (T y).1 (u * t)
  rw [e t y trivial]; rfl
end fn
variable [LG (GLv (Fin N) x.v)] [IsTwoSidedHaarMeasure (SymplecticTransfer.localHaarGL N x.v)]
theorem loc_h (a : Cl x) (ca : Cu a) (da : dm a ≤ N) : ∃ h : GLv (Fin N) x.v → ℂ, IsLocallyConstantCompactSupport₂ h ∧ h 1 = 1 ∧
    ∀ ρ : Rp (GLv (Fin N) x.v), ρ.Good → opR (SymplecticTransfer.localHaarGL N x.v) ρ h ≠ 0 → ∃ z R, supp (cl ρ) = tw (nu _ z) a ::ₘ R ∧ PS R := by
  classical
  have c1 : Cu (ch (1 : Chr x)) := cuspidal_charClass continuous_const
  have d1 : dm (ch (1 : Chr x)) = 1 := dim_charClass continuous_const
  set L : List (Cl x) := a :: List.replicate (N - dm a) (ch 1) with hL
  have cL : ∀ b ∈ L, Cu b := fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ca
    · rw [List.eq_of_mem_replicate hb]; exact c1
  have dL : (L.map dm).sum = N := by
    simp only [hL, List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate, d1, smul_eq_mul, mul_one]
    omega
  obtain ⟨β, π, d⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat (fun b hb => (cL b hb).pos) dL
  obtain ⟨ρ₀, g₀, em⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.exists_sub d.1
  have s₀ := LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.supp_eq_of_subquotient_supercuspidal (⟨N, ρ₀, β, π, g₀, rfl, d, em.subquotient_of_embedding⟩ : LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct (cl ρ₀) L) cL
  obtain ⟨𝒱₀, h₀, T₀, sT, eT⟩ := LocalHarmonicAnalysis.Ja.exists_fn g₀.1 g₀.2
  obtain ⟨𝔤, sc, z₀, q₀⟩ := LocalHarmonicAnalysis.inSupp1 x.v N 𝒱₀ h₀
  have S₀ := subQ_Pi_of_surjective h₀ 𝔤 g₀ sT eT q₀
  let f : 𝔤.Z → Fin 𝔤.β.r → Cl x := fun z i => cl ((AutomorphicComparison.squareIntegrableRep (𝔤.δ i)).tw (z i))
  have c0 : ∀ i, Cu (cl (AutomorphicComparison.squareIntegrableRep (𝔤.δ i))) := fun i => LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal (AutomorphicRepresentationsGL.Lc.ne_B _ i) (AutomorphicComparison.sq_good _)
    (LocalHarmonicAnalysis.SquareIntegrableExponents.supercuspidal_of_cusp (LocalHarmonicAnalysis.Jac.sq_cusp _ (sc i)))
  have hf : ∀ z z' i, f z i = tw (nu _ (z i - z' i)) (f z' i) := fun z z' i => by
    simp only [f]
    rw [← tw_nu, ← tw_nu, tw_tw, ← nu_add, sub_add_cancel]
  have cf : ∀ z i, Cu (f z i) := fun z i => by
    simp only [f]
    rw [← tw_nu]; exact (c0 i).tw (nu_cont _)
  have key : ∀ z (ρ : Rp (GLv (Fin N) x.v)), ρ.Good → AutomorphicComparison.IsSubquotientRep (𝔤.InducedFamilySpace z) ρ → supp (cl ρ) = Finset.univ.val.map (f z) := by
    intro z ρ g s
    have s' : AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace 𝔤.β (fun i => (AutomorphicComparison.squareIntegrableRep (𝔤.δ i)).tw (z i)) 0) ρ := by
      rw [AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq]; exact s
    have sq : LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct (cl ρ) (List.ofFn (f z)) :=
      ⟨N, ρ, 𝔤.β, _, g, rfl, ⟨fun i => AutomorphicRepresentationsGL.Lc.good_tw (AutomorphicComparison.sq_good _) _, rfl⟩, s'⟩
    rw [sq.supp_eq_of_subquotient_supercuspidal (List.forall_mem_ofFn_iff.2 (cf z)), Fin.univ_val_map]
  have e₀ : Finset.univ.val.map (f z₀) = (L : Multiset (Cl x)) := (key z₀ ρ₀ g₀ S₀).symm.trans s₀
  have am : a ∈ Finset.univ.val.map (f z₀) := by rw [e₀]; simp [hL]
  obtain ⟨i₀, -, hi⟩ := Multiset.mem_map.1 am
  have sp : ∀ z, Finset.univ.val.map (f z) = f z i₀ ::ₘ (Finset.univ.erase i₀).val.map (f z) := fun z => by
    rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase (Finset.mem_univ i₀)]
  have er : (Finset.univ.erase i₀).val.map (f z₀) = Multiset.replicate (N - dm a) (ch 1) := by
    have := sp z₀
    rw [e₀, hi] at this
    refine (Multiset.cons_inj_right a).1 (this.symm.trans ?_)
    rw [hL, ← Multiset.cons_coe, Multiset.coe_replicate]
  have dj : ∀ j ∈ (Finset.univ.erase i₀).val, dm (f z₀ j) = 1 := fun j hj => by
    have : f z₀ j ∈ Multiset.replicate (N - dm a) (ch (1 : Chr x)) := er ▸ Multiset.mem_map_of_mem _ hj
    rw [Multiset.eq_of_mem_replicate this, d1]
  obtain ⟨_, _, _, J, _, _, _, _, hJ, hB⟩ := LocalHarmonicAnalysis.inBern0 x.v N 𝔤 sc
  obtain ⟨h, lh, ch', hh⟩ := hB (fun _ => 1) (LocalFactorsTheory.Laurent.const _) (fun _ _ => rfl)
  have lc : IsLocallyConstantCompactSupport₂ h := ⟨lh, ch'⟩
  have h0 : h ≠ 0 := fun e => by
    obtain ⟨f0, hf0, ne⟩ := hJ z₀ 𝒱₀ h₀ q₀
    have t := (hh 𝒱₀ h₀).1 z₀ q₀ f0 hf0
    rw [e, one_smul] at t
    exact ne (t.symm.trans (funext fun g => by simp [SymplecticTransfer.rightConvolution₂]))
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have hy : h y ≠ 0 := hy
  refine ⟨(h y)⁻¹ • (fun t => h ((y⁻¹)⁻¹ * t)) + 0, SmoothConvolutionOperator.IsLocallyConstantCompactSupport.lin (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.left lc _) SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero _, ?_, fun ρ g ne => ?_⟩
  · simp [hy]
  have ne' : opR (SymplecticTransfer.localHaarGL N x.v) ρ h ≠ 0 := fun e => ne (by
    rw [SmoothConvolutionOperator.op_lin g.1 (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.left lc _) SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero, SmoothConvolutionOperator.op_left g.1 lc, e, SmoothConvolutionOperator.op_zero g.1]
    simp)
  obtain ⟨𝒱, hI, T, sT', eT'⟩ := LocalHarmonicAnalysis.Ja.exists_fn g.1 g.2
  by_cases hz : ∃ z, 𝔤.SubQ z 𝒱
  · obtain ⟨z, q⟩ := hz
    refine ⟨z i₀ - z₀ i₀, (Finset.univ.erase i₀).val.map (f z), ?_, fun c hc => ?_⟩
    · rw [key z ρ g (subQ_Pi_of_surjective hI 𝔤 g sT' eT' q), sp z, hf z z₀ i₀, hi]
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hc
      rw [hf z z₀ j, rank_class_twist (nu_cont _), dj j hj]
  · exfalso
    have zz := (hh 𝒱 hI).2 (not_exists.1 hz)
    exact ne' (LinearMap.ext fun u => fn_inj hI g sT' eT' (Subtype.ext ((op_act hI g lc eT' u).trans
      ((zz _ (T u).2).trans (by simp)))))
end AutomorphicTensorProduct.Gb
end
end
