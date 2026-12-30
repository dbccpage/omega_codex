import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.ProductTestFunctions
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.ProductHaarFactorisation
open SimpleTraceFormula
variable {H A Y ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [LG H] [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] [Group Y] [TopologicalSpace Y] [MeasurableSpace Y] [LG Y]
  [∀ k, Group (Z k)] [∀ k, TopologicalSpace (Z k)] [∀ k, MeasurableSpace (Z k)] [∀ k, LG (Z k)]
theorem fact (E : H ≃ₜ* A × (Y × ∀ k, Z k)) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (ν : Measure A) [IsTwoSidedHaarMeasure ν] (μS : Measure Y) [IsTwoSidedHaarMeasure μS]
    (μv : ∀ k, Measure (Z k)) [∀ k, IsTwoSidedHaarMeasure (μv k)] : ∃ c : ℝ, 0 < c ∧ ∀ (g : H → ℂ) (a : A → ℂ) (b : Y → ℂ) (h : ∀ k, Z k → ℂ),
      (∀ x, g x = a (E x).1 * (b (E x).2.1 * ∏ k, h k ((E x).2.2 k))) → Integrable a ν → Integrable b μS →
      (∀ k, Integrable (h k) (μv k)) → Integrable g μ ∧
        ∫ x, g x ∂μ = c * (∫ x, a x ∂ν) * ((∫ x, b x ∂μS) * ∏ k, ∫ x, h k x ∂μv k) := by
  obtain ⟨c, c0, hm⟩ := TensorTestFunction.ex_prod E μ ν (μS.prod (Measure.pi μv))
  refine ⟨c, by positivity, fun g a b h hg ha hb hh => ?_⟩
  have hm' : μ.map E = c • ν.prod (μS.prod (Measure.pi μv)) := by rw [hm, Measure.prod_smul_right]
  have mp : MeasurePreserving (TensorTestFunction.me E) μ (c • ν.prod (μS.prod (Measure.pi μv))) := ⟨(TensorTestFunction.me E).measurable, hm'⟩
  let T : A × (Y × ∀ k, Z k) → ℂ := fun p => a p.1 * (b p.2.1 * ∏ k, h k (p.2.2 k))
  have iP : Integrable (fun x : ∀ k, Z k => ∏ k, h k (x k)) (Measure.pi μv) := Integrable.fintype_prod_dep hh
  have iT : Integrable T (ν.prod (μS.prod (Measure.pi μv))) := ha.mul_prod (hb.mul_prod iP)
  have eg : g = T ∘ (TensorTestFunction.me E) := funext hg
  refine ⟨?_, ?_⟩
  · rw [eg]
    exact mp.integrable_comp_of_integrable (iT.smul_measure (by simp))
  · have : ∫ x, g x ∂μ = ∫ y, T y ∂(c • ν.prod (μS.prod (Measure.pi μv))) := by
      rw [eg]; exact mp.integral_comp' T
    rw [this, integral_smul_nnreal_measure]
    have e1 : ∫ y, T y ∂(ν.prod (μS.prod (Measure.pi μv))) = (∫ x, a x ∂ν) * ∫ q : Y × ∀ k, Z k, b q.1 * ∏ k, h k (q.2 k) ∂μS.prod (Measure.pi μv) :=
      integral_prod_mul a (fun q : Y × ∀ k, Z k => b q.1 * ∏ k, h k (q.2 k))
    have e2 : ∫ q : Y × ∀ k, Z k, b q.1 * ∏ k, h k (q.2 k) ∂μS.prod (Measure.pi μv) = (∫ x, b x ∂μS) * ∫ q : ∀ k, Z k, ∏ k, h k (q k) ∂Measure.pi μv :=
      integral_prod_mul b (fun q : ∀ k, Z k => ∏ k, h k (q k))
    rw [e1, e2, integral_fintype_prod_eq_prod]
    simp only [NNReal.smul_def, Complex.real_smul]
    ring
end DedekindConjecture.ProductHaarFactorisation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI UnitaryMaximalCompact ev)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals CuspFn AutomorphicKernel cv adj FiniteAdelicGLAwayFrom₂)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain AdmΦ pureTensor₃ lr ad adI act rv inf fin)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.ProductHaarFactorisation
section fp
variable {α : Type}
theorem fp_split {f : α → ℂ} (hf : (Function.mulSupport f).Finite) (T : Finset α) :
    ∏ᶠ u, f u = (∏ u ∈ T, f u) * ∏ᶠ u, if u ∈ T then 1 else f u := by
  have e : f = fun u => (if u ∈ T then f u else 1) * (if u ∈ T then 1 else f u) := by
    funext u; split_ifs <;> simp
  have h1 : (Function.mulSupport fun u => if u ∈ T then f u else 1).Finite :=
    T.finite_toSet.subset fun u hu => by
      by_contra h
      exact hu (if_neg (by simpa using h))
  have h2 : (Function.mulSupport fun u => if u ∈ T then 1 else f u).Finite :=
    hf.subset fun u hu => by
      by_cases h : u ∈ T
      · exact absurd (if_pos h) hu
      · exact fun h' => hu ((if_neg h).trans h')
  have h3 : ∏ᶠ u, (if u ∈ T then f u else 1) = ∏ u ∈ T, f u := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun u hu => by
      by_contra h
      exact hu (if_neg (by simpa using h)))]
    exact Finset.prod_congr rfl fun u hu => if_pos hu
  conv_lhs => rw [e]
  rw [finprod_mul_distrib h1 h2, h3]
theorem fp_ind {p : α → Prop} (h : {u | ¬ p u}.Finite) :
    ∏ᶠ u, (if p u then (1 : ℂ) else 0) = if ∀ u, p u then 1 else 0 := by
  by_cases a : ∀ u, p u
  · rw [if_pos a]; exact finprod_eq_one_of_forall_eq_one fun u => if_pos (a u)
  · rw [if_neg a]
    obtain ⟨u, hu⟩ := not_forall.1 a
    exact finprod_eq_zero _ u (if_neg hu) (h.subset fun w hw hp => hw (if_pos hp))
end fp
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem inf_act (ξ : Fin n → F) (x : G F n) : inf (act (rv ξ) x) = inf (act (rv ξ) ((x.1, 1) : G F n)) := funext fun i => by
  simp only [inf, act, vecMul, dotProduct, Prod.fst_sum, Prod.fst_mul]; rfl
theorem ev_act (ξ : Fin n → F) (x : G F n) (u : Pl F) :
    (fun i => ev u (fin (act (rv ξ) x) i)) = xv u ξ ᵥ* (cp u x.2).val := funext fun i => by
  simp only [fin, act, vecMul, dotProduct, Prod.snd_sum, Prod.snd_mul, map_sum, map_mul]; rfl
theorem d_fin (x : GF F n) (s : ℂ) : (Function.mulSupport fun u => ((‖(cp u x).val.det‖ : ℝ) : ℂ) ^ s).Finite :=
  RankinSelbergTheory.LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS (RankinSelbergTheory.LocalIntegrandEulerProduct.localFactor_aestronglyMeasurable s) x
theorem adF_cpow (x : GF F n) (s : ℂ) : ((adF x : ℝ) : ℂ) ^ s = ∏ᶠ u, ((‖(cp u x).val.det‖ : ℝ) : ℂ) ^ s := by
  have h := RankinSelbergTheory.LocalIntegrandEulerProduct.ad_cpow (K := F) (n := n) ((1, x) : G F n) s
  have e : adI (K := F) (n := n) 1 = 1 := RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_one
  simp only [e, Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  exact h
theorem ad_cpow (x : G F n) (s : ℂ) : ((ad x : ℝ) : ℂ) ^ s = ((adI x.1 : ℝ) : ℂ) ^ s * ((adF x.2 : ℝ) : ℂ) ^ s := by
  rw [adF_cpow]; exact RankinSelbergTheory.LocalIntegrandEulerProduct.ad_cpow x s
section pt
variable {v : Pl F} {S : Finset (Pl F)}
theorem ind_and {ι : Type} (A B : ι → Prop) (T : Finset ι) : (if ∀ w ∉ T, A w ∧ B w then (1 : ℂ) else 0) =
    (if ∀ w ∉ T, A w then 1 else 0) * (if ∀ w ∉ T, B w then 1 else 0) := by
  by_cases a : ∀ w ∉ T, A w <;> by_cases b : ∀ w ∉ T, B w
  · rw [if_pos a, if_pos b, if_pos fun w hw => ⟨a w hw, b w hw⟩, one_mul]
  · rw [if_neg b, if_neg fun h => b fun w hw => (h w hw).2, mul_zero]
  · rw [if_neg a, if_neg fun h => a fun w hw => (h w hw).1, zero_mul]
  · rw [if_neg a, if_neg fun h => a fun w hw => (h w hw).1, zero_mul]
theorem cpS {T : Finset (Pl F)} (g : FiniteAdelicGLAwayFrom₂ n T) {w : Pl F} (hw : w ∈ T) : cp w g.1 = 1 := by
  have := g.2
  simp only [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf] at this
  exact this w hw
theorem pt (hv : v ∉ S) (t : SimpleSupercuspidalType v n) (m : ℕ) (γ : GL (Fin n) F) (ξ : Fin n → F) (s : ℂ) (X : G F n)
    (y : FiniteAdelicGLAwayFrom₂ n (insert v S)) (hy : ∀ w ∉ insert v S, cp w y.1 = cp w X.2) :
    FiniteCongruenceTestFunction t S m γ (X.2⁻¹ * (rationalToAdelicGL₄ F _ γ).2 * X.2) * RankinSelbergTheory.EqualRankIntegral.PhF (FiniteSchwartzFunction S m ξ) (fin (act (rv ξ) X)) * ((adF X.2 : ℝ) : ℂ) ^ s =
      oS (insert v S) γ ξ s y * (oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) (gv v γ) (xv v ξ) s (cp v X.2) *
        ∏ u ∈ S, oI (MatrixCongruenceIndicator (gv u γ) m) (VectorCongruenceIndicator (xv u ξ) m) (gv u γ) (xv u ξ) s (cp u X.2)) := by
  have c : ∀ u, cp u (X.2⁻¹ * (rationalToAdelicGL₄ F _ γ).2 * X.2) = (cp u X.2)⁻¹ * gv u γ * cp u X.2 := fun u => by
    rw [map_mul, map_mul, map_inv]; rfl
  let q : Pl F → ℂ := fun u => FiniteSchwartzFunction S m ξ u (xv u ξ ᵥ* (cp u X.2).val)
  let d : Pl F → ℂ := fun u => ((‖(cp u X.2).val.det‖ : ℝ) : ℂ) ^ s
  let A : Pl F → Prop := fun w => (cp w X.2)⁻¹ * gv w γ * cp w X.2 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)
  let B : Pl F → Prop := fun w => ‖xv w ξ ᵥ* (cp w X.2).val‖ ≤ 1
  have eP : RankinSelbergTheory.EqualRankIntegral.PhF (FiniteSchwartzFunction S m ξ) (fin (act (rv ξ) X)) = ∏ᶠ u, q u := finprod_congr fun u => by
    show FiniteSchwartzFunction S m ξ u _ = _
    rw [ev_act]
  have fB : {u | ¬ (u ∈ insert v S ∨ B u)}.Finite := by
    have h : ∀ᶠ u in cofinite, ∀ i, ‖ev u (fin (act (rv ξ) X) i)‖ ≤ 1 := eventually_all.2 fun i => AutomorphicRepresentationsGL.Loc.ev_int _
    refine (Filter.eventually_cofinite.1 h).subset fun u hu h' => hu (Or.inr ?_)
    show ‖xv u ξ ᵥ* (cp u X.2).val‖ ≤ 1
    rw [← ev_act]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 h'
  have qo : ∀ u ∉ insert v S, q u = if B u then 1 else 0 := fun u hu => by
    have : u ∉ S := fun h => hu (Finset.mem_insert_of_mem h)
    show FiniteSchwartzFunction S m ξ u _ = _
    rw [FiniteSchwartzFunction, if_neg this]; rfl
  have hq : (Function.mulSupport q).Finite := by
    refine (fB.union (Finset.finite_toSet (insert v S))).subset fun u hu => ?_
    by_cases h : u ∈ insert v S
    · exact Or.inr h
    · refine Or.inl fun h' => hu ?_
      rw [qo u h, if_pos (h'.resolve_left h)]
  have eI : ∏ᶠ u, (if u ∈ insert v S then 1 else q u) = if ∀ w ∉ insert v S, B w then 1 else 0 := by
    have : (∀ w ∉ insert v S, B w) ↔ ∀ u, u ∈ insert v S ∨ B u :=
      ⟨fun h u => (em _).imp_right (h u), fun h u hu => (h u).resolve_left hu⟩
    simp only [this]
    rw [← fp_ind fB]
    refine finprod_congr fun u => ?_
    by_cases h : u ∈ insert v S
    · rw [if_pos h, if_pos (Or.inl h)]
    · rw [if_neg h, qo u h]
      simp only [h, false_or]
  have eD : ((adF y.1 : ℝ) : ℂ) ^ s = ∏ᶠ u, if u ∈ insert v S then 1 else d u := by
    rw [adF_cpow]
    refine finprod_congr fun u => ?_
    by_cases h : u ∈ insert v S
    · rw [if_pos h, cpS y h]; simp
    · rw [if_neg h, hy u h]
  have eS : oS (insert v S) γ ξ s y = (if ∀ w ∉ insert v S, A w then 1 else 0) * (if ∀ w ∉ insert v S, B w then 1 else 0) *
      ∏ᶠ u, (if u ∈ insert v S then 1 else d u) := by
    have : (∀ w ∉ insert v S, (cp w y.1)⁻¹ * gv w γ * cp w y.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ ‖xv w ξ ᵥ* (cp w y.1).val‖ ≤ 1) ↔
        ∀ w ∉ insert v S, A w ∧ B w := forall₂_congr fun w hw => by rw [hy w hw]
    rw [oS, eD]
    simp only [this]
    rw [ind_and]
  have eT : FiniteCongruenceTestFunction t S m γ (X.2⁻¹ * (rationalToAdelicGL₄ F _ γ).2 * X.2) = t.f 0 ((cp v X.2)⁻¹ * gv v γ * cp v X.2) *
      (∏ u ∈ S, MatrixCongruenceIndicator (gv u γ) m ((cp u X.2)⁻¹ * gv u γ * cp u X.2)) * if ∀ w ∉ insert v S, A w then 1 else 0 := by
    simp only [FiniteCongruenceTestFunction, c]; rfl
  have qv : q v = SymplecticTransfer.integralVectorIndicator n v (xv v ξ ᵥ* (cp v X.2).val) := by
    show FiniteSchwartzFunction S m ξ v _ = _
    rw [FiniteSchwartzFunction, if_neg hv]
  have qS : ∏ u ∈ S, q u = ∏ u ∈ S, VectorCongruenceIndicator (xv u ξ) m (xv u ξ ᵥ* (cp u X.2).val) := Finset.prod_congr rfl fun u hu => by
    show FiniteSchwartzFunction S m ξ u _ = _
    rw [FiniteSchwartzFunction, if_pos hu]
  have hd : (Function.mulSupport d).Finite := d_fin X.2 s
  have eF : ((adF X.2 : ℝ) : ℂ) ^ s = ∏ᶠ u, d u := adF_cpow X.2 s
  rw [eP, eF, eS, eT, fp_split hq (insert v S), fp_split hd (insert v S), eI, Finset.prod_insert hv, Finset.prod_insert hv, qv, qS]
  simp only [oI, Finset.prod_mul_distrib]
  ring
end pt
end DedekindConjecture.ProductHaarFactorisation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI UnitaryMaximalCompact ev)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals CuspFn AutomorphicKernel cv adj FiniteAdelicGLAwayFrom₂)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain AdmΦ pureTensor₃ lr ad adI act rv inf fin)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture
open SimpleTraceFormula in
theorem geoF : GeometricIntegralFactorization := by
  intro F _ _ n v S μ ν μv μS hn hv hμ hν hμv hμS
  have sf := SimpleTraceFormula.soft F n
  have l1 := sf.lgA
  have l2 := sf.lgI
  have l3 := sf.lgF
  have l4 := sf.lgS (insert v S)
  have l5 := sf.hasCompactOpenSubgroupBasis_local
  have u1 := sf.uhA μ hμ
  have u2 := sf.uhI ν hν
  have u3 := sf.uhS _ μS hμS
  have u4 : ∀ k : (insert v S : Finset (Pl F)), IsTwoSidedHaarMeasure (μv k.1) := fun k => sf.localHaarTwoSided k.1 _ (hμv k.1)
  obtain ⟨e, he⟩ := sf.spl (insert v S)
  let E : G F n ≃ₜ* RankinSelbergTheory.ArchimedeanGL₃ F n × (FiniteAdelicGLAwayFrom₂ n (insert v S) × ∀ u : (insert v S : Finset (Pl F)), GLv (Fin n) u.1) :=
    { toMulEquiv := MulEquiv.prodCongr (MulEquiv.refl _) e.toMulEquiv
      continuous_toFun := continuous_fst.prodMk (e.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd) }
  obtain ⟨c, c0, h⟩ := ProductHaarFactorisation.fact E μ ν μS fun k => μv k.1
  refine ⟨c, c0, fun t m γ ξ f Φ s iA iv iS iO => ?_⟩
  let hl : ∀ u : Pl F, GLv (Fin n) u → ℂ := fun u => if u ∈ S then oI (MatrixCongruenceIndicator (gv u γ) m) (VectorCongruenceIndicator (xv u ξ) m) (gv u γ) (xv u ξ) s
    else oI (if hu : u = v then hu ▸ t.f 0 else 0) (SymplecticTransfer.integralVectorIndicator n u) (gv u γ) (xv u ξ) s
  have hlv : hl v = oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) (gv v γ) (xv v ξ) s := by
    simp only [hl, if_neg hv, dite_true]
  have hlS : ∀ u ∈ S, hl u = oI (MatrixCongruenceIndicator (gv u γ) m) (VectorCongruenceIndicator (xv u ξ) m) (gv u γ) (xv u ξ) s := fun u hu => by
    simp only [hl, if_pos hu]
  have pr : ∀ {A : Type} [CommMonoid A] (w : Pl F → A), ∏ k : (insert v S : Finset (Pl F)), w k.1 = w v * ∏ u ∈ S, w u := fun w => by
    rw [Finset.prod_coe_sort (insert v S) w, Finset.prod_insert hv]
  have hpt : ∀ X, oG (tf f (FiniteCongruenceTestFunction t S m γ)) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF (FiniteSchwartzFunction S m ξ))) γ ξ s X = archimedeanOrbitalIntegrand f Φ γ ξ s (E X).1 *
      (oS (insert v S) γ ξ s (E X).2.1 * ∏ k : (insert v S : Finset (Pl F)), hl k.1 ((E X).2.2 k)) := fun X => by
    have p := ProductHaarFactorisation.pt hv t m γ ξ s X (e X.2).1 (fun w hw => (he X.2).2 w hw)
    have e1 : ∏ k : (insert v S : Finset (Pl F)), hl k.1 ((E X).2.2 k) = oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) (gv v γ) (xv v ξ) s (cp v X.2) *
        ∏ u ∈ S, oI (MatrixCongruenceIndicator (gv u γ) m) (VectorCongruenceIndicator (xv u ξ) m) (gv u γ) (xv u ξ) s (cp u X.2) := by
      have : ∀ k : (insert v S : Finset (Pl F)), hl k.1 ((E X).2.2 k) = (fun u => hl u (cp u X.2)) k.1 := fun k =>
        congrArg (hl k.1) ((he X.2).1 k)
      rw [Finset.prod_congr rfl fun k _ => this k, pr fun u => hl u (cp u X.2), hlv,
        Finset.prod_congr rfl fun u hu => by rw [hlS u hu]]
    have e2 : (E X).2.1 = (e X.2).1 := rfl
    have e3 : (E X).1 = X.1 := rfl
    rw [e1, e2, e3, ← mul_assoc (archimedeanOrbitalIntegrand f Φ γ ξ s X.1), mul_assoc (archimedeanOrbitalIntegrand f Φ γ ξ s X.1), ← p]
    simp only [oG, archimedeanOrbitalIntegrand, tf, pureTensor₃, ProductHaarFactorisation.ad_cpow, ← ProductHaarFactorisation.inf_act]
    show f (X.1⁻¹ * (rationalToAdelicGL₄ F _ γ).1 * X.1) * FiniteCongruenceTestFunction t S m γ (X.2⁻¹ * (rationalToAdelicGL₄ F _ γ).2 * X.2) * _ * _ = _
    ring
  have hint : ∀ k : (insert v S : Finset (Pl F)), Integrable (hl k.1) (μv k.1) := fun k => by
    by_cases hk : k.1 = v
    · rw [hk, hlv]; exact iv
    · have : k.1 ∈ S := (Finset.mem_insert.1 k.2).resolve_left hk
      rw [hlS _ this]; exact iS _ this
  obtain ⟨i1, i2⟩ := h (oG (tf f (FiniteCongruenceTestFunction t S m γ)) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF (FiniteSchwartzFunction S m ξ))) γ ξ s) (archimedeanOrbitalIntegrand f Φ γ ξ s) (oS (insert v S) γ ξ s)
    (fun k => hl k.1) hpt iA iO hint
  refine ⟨i1, ?_⟩
  rw [i2, pr fun u => ∫ x, hl u x ∂μv u, hlv, Finset.prod_congr rfl fun u hu => by rw [hlS u hu]]
  ring
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI PsiE UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals Triv CuspFn AutomorphicKernel cv adj)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix IsRationalFundamentalDomain PartialWhittakerCoefficient χb cb pW Adm AdmΦ IsSec EqualRankIntegral₂ IsLocalFactorData LfK pureTensor₃ lr ad adI)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.van
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cont_unique {E E' I : ℂ → ℂ} (h : Cont E I) (h' : Cont E' I) : E = E' := by
  have a : AnalyticOnNhd ℂ E Set.univ := h.1.differentiableOn.analyticOnNhd isOpen_univ
  have b : AnalyticOnNhd ℂ E' Set.univ := h'.1.differentiableOn.analyticOnNhd isOpen_univ
  refine a.eq_of_eventuallyEq b (z₀ := 2) ?_
  have o : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  filter_upwards [o] with s hs
  rw [h.2 s hs, h'.2 s hs]
theorem cont_add {E₁ E₂ I₁ I₂ I : ℂ → ℂ} (h₁ : Cont E₁ I₁) (h₂ : Cont E₂ I₂)
    (h : ∀ s : ℂ, 1 < s.re → I s = I₁ s + I₂ s) : Cont (fun s => E₁ s + E₂ s) I :=
  ⟨h₁.1.add h₂.1, fun s hs => by show E₁ s + E₂ s = _; rw [h₁.2 s hs, h₂.2 s hs, h s hs]; ring⟩
theorem cont_smul {E₁ I₁ I : ℂ → ℂ} (a : ℂ) (h₁ : Cont E₁ I₁)
    (h : ∀ s : ℂ, 1 < s.re → I s = a * I₁ s) : Cont (fun s => a * E₁ s) I :=
  ⟨h₁.1.const_mul a, fun s hs => by show a * E₁ s = _; rw [h₁.2 s hs, h s hs]; ring⟩
theorem zd_add {E₁ E₂ : ℂ → ℂ} (h₁ : IsZetaDivisibleInStrip E₁) (h₂ : IsZetaDivisibleInStrip E₂) : IsZetaDivisibleInStrip fun s => E₁ s + E₂ s :=
  fun s a b => (h₁ s a b).add (h₂ s a b)
theorem zd_smul {E₁ : ℂ → ℂ} (a : ℂ) (h₁ : IsZetaDivisibleInStrip E₁) : IsZetaDivisibleInStrip fun s => a * E₁ s :=
  fun s x y => (h₁ s x y).const_mul_left a
def In (Ψ : AdelicRowVector K (Fin n) → ℂ) (x y : G K n → ℂ) (s : ℂ) (g : G K n) : ℂ := x g * y g * (Ψ (lr g) * (ad g : ℂ) ^ s)
variable {μ : Measure (G K n)} {DP : Set (G K n)} {Ψ : AdelicRowVector K (Fin n) → ℂ}
theorem JJ_add_left {x₁ x₂ y : G K n → ℂ} {s : ℂ} (a : IntegrableOn (In Ψ x₁ y s) DP μ) (b : IntegrableOn (In Ψ x₂ y s) DP μ) :
    EqualRankIntegral₂ μ DP (x₁ + x₂) y Ψ s = EqualRankIntegral₂ μ DP x₁ y Ψ s + EqualRankIntegral₂ μ DP x₂ y Ψ s := by
  have e := integral_add a b
  simp only [In] at e
  unfold EqualRankIntegral₂
  rw [← e]
  congr 1; funext g; simp only [Pi.add_apply]; ring
theorem JJ_add_right {x y₁ y₂ : G K n → ℂ} {s : ℂ} (a : IntegrableOn (In Ψ x y₁ s) DP μ) (b : IntegrableOn (In Ψ x y₂ s) DP μ) :
    EqualRankIntegral₂ μ DP x (y₁ + y₂) Ψ s = EqualRankIntegral₂ μ DP x y₁ Ψ s + EqualRankIntegral₂ μ DP x y₂ Ψ s := by
  have e := integral_add a b
  simp only [In] at e
  unfold EqualRankIntegral₂
  rw [← e]
  congr 1; funext g; simp only [Pi.add_apply]; ring
theorem JJ_smul_left (c : ℂ) (x y : G K n → ℂ) (s : ℂ) : EqualRankIntegral₂ μ DP (c • x) y Ψ s = c * EqualRankIntegral₂ μ DP x y Ψ s := by
  unfold EqualRankIntegral₂
  rw [← integral_const_mul]
  congr 1; funext g; simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem JJ_smul_right (c : ℂ) (x y : G K n → ℂ) (s : ℂ) : EqualRankIntegral₂ μ DP x (c • y) Ψ s = c * EqualRankIntegral₂ μ DP x y Ψ s := by
  unfold EqualRankIntegral₂
  rw [← integral_const_mul]
  congr 1; funext g; simp only [Pi.smul_apply, smul_eq_mul]; ring
def Q (μ : Measure (G K n)) (DP : Set (G K n)) (Ψ : AdelicRowVector K (Fin n) → ℂ) (x y : G K n → ℂ) : Prop :=
  (∀ s : ℂ, 1 < s.re → IntegrableOn (In Ψ x y s) DP μ) ∧ ∃ E, IsZetaDivisibleInStrip E ∧ Cont E (EqualRankIntegral₂ μ DP x y Ψ)
theorem Q_add_l {x₁ x₂ y : G K n → ℂ} (a : Q μ DP Ψ x₁ y) (b : Q μ DP Ψ x₂ y) : Q μ DP Ψ (x₁ + x₂) y := by
  obtain ⟨ia, E₁, z₁, c₁⟩ := a
  obtain ⟨ib, E₂, z₂, c₂⟩ := b
  refine ⟨fun s hs => ?_, _, zd_add z₁ z₂, cont_add c₁ c₂ fun s hs => JJ_add_left (ia s hs) (ib s hs)⟩
  have : In Ψ (x₁ + x₂) y s = In Ψ x₁ y s + In Ψ x₂ y s := by
    funext g; simp only [In, Pi.add_apply]; ring
  rw [this]; exact (ia s hs).add (ib s hs)
theorem Q_add_r {x y₁ y₂ : G K n → ℂ} (a : Q μ DP Ψ x y₁) (b : Q μ DP Ψ x y₂) : Q μ DP Ψ x (y₁ + y₂) := by
  obtain ⟨ia, E₁, z₁, c₁⟩ := a
  obtain ⟨ib, E₂, z₂, c₂⟩ := b
  refine ⟨fun s hs => ?_, _, zd_add z₁ z₂, cont_add c₁ c₂ fun s hs => JJ_add_right (ia s hs) (ib s hs)⟩
  have : In Ψ x (y₁ + y₂) s = In Ψ x y₁ s + In Ψ x y₂ s := by
    funext g; simp only [In, Pi.add_apply]; ring
  rw [this]; exact (ia s hs).add (ib s hs)
theorem Q_smul_l (c : ℂ) {x y : G K n → ℂ} (a : Q μ DP Ψ x y) : Q μ DP Ψ (c • x) y := by
  obtain ⟨ia, E₁, z₁, c₁⟩ := a
  refine ⟨fun s hs => ?_, _, zd_smul c z₁, cont_smul c c₁ fun s hs => JJ_smul_left c x y s⟩
  have : In Ψ (c • x) y s = fun g => c * In Ψ x y s g := by
    funext g; simp only [In, Pi.smul_apply, smul_eq_mul]; ring
  rw [this]; exact (ia s hs).const_mul c
theorem Q_smul_r (c : ℂ) {x y : G K n → ℂ} (a : Q μ DP Ψ x y) : Q μ DP Ψ x (c • y) := by
  obtain ⟨ia, E₁, z₁, c₁⟩ := a
  refine ⟨fun s hs => ?_, _, zd_smul c z₁, cont_smul c c₁ fun s hs => JJ_smul_right c x y s⟩
  have : In Ψ x (c • y) s = fun g => c * In Ψ x y s g := by
    funext g; simp only [In, Pi.smul_apply, smul_eq_mul]; ring
  rw [this]; exact (ia s hs).const_mul c
theorem Q_zero_l (y : G K n → ℂ) : Q μ DP Ψ 0 y := by
  refine ⟨fun s hs => ?_, 0, fun s a b => Asymptotics.isBigO_zero _ _, differentiable_const _, fun s hs => ?_⟩
  · have : In Ψ 0 y s = fun _ => 0 := by funext g; simp [In]
    rw [this]; exact integrableOn_zero
  · simp [EqualRankIntegral₂]
theorem Q_zero_r (x : G K n → ℂ) : Q μ DP Ψ x 0 := by
  refine ⟨fun s hs => ?_, 0, fun s a b => Asymptotics.isBigO_zero _ _, differentiable_const _, fun s hs => ?_⟩
  · have : In Ψ x 0 s = fun _ => 0 := by funext g; simp [In]
    rw [this]; exact integrableOn_zero
  · simp [EqualRankIntegral₂]
theorem Q_span {A B : Set (G K n → ℂ)} (h : ∀ x ∈ A, ∀ y ∈ B, Q μ DP Ψ x y) {x y}
    (hx : x ∈ Submodule.span ℂ A) (hy : y ∈ Submodule.span ℂ B) : Q μ DP Ψ x y := by
  induction hx using Submodule.span_induction with
  | zero => exact Q_zero_l y
  | add a b _ _ ha hb => exact Q_add_l ha hb
  | smul c a _ ha => exact Q_smul_l c ha
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | zero => exact Q_zero_r a
    | add a' b _ _ ha' hb => exact Q_add_r ha' hb
    | smul c a' _ ha' => exact Q_smul_r c ha'
    | mem b hb => exact h a ha b hb
theorem mem_C2 {c : ℝ} {μ : Measure (G K n)} {D} (h : IsHaarFundamentalDomainSetting c μ D) {π : Cusp K (Fin n)} (t : Triv c π) {φ} (hφ : φ ∈ π.1) :
    φ ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D := by
  obtain ⟨hn, hc, hμ, hD⟩ := h
  have S := SimpleTraceFormula.soft K n
  let := S.lgA
  have := S.cnt c
  have := S.uhA μ hμ
  have B := SimpleTraceFormula.cuspidalModelComparison_holds K n c μ D hD hn hc
  exact ((B.1 π.1).2 ⟨π, rfl, t⟩).1.1 hφ
theorem unit_of {c : ℝ} {μ : Measure (G K n)} {D} (h : IsHaarFundamentalDomainSetting c μ D) {π : Cusp K (Fin n)} (t : Triv c π) : π.Unitary := by
  obtain ⟨hn, hc, hμ, hD⟩ := h
  have S := SimpleTraceFormula.soft K n
  let := S.lgA
  have := S.cnt c
  have := S.uhA μ hμ
  exact (SimpleTraceFormula.cuspidalModelComparison_holds K n c μ D hD hn hc).2.1 π t
theorem triv_dual {c : ℝ} {π : Cusp K (Fin n)} (t : Triv c π) : Triv c π.dual := by
  obtain ⟨s, hs, e⟩ := t
  refine ⟨-s, π.cen_dual hs, ?_⟩
  rw [neg_mul, Complex.exp_neg, e, inv_one]
theorem star_mem (hn : 0 < n) {π : Cusp K (Fin n)} (u : π.Unitary) {φ} (hφ : φ ∈ π.1) : star φ ∈ π.dual.1 := by
  rw [← RankinSelbergTheory.HeckeEigenvalueBound.bar_dual RankinSelbergTheory.Main.conjugateRankinSelbergEntire₂ RankinSelbergTheory.Main.facEx hn u, RankinSelbergTheory.HeckeEigenvalueBound.mem_bar, star_star]
  exact hφ
end DedekindConjecture.van
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI PsiE UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals Triv CuspFn AutomorphicKernel cv adj)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix IsRationalFundamentalDomain PartialWhittakerCoefficient χb cb pW Adm AdmΦ IsSec EqualRankIntegral₂ IsLocalFactorData LfK pureTensor₃ lr ad adI)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.van
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem continuous_hasCompactSupport_tensor {υ : ArchimedeanGL₃ K n → ℂ} {u : GF K n → ℂ} (hυ : SmI υ) (hu : IsLocallyConstantCompactSupport₂ u) :
    Continuous (tf υ u) ∧ HasCompactSupport (tf υ u) := by
  have cυ : Continuous υ := ((SimpleTraceFormula.soft K n).smoothInverse υ hυ).1
  have cu : Continuous u := hu.1.continuous
  refine ⟨(cυ.comp continuous_fst).mul (cu.comp continuous_snd), ?_⟩
  refine IsCompact.of_isClosed_subset (IsCompact.prod hυ.1 hu.2) (isClosed_tsupport _)
    (closure_minimal (fun x hx => ?_) ((isClosed_tsupport υ).prod (isClosed_tsupport u)))
  have h' : υ x.1 * u x.2 ≠ 0 := hx
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul h'), subset_tsupport _ (right_ne_zero_of_mul h')⟩
theorem integrable_mul_translate {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {a f : G K n → ℂ} (c : Continuous a) (k : HasCompactSupport a)
    (hf : Continuous f) (g : G K n) : Integrable (fun x => a x * f (g * x)) μ :=
  (c.mul (hf.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport k.mul_right
theorem Rf_sub_of_continuous {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {a f f' : G K n → ℂ} (c : Continuous a) (k : HasCompactSupport a)
    (hf : Continuous f) (hf' : Continuous f') : RightConvolution₄ μ a (f - f') = RightConvolution₄ μ a f - RightConvolution₄ μ a f' := by
  funext g
  simp only [RightConvolution₄, Pi.sub_apply]
  rw [← integral_sub (integrable_mul_translate hμ c k hf g) (integrable_mul_translate hμ c k hf' g)]
  congr 1; funext x; ring
theorem star_Rf_tf (μ : Measure (G K n)) (υ : ArchimedeanGL₃ K n → ℂ) (u : GF K n → ℂ) (ψ : G K n → ℂ) :
    star (RightConvolution₄ μ (tf υ u) ψ) = RightConvolution₄ μ (tf (star υ) (star u)) (star ψ) := by
  funext g
  simp only [RightConvolution₄, tf, Pi.star_apply]
  rw [Complex.star_def, ← integral_conj]
  congr 1; funext x; simp
theorem smI_star_of_smI {υ : ArchimedeanGL₃ K n → ℂ} (hυ : SmI υ) : SmI (star υ) := by
  obtain ⟨h, Φ, dΦ, e⟩ := hυ
  refine ⟨h.comp_left (g := star) (star_zero ℂ), fun p => conj (Φ p), Complex.conjCLE.contDiff.comp dΦ, fun g => ?_⟩
  simp only [Pi.star_apply, e g]; rfl
theorem locallyConstantCompact_star {u : GF K n → ℂ} (hu : IsLocallyConstantCompactSupport₂ u) : IsLocallyConstantCompactSupport₂ (star u) :=
  ⟨hu.1.comp star, hu.2.comp_left (g := star) (star_zero ℂ)⟩
theorem n2_star (μ : Measure (G K n)) (D) (f : G K n → ℂ) : n2 μ D (star f) = n2 μ D f := by
  unfold n2
  rw [eLpNorm_star]
theorem n2_nn (μ : Measure (G K n)) (D) (f : G K n → ℂ) : 0 ≤ n2 μ D f := ENNReal.toReal_nonneg
theorem Rf_scA_mul_eq_exp_mul {μ : Measure (G K n)} {V : Submodule ℂ (GA K (Fin n) → ℂ)} {s : ℂ} (h : AutomorphicRepresentationsGL.Cen V s) {f} (hf : f ∈ V) (a : G K n → ℂ)
    (τ : ℝ) (g : G K n) : RightConvolution₄ μ a f (scA (aI τ) * g) = Complex.exp (s * τ) * RightConvolution₄ μ a f g := by
  simp only [RightConvolution₄]
  rw [← integral_const_mul]
  congr 1; funext x
  rw [mul_assoc (scA (aI τ)) g x, h f hf τ (g * x)]; ring
theorem exp_pair (s : ℂ) (τ : ℝ) : Complex.exp (s * τ) * Complex.exp (-s * τ) = 1 := by
  rw [← Complex.exp_add]; simp
theorem inv_of {V V' : Submodule ℂ (GA K (Fin n) → ℂ)} {s : ℂ} (h : AutomorphicRepresentationsGL.Cen V s) (h' : AutomorphicRepresentationsGL.Cen V' (-s)) {x y} (hx : x ∈ V) (hy : y ∈ V')
    (τ : ℝ) (g : G K n) : x (scA (aI τ) * g) * y (scA (aI τ) * g) = x g * y g := by
  rw [h x hx τ g, h' y hy τ g, mul_mul_mul_comm, exp_pair, one_mul]
theorem rightConvolution_mul_scalar_invariant {μ : Measure (G K n)} {V V' : Submodule ℂ (GA K (Fin n) → ℂ)} {s : ℂ} (h : AutomorphicRepresentationsGL.Cen V s) (h' : AutomorphicRepresentationsGL.Cen V' (-s)) {x y}
    (hx : x ∈ V) (hy : y ∈ V') (a b : G K n → ℂ) (τ : ℝ) (g : G K n) :
    RightConvolution₄ μ a x (scA (aI τ) * g) * RightConvolution₄ μ b y (scA (aI τ) * g) = RightConvolution₄ μ a x g * RightConvolution₄ μ b y g := by
  rw [Rf_scA_mul_eq_exp_mul h hx a τ g, Rf_scA_mul_eq_exp_mul h' hy b τ g, mul_mul_mul_comm, exp_pair, one_mul]
section bounds
variable {μ : Measure (G K n)} {DP : Set (G K n)} {Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ} {Φv : ∀ v : Pl K, (Fin n → Fv K v) → ℂ}
theorem continuation_integrableOn_smoothVectors (h3 : BoundedContinuation) (hn : 0 < n) (hμ : μ.IsHaarMeasure) (fd : IsRationalFundamentalDomain (n - 1) μ DP) (hΦ : AdmΦ Φv) {x y : G K n → ℂ}
    (sx : IsSmoothBoundedCuspidal x) (sy : IsSmoothBoundedCuspidal y) (inv : ∀ (τ : ℝ) g, x (scA (aI τ) * g) * y (scA (aI τ) * g) = x g * y g) :
    (∃ E, Cont E (EqualRankIntegral₂ μ DP x y (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)))) ∧
      ∀ s : ℂ, 1 < s.re → IntegrableOn (In (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) x y s) DP μ := by
  obtain ⟨U, hU, fx⟩ := sx.lev
  obtain ⟨-, hb⟩ := h3 K n μ DP U Φ Φv hn hμ fd hU hΦ
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨k, C, -, H⟩ := hb ∅ isCompact_empty
    obtain ⟨B, hB⟩ := sx.bd k
    obtain ⟨B', hB'⟩ := sy.bd k
    obtain ⟨⟨E, c, -⟩, -⟩ := H x y B B' sx fx hB sy hB' inv
    exact ⟨E, c⟩
  · obtain ⟨k, C, -, H⟩ := hb {s} isCompact_singleton
    obtain ⟨B, hB⟩ := sx.bd k
    obtain ⟨B', hB'⟩ := sy.bd k
    exact ((H x y B B' sx fx hB sy hB' inv).2 s rfl hs (by simpa using hs)).1
theorem pure_Q (h1 : PureTensorZetaDivisibility) (h3 : BoundedContinuation) {w₀ : RP K} (hn : 0 < n) (one : One w₀) (hμ : μ.IsHaarMeasure) (fd : IsRationalFundamentalDomain (n - 1) μ DP)
    {π : Cusp K (Fin n)} (nice : Nice π w₀) (hΦ : AdmΦ Φv) {x y : G K n → ℂ} (hx : ∃ w W, Pure true π x w W)
    (hy : ∃ w W, Pure false π.dual y w W) : Q μ DP (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) x y := by
  obtain ⟨w, W, px⟩ := hx
  obtain ⟨w', W', py⟩ := hy
  obtain ⟨s, hs⟩ := π.2.1
  obtain ⟨⟨E, c⟩, i⟩ := continuation_integrableOn_smoothVectors (μ := μ) (DP := DP) (Φ := Φ) h3 hn hμ fd hΦ px.2.1 py.2.1
    (inv_of hs (π.cen_dual hs) px.1 py.1)
  exact ⟨i, E, h1 K n w₀ μ DP π x y w w' W W' Φ Φv E hn one hμ fd nice px py hΦ c, c⟩
theorem uniform_bound_smoothedVectors (h3 : BoundedContinuation) (h4 : SmoothingLinearBound) {c : ℝ} {D} (s0 : IsHaarFundamentalDomainSetting c μ D) (fd : IsRationalFundamentalDomain (n - 1) μ DP) {υ υ' : ArchimedeanGL₃ K n → ℂ} {u u' : GF K n → ℂ}
    (hυ : SmI υ) (hu : IsLocallyConstantCompactSupport₂ u) (hυ' : SmI υ') (hu' : IsLocallyConstantCompactSupport₂ u') (hΦ : AdmΦ Φv) {C₀ : Set ℂ} (hC : IsCompact C₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D, ∀ f' ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D,
      (∀ (τ : ℝ) g, RightConvolution₄ μ (tf υ u) f (scA (aI τ) * g) * RightConvolution₄ μ (tf υ' u') f' (scA (aI τ) * g) =
        RightConvolution₄ μ (tf υ u) f g * RightConvolution₄ μ (tf υ' u') f' g) →
      (∃ E, Cont E (EqualRankIntegral₂ μ DP (RightConvolution₄ μ (tf υ u) f) (RightConvolution₄ μ (tf υ' u') f') (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) ∧
        ∀ s ∈ C₀, ‖E s‖ ≤ M * n2 μ D f * n2 μ D f') ∧
      ∀ s ∈ C₀, 1 < s.re → (∀ s' ∈ C₀, 1 < s'.re) →
        IntegrableOn (In (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) (RightConvolution₄ μ (tf υ u) f) (RightConvolution₄ μ (tf υ' u') f') s) DP μ ∧
        ∫ g in DP, ‖In (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) (RightConvolution₄ μ (tf υ u) f) (RightConvolution₄ μ (tf υ' u') f') s g‖ ∂μ ≤ M * n2 μ D f * n2 μ D f' := by
  obtain ⟨U, hU, hk⟩ := h4 K n c μ D υ u s0 hυ hu
  obtain ⟨U', hU', hk'⟩ := h4 K n c μ D υ' u' s0 hυ' hu'
  obtain ⟨-, hb⟩ := h3 K n μ DP U Φ Φv s0.1 s0.2.2.1 fd hU hΦ
  obtain ⟨k, Cb, hCb, H⟩ := hb C₀ hC
  obtain ⟨C1, hC1, h1⟩ := hk k
  obtain ⟨C2, hC2, h2⟩ := hk' k
  refine ⟨Cb * C1 * C2, by positivity, fun f hf f' hf' inv => ?_⟩
  obtain ⟨sc, fx, sm⟩ := h1 f hf
  obtain ⟨sc', -, sm'⟩ := h2 f' hf'
  have e : Cb * (C1 * n2 μ D f) * (C2 * n2 μ D f') = Cb * C1 * C2 * n2 μ D f * n2 μ D f' := by ring
  obtain ⟨⟨E, cE, bE⟩, I⟩ := H _ _ _ _ sc fx sm sc' sm' inv
  refine ⟨⟨E, cE, fun s hs => e ▸ bE s hs⟩, fun s hs h1s h1s' => ?_⟩
  obtain ⟨a, b⟩ := I s hs h1s h1s'
  exact ⟨a, e ▸ b⟩
end bounds
end DedekindConjecture.van
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI PsiE UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals Triv CuspFn AutomorphicKernel cv adj)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix IsRationalFundamentalDomain PartialWhittakerCoefficient χb cb pW Adm AdmΦ IsSec EqualRankIntegral₂ IsLocalFactorData LfK pureTensor₃ lr ad adI)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.van
theorem aux (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) : A * (ε / (2 * (A + 1))) ≤ ε / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
theorem van_ (h1 : PureTensorZetaDivisibility) (h2 : SmoothedPureTensorsDense) (h3 : BoundedContinuation) (h4 : SmoothingLinearBound) (h5 : ZetaDivisibilityClosure) : Van := by
  intro K _ _ n w₀ c μ D DP π υ u Φ Φv s0 one fd t nice hυ hu hΦ φ hφ ψ hψ E hE
  have hn := s0.1
  have hμ := s0.2.2.1
  have un := unit_of s0 t
  have hυ' := smI_star_of_smI hυ
  have hu' := locallyConstantCompact_star hu
  have cc := continuous_hasCompactSupport_tensor hυ hu
  have cc' := continuous_hasCompactSupport_tensor hυ' hu'
  rw [star_Rf_tf] at hE
  have hψ' : star ψ ∈ π.dual.1 := star_mem hn un hψ
  obtain ⟨s₀, hs⟩ := π.2.1
  have cd := π.cen_dual hs
  have td := triv_dual t
  have I : ∀ f ∈ π.1, ∀ f' ∈ π.dual.1, ∀ s : ℂ, 1 < s.re →
      IntegrableOn (In (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) (RightConvolution₄ μ (tf υ u) f) (RightConvolution₄ μ (tf (star υ) (star u)) f') s) DP μ := by
    intro f hf f' hf' s hs'
    obtain ⟨M', -, H⟩ := uniform_bound_smoothedVectors (Φ := Φ) h3 h4 s0 fd hυ hu hυ' hu' hΦ (isCompact_singleton (x := s))
    exact ((H f (mem_C2 s0 t hf) f' (mem_C2 s0 td hf') (rightConvolution_mul_scalar_invariant hs cd hf hf' _ _)).2 s rfl hs' (by simpa using hs')).1
  refine h5.2.1 E hE.1 fun C hC ε hε => ?_
  obtain ⟨M, hM0, hM⟩ := uniform_bound_smoothedVectors (Φ := Φ) h3 h4 s0 fd hυ hu hυ' hu' hΦ hC
  have A1 : 0 ≤ M * n2 μ D φ := mul_nonneg hM0 (n2_nn _ _ _)
  obtain ⟨ψ₁, hψ₁, d1, sp1⟩ := h2 K n c μ D π.dual false (star υ) (star u) s0 td hυ' hu' (star ψ) hψ'
    (ε / (2 * (M * n2 μ D φ + 1))) (div_pos hε (by linarith))
  have A2 : 0 ≤ M * n2 μ D ψ₁ := mul_nonneg hM0 (n2_nn _ _ _)
  obtain ⟨φ₁, hφ₁, d2, sp2⟩ := h2 K n c μ D π true υ u s0 t hυ hu φ hφ
    (ε / (2 * (M * n2 μ D ψ₁ + 1))) (div_pos hε (by linarith))
  obtain ⟨-, E₁, z₁, c₁⟩ := Q_span (fun x hx y hy => pure_Q (μ := μ) (DP := DP) (Φ := Φ) h1 h3 hn one hμ fd nice hΦ hx hy)
    sp2 sp1
  have mb : star ψ - ψ₁ ∈ π.dual.1 := sub_mem hψ' hψ₁
  have ma : φ - φ₁ ∈ π.1 := sub_mem hφ hφ₁
  obtain ⟨⟨Ea, ca, ba⟩, -⟩ := hM φ (mem_C2 s0 t hφ) _ (mem_C2 s0 td mb) (rightConvolution_mul_scalar_invariant hs cd hφ mb _ _)
  obtain ⟨⟨Eb, cb, bb⟩, -⟩ := hM _ (mem_C2 s0 t ma) ψ₁ (mem_C2 s0 td hψ₁) (rightConvolution_mul_scalar_invariant hs cd ma hψ₁ _ _)
  have eP : RightConvolution₄ μ (tf υ u) φ = RightConvolution₄ μ (tf υ u) (φ - φ₁) + RightConvolution₄ μ (tf υ u) φ₁ := by
    rw [Rf_sub_of_continuous hμ cc.1 cc.2 (mem_C2 s0 t hφ).1 (mem_C2 s0 t hφ₁).1, sub_add_cancel]
  have eY : RightConvolution₄ μ (tf (star υ) (star u)) (star ψ) =
      RightConvolution₄ μ (tf (star υ) (star u)) (star ψ - ψ₁) + RightConvolution₄ μ (tf (star υ) (star u)) ψ₁ := by
    rw [Rf_sub_of_continuous hμ cc'.1 cc'.2 (mem_C2 s0 td hψ').1 (mem_C2 s0 td hψ₁).1, sub_add_cancel]
  have cab := cont_add (I := fun s => EqualRankIntegral₂ μ DP (RightConvolution₄ μ (tf υ u) φ) (RightConvolution₄ μ (tf (star υ) (star u)) (star ψ - ψ₁))
      (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) s + EqualRankIntegral₂ μ DP (RightConvolution₄ μ (tf υ u) (φ - φ₁)) (RightConvolution₄ μ (tf (star υ) (star u)) ψ₁) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) s)
    ca cb fun s hs => rfl
  have call := cont_add (I := EqualRankIntegral₂ μ DP (RightConvolution₄ μ (tf υ u) φ) (RightConvolution₄ μ (tf (star υ) (star u)) (star ψ)) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)))
    cab c₁ fun s hs' => by
    rw [eY, JJ_add_right (I _ hφ _ mb s hs') (I _ hφ _ hψ₁ s hs'),
      show EqualRankIntegral₂ μ DP (RightConvolution₄ μ (tf υ u) φ) (RightConvolution₄ μ (tf (star υ) (star u)) ψ₁) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) s =
        EqualRankIntegral₂ μ DP (RightConvolution₄ μ (tf υ u) (φ - φ₁) + RightConvolution₄ μ (tf υ u) φ₁) (RightConvolution₄ μ (tf (star υ) (star u)) ψ₁) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) s by
          rw [← eP],
      JJ_add_left (I _ ma _ hψ₁ s hs') (I _ hφ₁ _ hψ₁ s hs')]
    ring
  have eE := cont_unique hE call
  refine ⟨E₁, c₁.1, z₁, fun s hs => ?_⟩
  rw [eE]
  show ‖Ea s + Eb s + E₁ s - E₁ s‖ ≤ ε
  rw [add_sub_cancel_right]
  have k1 : M * n2 μ D φ * n2 μ D (star ψ - ψ₁) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left d1 A1).trans (aux _ _ A1 hε)
  have k2 : M * n2 μ D (φ - φ₁) * n2 μ D ψ₁ ≤ ε / 2 := by
    have := (mul_le_mul_of_nonneg_left d2 A2).trans (aux _ _ A2 hε)
    calc M * n2 μ D (φ - φ₁) * n2 μ D ψ₁ = M * n2 μ D ψ₁ * n2 μ D (φ - φ₁) := by ring
      _ ≤ ε / 2 := this
  calc ‖Ea s + Eb s‖ ≤ ‖Ea s‖ + ‖Eb s‖ := norm_add_le _ _
    _ ≤ M * n2 μ D φ * n2 μ D (star ψ - ψ₁) + M * n2 μ D (φ - φ₁) * n2 μ D ψ₁ := add_le_add (ba s hs) (bb s hs)
    _ ≤ ε / 2 + ε / 2 := add_le_add k1 k2
    _ = ε := by ring
end DedekindConjecture.van
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI PsiE UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals Triv CuspFn AutomorphicKernel cv adj)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix IsRationalFundamentalDomain PartialWhittakerCoefficient χb cb pW Adm AdmΦ IsSec EqualRankIntegral₂ IsLocalFactorData LfK pureTensor₃ lr ad adI)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.van
theorem summable_mul_of_summable_sq {ι : Type} {a b : ι → ℝ} (M : ℝ) (hM : 0 ≤ M) (ha : Summable fun i => a i ^ 2)
    (hb : Summable fun i => b i ^ 2) (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i) : Summable fun i => M * a i * b i := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (mul_nonneg hM (a0 i)) (b0 i)) (fun i => ?_) ((ha.add hb).mul_left M)
  have := mul_nonneg (a0 i) (b0 i)
  have h : a i * b i ≤ a i ^ 2 + b i ^ 2 := by nlinarith [sq_nonneg (a i - b i)]
  calc M * a i * b i = M * (a i * b i) := by ring
    _ ≤ M * (a i ^ 2 + b i ^ 2) := mul_le_mul_of_nonneg_left h hM
theorem spec_ (h1 : Van) (h2 : DiagonalSpectralExpansion₂) (h3 : BoundedContinuation) (h4 : SmoothingLinearBound) (h5 : ZetaDivisibilityClosure) (h6 : OccurringRepresentations) (h7 : SphericalImaginaryInfinitesimalChar) (h8 : FunctorialityConsequence) (h9 : DegreeOneFieldProperties) :
    Spec := by
  intro k _ n w v t c μ D DP α β υ A B u Φ Φv hk s0 fd hα hβ hυ hA hB hu cα cβ kα tA hΦ
  obtain ⟨-, ⟨uq⟩, ce, -⟩ := h9 k hk
  have one : One w := ⟨fun w' => (uq.uniq w').trans (uq.uniq w).symm, ce⟩
  have hn := s0.1
  have hμ := s0.2.2.1
  have hυ' := smI_star_of_smI hυ
  have hu' := locallyConstantCompact_star hu
  obtain ⟨ι, hι, π, φ, ψ, hπ, sφ, sψ, hK⟩ := h2 k n c μ D α β υ A B u s0 hα hβ hυ hA hB hu cα cβ
  have un : ∀ i, (π i).Unitary := fun i => unit_of s0 (hπ i).1
  have nice : ∀ i, Nice (π i) w := fun i => by
    obtain ⟨sc, sph⟩ := h6 k n μ (π i) w v t α A hn one hμ (un i) hα hA kα tA (hπ i).2.2.2
    obtain ⟨ad, par⟩ := h8 k n (π i) v hk hn (un i) sc
    exact ⟨un i, ad, h7 k n (π i) w (par w) sph⟩
  have mψ : ∀ i, star (ψ i) ∈ (π i).dual.1 := fun i => star_mem hn (un i) (hπ i).2.2.1
  have mX : ∀ i, φ i ∈ SymplecticTransfer.C2 (Gam k n c) (AdelicUnipotentRadicals k n) μ D := fun i => mem_C2 s0 (hπ i).1 (hπ i).2.1
  have mY : ∀ i, star (ψ i) ∈ SymplecticTransfer.C2 (Gam k n c) (AdelicUnipotentRadicals k n) μ D := fun i => mem_C2 s0 (triv_dual (hπ i).1) (mψ i)
  have inv : ∀ i, ∀ (τ : ℝ) g, RightConvolution₄ μ (tf υ u) (φ i) (scA (aI τ) * g) * RightConvolution₄ μ (tf (star υ) (star u)) (star (ψ i)) (scA (aI τ) * g) =
      RightConvolution₄ μ (tf υ u) (φ i) g * RightConvolution₄ μ (tf (star υ) (star u)) (star (ψ i)) g := fun i => by
    obtain ⟨s₀, hs⟩ := (π i).2.1
    exact rightConvolution_mul_scalar_invariant hs ((π i).cen_dual hs) (hπ i).2.1 (mψ i) _ _
  obtain ⟨M0, -, H0⟩ := uniform_bound_smoothedVectors (Φ := Φ) h3 h4 s0 fd hυ hu hυ' hu' hΦ isCompact_empty
  have ex : ∀ i, ∃ E, Cont E (EqualRankIntegral₂ μ DP (RightConvolution₄ μ (tf υ u) (φ i)) (RightConvolution₄ μ (tf (star υ) (star u)) (star (ψ i))) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) :=
    fun i => by
      obtain ⟨⟨E, cE, -⟩, -⟩ := H0 _ (mX i) _ (mY i) (inv i)
      exact ⟨E, cE⟩
  choose Ei hEi using ex
  have zd : ∀ i, IsZetaDivisibleInStrip (Ei i) := fun i =>
    h1 k n w c μ D DP (π i) υ u Φ Φv s0 one fd (hπ i).1 (nice i) hυ hu hΦ (φ i) (hπ i).2.1 (ψ i) (hπ i).2.2.1 (Ei i)
      (by rw [star_Rf_tf]; exact hEi i)
  have n0 : ∀ f, 0 ≤ n2 μ D f := n2_nn μ D
  have bd : ∀ C, IsCompact C → ∃ b : ι → ℝ, Summable b ∧ ∀ i, ∀ s ∈ C, ‖Ei i s‖ ≤ b i := fun C hC => by
    obtain ⟨M, hM0, HM⟩ := uniform_bound_smoothedVectors (Φ := Φ) h3 h4 s0 fd hυ hu hυ' hu' hΦ hC
    refine ⟨fun i => M * n2 μ D (φ i) * n2 μ D (ψ i), summable_mul_of_summable_sq M hM0 sφ sψ (fun i => n0 _) (fun i => n0 _), fun i s hs => ?_⟩
    obtain ⟨⟨E, cE, bE⟩, -⟩ := HM _ (mX i) _ (mY i) (inv i)
    rw [cont_unique (hEi i) cE]
    have := bE s hs
    rw [n2_star] at this
    exact this
  obtain ⟨dS, zS⟩ := h5.2.2 ι Ei (fun i => ⟨(hEi i).1, zd i⟩) bd
  refine ⟨_, zS, dS, fun s hs => ?_⟩
  obtain ⟨M, hM0, HM⟩ := uniform_bound_smoothedVectors (Φ := Φ) h3 h4 s0 fd hυ hu hυ' hu' hΦ (isCompact_singleton (x := s))
  have F := fun i => (HM _ (mX i) _ (mY i) (inv i)).2 s rfl hs (by simpa using hs)
  have hs' : HasSum (fun i => EqualRankIntegral₂ μ DP (RightConvolution₄ μ (tf υ u) (φ i)) (RightConvolution₄ μ (tf (star υ) (star u)) (star (ψ i))) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) s)
      (∫ x in DP, ∑' i, In (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) (RightConvolution₄ μ (tf υ u) (φ i)) (RightConvolution₄ μ (tf (star υ) (star u)) (star (ψ i))) s x ∂μ) :=
    hasSum_integral_of_summable_integral_norm (fun i => (F i).1)
      (Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _) (fun i => (F i).2)
        (summable_mul_of_summable_sq M hM0 sφ (by simpa [n2_star] using sψ) (fun i => n0 _) (fun i => n0 _)))
  have ev : ∀ x, ∑' i, In (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) (RightConvolution₄ μ (tf υ u) (φ i)) (RightConvolution₄ μ (tf (star υ) (star u)) (star (ψ i))) s x =
      AutomorphicKernel (Gam k n c) (cv μ (cv μ (tf υ u) (tf α A)) (adj (cv μ (tf υ u) (tf β B)))) x x *
        (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv) (lr x) * (ad x : ℂ) ^ s) := fun x => by
    refine ((hK x).mul_right (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv) (lr x) * (ad x : ℂ) ^ s)).tsum_eq ▸ tsum_congr fun i => ?_
    simp only [In, ← star_Rf_tf]
    rfl
  show ∑' i, Ei i s = _
  rw [tsum_congr fun i => (hEi i).2 s hs, tsum_mul_left, hs'.tsum_eq]
  simp only [ev]
end DedekindConjecture.van
end
end
section
namespace DedekindConjecture
theorem van (h1 : PureTensorZetaDivisibility) (h2 : SmoothedPureTensorsDense) (h3 : BoundedContinuation) (h4 : SmoothingLinearBound) (h5 : ZetaDivisibilityClosure) : Van := van.van_ h1 h2 h3 h4 h5
theorem spec (h1 : Van) (h2 : DiagonalSpectralExpansion₂) (h3 : BoundedContinuation) (h4 : SmoothingLinearBound) (h5 : ZetaDivisibilityClosure) (h6 : OccurringRepresentations) (h7 : SphericalImaginaryInfinitesimalChar) (h8 : FunctorialityConsequence) (h9 : DegreeOneFieldProperties) : Spec :=
  van.spec_ h1 h2 h3 h4 h5 h6 h7 h8 h9
end DedekindConjecture
end
