import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.ProductIntegral
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.BumpPoincareSeries
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.GenericComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.ReynoldsOperator
import Gln.Functoriality.SmallRank.Assembly.AnalyticHypotheses.FourierJacobiUniqueness
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem lc_right {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] {h : X → ℂ}
    (hl : IsLocallyConstant h) (hc : HasCompactSupport h) : ∀ᶠ y in 𝓝 (1 : X), ∀ x, h (x * y) = h x := by
  have h1 : ∀ᶠ y in 𝓝 (1 : X), ∀ x ∈ tsupport h, h (x * y) = h x :=
    hc.isCompact.eventually_forall_of_forall_eventually fun x _ => by
      have a := (continuous_snd.mul continuous_fst).tendsto' ((1 : X), x) x (mul_one x)
      filter_upwards [a (hl.eventually_eq x), (continuous_snd.tendsto ((1 : X), x)) (hl.eventually_eq x)]
        with p h1 h2 using h1.trans h2.symm
  filter_upwards [h1, (continuous_inv.tendsto' (1 : X) 1 inv_one) h1] with y a b x
  by_cases hx : x ∈ tsupport h
  · exact a x hx
  · by_contra e
    rw [image_eq_zero_of_notMem_tsupport hx] at e
    have := b _ (subset_tsupport h e)
    rw [mul_inv_cancel_right, image_eq_zero_of_notMem_tsupport hx] at this
    exact e this.symm
theorem exists_lvl {S : Finset (Pl K)} {h : LocalGLProductOver S n → ℂ} (hl : IsLocallyConstant h) (hc : HasCompactSupport h) :
    ∃ m : S → ℕ, ∀ x, ∀ u ∈ CongruenceProductAtS S n m, h (x * u) = h x := by
  have e := lc_right hl hc
  rw [nhds_pi, Filter.Eventually, Filter.mem_pi] at e
  obtain ⟨I, -, t, ht, hs⟩ := e
  choose m hm using fun v => exists_principalCongruenceSubgroupGL (ht v)
  exact ⟨m, fun x u hu => hs (fun v _ => hm v _ (mem_congruenceProductAtS.1 hu v)) x⟩
theorem abI_detA_jX_eq_prod_norm_det (S : Finset (Pl K)) (x : LocalGLProductOver S n) : abI (adelicDet (jX S x)) = ∏ v, ‖(x v).val.det‖ := by
  have e : ∀ v : Pl K, ‖ev v (GeneralLinearGroup.det (localProductToFiniteAdelicGL S x)).val‖ =
      if h : v ∈ S then ‖(x ⟨v, h⟩).val.det‖ else 1 := fun v => by
    rw [GeneralLinearGroup.val_det_apply, RingHom.map_det]
    change ‖(cp v (localProductToFiniteAdelicGL S x)).val.det‖ = _
    rw [cp_gX_eq_dite]
    split_ifs <;> simp
  have d : adelicDet (jX S x) = ((1, 1), GeneralLinearGroup.det (localProductToFiniteAdelicGL S x)) :=
    Prod.ext (Prod.ext (funext fun w => by simp [adelicDet, jX]) (funext fun w => by simp [adelicDet, jX])) rfl
  rw [d, abI]
  simp only [Prod.fst_one, Prod.snd_one, Pi.one_apply, Units.val_one, abs_one, Finset.prod_const_one, norm_one,
    one_pow, one_mul]
  simp only [e]
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by
    by_contra h'; exact hv (by simp only [dif_neg (show v ∉ S from h')])]
  rw [← Finset.prod_attach]
  exact Finset.prod_congr rfl fun v _ => by simp [v.2]
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem setup (K : Type) [Field K] [NumberField K] (n : ℕ) : ∃ (μ : Measure (G1 K (Fin n))) (D : Set (G1 K (Fin n))),
    μ.IsHaarMeasure ∧ μ.IsMulRightInvariant ∧ IsFundamentalDomain (Γ1 K (Fin n)) D μ ∧ μ D < ⊤ ∧
    LocalHarmonicAnalysis.Smoother (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D ∧ LocalHarmonicAnalysis.SpecAbs (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D := by
  let μ : Measure (G1 K (Fin n)) := Measure.haar
  obtain ⟨D, -, hD⟩ := RankinSelbergTheory.L2.exists_fd (Γ1 K (Fin n))
  have := RankinSelbergTheory.L2.g1_right μ
  obtain ⟨f, sm⟩ := LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ D inferInstance (hD μ)
  exact ⟨μ, D, inferInstance, this, hD μ, f, sm,
    (LocalHarmonicAnalysis.discreteSpectralDecomposition_holds _ _ μ D _ (hD μ) (fun C hC => LocalHarmonicAnalysis.NumberFieldFlath.Γ1_fin C hC) f sm).2⟩
theorem pj_scA_aI_eq_one [Nonempty (Fin n)] (t : ℝ) : AutomorphicRepresentationsGL.pj (scA (aI t) : GA K (Fin n)) = 1 := Subtype.ext (by
  show scA (aI (-tG (scA (aI t) : GA K (Fin n)))) * scA (aI t) = 1
  rw [tG_scA_aI, ← adelicScalar_mul, ← archimedeanScalarIdele_add, neg_add_cancel, archimedeanScalarIdele_zero, adelicScalar_one])
theorem exists_cusp_of_cuspRep (hn : 1 ≤ n) {μ : Measure (G1 K (Fin n))} {D} (hμ : μ.IsHaarMeasure) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ)
    {σ} (hσ : SymplecticTransfer.CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D σ) :
    ∃ π : Cusp K (Fin n), Cen π.1 0 ∧ ∀ φ ∈ σ, (fun g => φ (AutomorphicRepresentationsGL.pj g)) ∈ π.1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let V := σ.map (LinearMap.funLeft ℂ ℂ (AutomorphicRepresentationsGL.pj (K := K) (ι := Fin n)))
  have hV : V.map res1 = σ := by
    rw [← Submodule.map_comp]
    have : res1 ∘ₗ LinearMap.funLeft ℂ ℂ (AutomorphicRepresentationsGL.pj (K := K) (ι := Fin n)) = LinearMap.id :=
      LinearMap.ext fun φ => funext fun g => by simp [res1, LinearMap.funLeft, normOneProj_coe]
    rw [this, Submodule.map_id]
  have hC : Cen V 0 := by
    rintro _ ⟨φ, hφ, rfl⟩ t g
    simp [LinearMap.funLeft, normOneProj_mul, pj_scA_aI_eq_one]
  exact ⟨⟨V, ⟨0, hC⟩, μ, D, hμ, hD, hV ▸ hσ⟩, hC, fun φ hφ => ⟨φ, hφ, rfl⟩⟩
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (Pl K)}
def jx (S : Finset (Pl K)) (n : ℕ) : LocalGLProductOver S n →* G1 K (Fin n) := LocalHarmonicAnalysis.NumberFieldFlath.pjH.comp (jX S)
theorem jx_val_eq_scalar_mul_jX (x : LocalGLProductOver S n) : (jx S n x).1 = scA (aI (-tG (jX S x))) * jX S x := rfl
theorem continuous_jx : Continuous (jx S n) := AutomorphicRepresentationsGL.continuous_normOneProj.comp (continuous_jX S)
theorem scalarArchimedean_snd_eq_one (t : ℝ) : (scA (aI t) : GA K (Fin n)).2 = 1 := by simp [scA, aI]
theorem cA_scA_aI_eq_one (w : Pl K) (t : ℝ) : cA w (scA (aI t) : GA K (Fin n)) = 1 := by
  simp [cA, scalarArchimedean_snd_eq_one]
theorem comm_S {g : GA K (Fin n)} (hg : ∀ v ∈ S, cA v g = 1) (x : LocalGLProductOver S n) : g * jX S x = jX S x * g :=
  adelicGL_ext₃ (by simp [jX_fst_eq_one]) fun w => by
    rw [map_mul, map_mul, cA_jX_eq_dite]
    split_ifs with h
    · rw [hg w h]; simp
    · simp
open Classical in
def sg (u : S) : GL (Fin n) (Fv K u.1) →* LocalGLProductOver S n := MonoidHom.mulSingle (fun v : S => GL (Fin n) (Fv K v.1)) u
theorem sg_apply_self₂ (u : S) (a : GL (Fin n) (Fv K u.1)) : sg u a u = a := by simp [sg]
theorem singlePlaceElement_of_ne {u v : S} (h : v ≠ u) (a : GL (Fin n) (Fv K u.1)) : sg u a v = 1 := by simp [sg, h]
theorem continuous_sg₅ (u : S) : Continuous (sg u : _ → LocalGLProductOver S n) := continuous_pi fun v => by
  by_cases h : v = u
  · subst h; simp only [sg_apply_self₂]; exact continuous_id
  · simp only [singlePlaceElement_of_ne h]; exact continuous_const
def UnipotentRadicalAtPlace (u : S) (wt : Fin n → ℤ) : Subgroup (LocalGLProductOver S n) :=
  (unipotentRadicalGL wt (Fv K u.1)).comap (Pi.evalMonoidHom _ u) ⊓ ⨅ v ≠ u, (Pi.evalMonoidHom _ v).ker
theorem mem_unipotentRadicalAtPlace {u : S} {wt} {x : LocalGLProductOver S n} : x ∈ UnipotentRadicalAtPlace u wt ↔ x u ∈ unipotentRadicalGL wt (Fv K u.1) ∧ ∀ v ≠ u, x v = 1 := by
  simp [UnipotentRadicalAtPlace]
theorem isClosed_unipotentRadicalAtPlace (u : S) (wt : Fin n → ℤ) : IsClosed (UnipotentRadicalAtPlace u wt : Set (LocalGLProductOver S n)) := by
  have : (UnipotentRadicalAtPlace u wt : Set (LocalGLProductOver S n)) = (fun x => x u) ⁻¹' (unipotentRadicalGL wt (Fv K u.1)) ∩ ⋂ v ≠ u, {x | x v = 1} := by
    ext x; simp [mem_unipotentRadicalAtPlace]
  rw [this]
  exact ((isClosed_unipotentRadicalGL wt).preimage (continuous_apply u)).inter (isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply v) continuous_const)
def NSe (u : S) (wt : Fin n → ℤ) : unipotentRadicalGL wt (Fv K u.1) ≃ₜ* UnipotentRadicalAtPlace u wt where
  toFun a := ⟨sg u a.1, mem_unipotentRadicalAtPlace.2 ⟨by simp [sg_apply_self₂], fun v h => singlePlaceElement_of_ne h _⟩⟩
  invFun x := ⟨x.1 u, (mem_unipotentRadicalAtPlace.1 x.2).1⟩
  left_inv a := by simp [sg_apply_self₂]
  right_inv x := Subtype.ext (funext fun v => by
    by_cases h : v = u
    · subst h; simp [sg_apply_self₂]
    · simp [singlePlaceElement_of_ne h, (mem_unipotentRadicalAtPlace.1 x.2).2 v h])
  map_mul' a b := Subtype.ext (map_mul (sg u) _ _)
  continuous_toFun := ((continuous_sg₅ u).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_apply u).comp continuous_subtype_val).subtype_mk _
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (Pl K)}
theorem jx_eq_jX_of_mem_G1 {x : LocalGLProductOver S n} (h : jX S x ∈ G1 K (Fin n)) : jx S n x = ⟨jX S x, h⟩ := normOneProj_coe ⟨_, h⟩
theorem jX_mem_radA {u : S} {wt : Fin n → ℤ} {a : LocalGLProductOver S n} (ha : a ∈ UnipotentRadicalAtPlace u wt) : jX S a ∈ adelicUnipotentRadical K (Fin n) wt := by
  refine mem_adelicUnipotentRadical.2 ⟨fun w => Rad.one _, fun w => Rad.one _, fun i j hij => ext_ev fun w => ?_⟩
  change (cp w (localProductToFiniteAdelicGL S a)).val i j = ev w ((1 : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)) i j)
  rw [cp_gX_eq_dite]
  have e1 : ev w ((1 : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)) i j) = (1 : Matrix (Fin n) (Fin n) (Fv K w)) i j := by
    simp [one_apply, apply_ite (ev w)]
  rw [e1]
  split_ifs with h
  · by_cases e : (⟨w, h⟩ : S) = u
    · subst e; exact mem_unipotentRadicalGL.1 (mem_unipotentRadicalAtPlace.1 ha).1 i j hij
    · rw [(mem_unipotentRadicalAtPlace.1 ha).2 _ e]; rfl
  · rfl
theorem isClosed_radA (wt : Fin n → ℤ) : IsClosed (adelicUnipotentRadical K (Fin n) wt : Set (GA K (Fin n))) := by
  have : (adelicUnipotentRadical K (Fin n) wt : Set (GA K (Fin n))) = (⋂ w, (fun g : GA K (Fin n) => (g.1.1 w).val) ⁻¹' {M | Rad wt M}) ∩
      (⋂ w, (fun g : GA K (Fin n) => (g.1.2 w).val) ⁻¹' {M | Rad wt M}) ∩
      ((fun g : GA K (Fin n) => g.2.val) ⁻¹' {M | Rad wt M}) := by
    ext g; rw [SetLike.mem_coe, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, and_assoc]
  rw [this]
  refine ((isClosed_iInter fun w => (rad_closed wt).preimage ?_).inter (isClosed_iInter fun w =>
    (rad_closed wt).preimage ?_)).inter ((rad_closed wt).preimage ?_) <;> fun_prop
theorem cusp_T (hB : InBruhat) {α : LocalGLProductOver S n → ℂ} (hα : Continuous α) (hs : HasCompactSupport α) (u : S)
    (H2 : ∀ j, 1 ≤ j → j < n → ∀ ν : Measure (unipotentRadicalGL (om n j) (Fv K u.1)), ν.IsHaarMeasure →
      ∀ x y, ∫ a, α (x * sg u a.1 * y) ∂ν = 0)
    {Ψ : G1 K (Fin n) → ℂ} (c : Continuous Ψ) (i : ∀ γ ∈ Γ1 K (Fin n), ∀ g, Ψ (γ * g) = Ψ g) :
    Cuspidal (Γ1 K (Fin n)) (𝒩 K (Fin n)) (WhittakerL2Bounds.conv (νS S n) (fun x => (jx S n x)⁻¹) α Ψ) := by
  rintro _ ⟨c0, ⟨b, hb⟩, rfl⟩
  have ew : (fun a : Fin n => if a ≤ c0 then (1 : ℤ) else 0) = om n (c0 + 1) := funext fun a => by
    simp only [om]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; rw [Fin.le_def] at h1; omega)
  rw [ew]
  set wt := om n (c0 + 1)
  intro ρ E q g
  have := locallyCompactSpace_closed_subgroup (isClosed_unipotentRadicalAtPlace (S := S) u wt)
  have : (haarAny (unipotentRadicalGL wt (Fv K u.1))).IsMulRightInvariant := haar_right_uni (isClosed_unipotentRadicalGL wt)
    (fun a ha i j hij => mem_unipotentRadicalGL.1 ha i j (by
      have : (j : ℕ) ≤ i := hij
      simp only [wt, om]; split_ifs <;> omega)) _
  let e := NSe (S := S) u wt
  have me : Measurable e := e.continuous.measurable
  have : ((haarAny _).map e).IsHaarMeasure := e.isHaarMeasure_map _
  have : ((haarAny _).map e).IsMulRightInvariant := ⟨fun a => by
    rw [Measure.map_map (measurable_mul_const a) me,
      show (· * a) ∘ e = e ∘ (· * e.symm a) from funext fun x => by simp,
      ← Measure.map_map me (measurable_mul_const _), map_mul_right_eq_self]⟩
  have : LocallyCompactSpace ((adelicUnipotentRadical K (Fin n) wt).subgroupOf (G1 K (Fin n))) :=
    locallyCompactSpace_closed_subgroup ((isClosed_radA wt).preimage continuous_subtype_val)
  let y : LocalGLProductOver S n := fun v => cA v.1 g.1
  have := SymplecticTransfer.E2.cusp_abs hB (νS S n) (j := jx S n) continuous_jx hα hs c i q (isClosed_unipotentRadicalAtPlace u wt)
    ((haarAny _).map e) (fun a ha => ?_) (fun x y => ?_) (g' := g * (jx S n y)⁻¹) (fun x => ?_) y
  · simpa using this
  · have hr := jX_mem_radA ha
    have hg : jX S a ∈ G1 K (Fin n) := mem_normOneSubgroup.2 (by rw [adelicDet_eq_one_of_mem_unipotentRadical hr, ideleNorm_one₂])
    rw [jx_eq_jX_of_mem_G1 hg]; exact hr
  · rw [show (e : _ → _) = e.toHomeomorph.toMeasurableEquiv from rfl, integral_map_equiv]
    exact H2 _ (by omega) (by have : (c0 : ℕ) < b := hb; omega) _ inferInstance x y
  · have hS : ∀ v ∈ S, cA v (g * (jx S n y)⁻¹).1 = 1 := fun v hv => by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, jx_val_eq_scalar_mul_jX, map_mul, cA_scA_aI_eq_one, cA_jX_eq_dite, dif_pos hv, one_mul]
      exact mul_inv_cancel _
    set g1 := ((g * (jx S n y)⁻¹ : G1 K (Fin n)) : GA K (Fin n))
    have key : g1 * (jx S n x).1 = (jx S n x).1 * g1 := by
      rw [jx_val_eq_scalar_mul_jX]
      calc g1 * (scA (aI (-tG (jX S x))) * jX S x) = scA (aI (-tG (jX S x))) * (g1 * jX S x) := by
            rw [← mul_assoc, (adelicScalar_comm _ g1).symm, mul_assoc]
        _ = scA (aI (-tG (jX S x))) * (jX S x * g1) := by rw [comm_S hS]
        _ = _ := by rw [mul_assoc]
    exact Subtype.ext key
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (Pl K)}
def finiteAdelicGLToNormOne (K : Type) [Field K] [NumberField K] (n : ℕ) : GL (Fin n) (FiniteAdeles₄ K) →* G1 K (Fin n) :=
  LocalHarmonicAnalysis.NumberFieldFlath.pjH.comp (MonoidHom.inr _ _)
theorem continuous_jf₂ : Continuous (finiteAdelicGLToNormOne K n) := AutomorphicRepresentationsGL.continuous_normOneProj.comp (Continuous.prodMk_right 1)
theorem jx_mul_jf (x : LocalGLProductOver S n) (k : GL (Fin n) (FiniteAdeles₄ K)) : jx S n x * finiteAdelicGLToNormOne K n k = finiteAdelicGLToNormOne K n (localProductToFiniteAdelicGL S x * k) := by
  simp [jx, finiteAdelicGLToNormOne, jX, ← map_mul]
def prS (S : Finset (Pl K)) (n : ℕ) : GL (Fin n) (FiniteAdeles₄ K) →* LocalGLProductOver S n := MonoidHom.pi fun v => cp v.1
theorem continuous_prS : Continuous (prS S n) := continuous_pi fun v => continuous_localComponent₂ v.1
theorem proj_localProductToFiniteAdelicGL (x : LocalGLProductOver S n) : prS S n (localProductToFiniteAdelicGL S x) = x := funext fun v => by
  show cp v.1 (localProductToFiniteAdelicGL S x) = x v; rw [cp_gX_eq_dite, dif_pos v.2]
theorem prS_mem_congruenceProductAtS {m : S → ℕ} {k} (hk : k ∈ FiniteAdelicLevelAtS S n m) : prS S n k ∈ CongruenceProductAtS S n m :=
  mem_congruenceProductAtS.2 fun v => (Subgroup.mem_iInf.1 hk.2) v
theorem jf_val_snd_eq (a : GL (Fin n) (FiniteAdeles₄ K)) : (finiteAdelicGLToNormOne K n a).1.2 = a := by
  show (scA (aI (-tG ((1, a) : GA K (Fin n)))) * (1, a)).2 = a
  rw [Prod.snd_mul, scalarArchimedean_snd_eq_one, one_mul]
theorem finiteAdelicGLToNormOne_fst (a : GL (Fin n) (FiniteAdeles₄ K)) : (finiteAdelicGLToNormOne K n a).1.1 = (scA (aI (-tG ((1, a) : GA K (Fin n)))) : GA K (Fin n)).1 := by
  show (scA (aI (-tG ((1, a) : GA K (Fin n)))) * (1, a)).1 = _
  rw [Prod.fst_mul]; exact mul_one _
theorem eq_one_of_ratG_fst_eq_one {γ : GL (Fin n) K} (h : (rationalToAdelicGL₄ K (Fin n) γ).1 = 1) : γ = 1 := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  rcases w.isReal_or_isComplex with hw | hw
  · have e : GeneralLinearGroup.map (reE ⟨w, hw⟩) γ = 1 := congrArg (fun z => z.1 ⟨w, hw⟩) h
    exact Units.ext (Matrix.ext fun i j => (reE ⟨w, hw⟩).injective (by
      have := congrArg (fun g : GL (Fin n) ℝ => g.val i j) e
      simpa [Matrix.one_apply, apply_ite (reE ⟨w, hw⟩)] using this))
  · have e : GeneralLinearGroup.map (coE ⟨w, hw⟩) γ = 1 := congrArg (fun z => z.2 ⟨w, hw⟩) h
    exact Units.ext (Matrix.ext fun i j => (coE ⟨w, hw⟩).injective (by
      have := congrArg (fun g : GL (Fin n) ℂ => g.val i j) e
      simpa [Matrix.one_apply, apply_ite (coE ⟨w, hw⟩)] using this))
theorem tG_eq_zero_of_mem_KS {m : S → ℕ} {k} (hk : k ∈ FiniteAdelicLevelAtS S n m) : tG ((1, k) : GA K (Fin n)) = 0 :=
  tG_eq_zero_of_mem_KA (mem_KA'.2 ⟨one_mem _, finiteAdelicLevelAtS_le_Kf S m hk⟩)
theorem exists_Ψ {h : LocalGLProductOver S n → ℂ} (hl : IsLocallyConstant h) (hc : HasCompactSupport h)
    (H1 : ∀ x x', h x ≠ 0 → h x' ≠ 0 → ∏ v, ‖(x v).val.det‖ = ∏ v, ‖(x' v).val.det‖) (m : S → ℕ)
    (hm : ∀ x, ∀ u ∈ CongruenceProductAtS S n m, h (x * u) = h x) :
    ∃ Ψ : G1 K (Fin n) → ℂ, Continuous Ψ ∧ (∀ γ ∈ Γ1 K (Fin n), ∀ g, Ψ (γ * g) = Ψ g) ∧ (∃ C, ∀ g, ‖Ψ g‖ ≤ C) ∧
      ∀ k ∈ FiniteAdelicLevelAtS S n m, ∀ x, h x ≠ 0 → Ψ (finiteAdelicGLToNormOne K n (localProductToFiniteAdelicGL S x * k))⁻¹ = h x := by
  have hs : IsCompact (Function.support h) :=
    hc.isCompact.of_isClosed_subset (hl.isClopen_fiber 0).compl.isClosed (subset_tsupport h)
  have gc : Continuous (localProductToFiniteAdelicGL (n := n) S) := continuous_snd.comp (continuous_jX S)
  have tx : ∀ k ∈ FiniteAdelicLevelAtS S n m, ∀ x, tG ((1, localProductToFiniteAdelicGL S x * k) : GA K (Fin n)) =
      Real.log (∏ v, ‖(x v).val.det‖) / (Fintype.card (Fin n) * dK K) := fun k hk x => by
    rw [show ((1, localProductToFiniteAdelicGL S x * k) : GA K (Fin n)) = jX S x * (1, k) from Prod.ext (by simp [jX]) (by simp [jX]), logNormDet_mul, tG_eq_zero_of_mem_KS hk, add_zero, tG, abI_detA_jX_eq_prod_norm_det]
  have H := SymplecticTransfer.E2.poincare_exists_invariant_bounded_extension (fun C hC => LocalHarmonicAnalysis.NumberFieldFlath.Γ1_fin C hC)
    (((isCompact_KS S m).prod hs).image (f := fun p : GL (Fin n) (FiniteAdeles₄ K) × LocalGLProductOver S n => (finiteAdelicGLToNormOne K n (localProductToFiniteAdelicGL S p.2 * p.1))⁻¹)
      (continuous_jf₂.comp ((gc.comp continuous_snd).mul continuous_fst)).inv)
    (θ := fun g => h (prS S n (g.1.2⁻¹))) ?_
    (hl.continuous.comp (continuous_prS.comp ((continuous_snd.comp continuous_subtype_val).inv)))
  · obtain ⟨Ψ, a, b, c, d⟩ := H
    refine ⟨Ψ, a, b, c, fun k hk x hx => (d _ ⟨(k, x), ⟨hk, hx⟩, rfl⟩).trans ?_⟩
    simp only [Subgroup.coe_inv, Prod.snd_inv, inv_inv, jf_val_snd_eq]
    rw [map_mul, proj_localProductToFiniteAdelicGL]
    exact hm x _ (prS_mem_congruenceProductAtS hk)
  rintro γ hγ _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
  obtain ⟨γ0, h0⟩ := mem_Γ1.1 hγ
  have e1 := congrArg (fun g : G1 K (Fin n) => g.1.1) e
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv, finiteAdelicGLToNormOne_fst, tx _ hp.1, tx _ hp'.1,
    H1 _ _ hp.2 hp'.2] at e1
  have e2 : γ.1.1 = 1 := mul_eq_right.1 e1.symm
  rw [← h0] at e2
  exact Subtype.ext (by rw [← h0, eq_one_of_ratG_fst_eq_one e2, map_one]; rfl)
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (Pl K)}
theorem cs_one' {X : Type} [TopologicalSpace X] [CompactSpace X] : HasCompactSupport (1 : X → ℂ) :=
  isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)
def avK (S : Finset (Pl K)) (n : ℕ) (m : S → ℕ) (φ : G1 K (Fin n) → ℂ) : G1 K (Fin n) → ℂ :=
  WhittakerL2Bounds.conv (normalizedHaar (FiniteAdelicLevelAtS S n m) Set.univ) (fun k => finiteAdelicGLToNormOne K n k.1) 1 φ
theorem avK_mul_jf_of_mem_level (m : S → ℕ) (φ : G1 K (Fin n) → ℂ) {k} (hk : k ∈ FiniteAdelicLevelAtS S n m) (g) :
    avK S n m φ (g * finiteAdelicGLToNormOne K n k) = avK S n m φ g := by
  have : CompactSpace (FiniteAdelicLevelAtS S n m) := isCompact_iff_compactSpace.1 (isCompact_KS S m)
  simp only [avK, WhittakerL2Bounds.conv, Pi.one_apply, one_mul]
  rw [← integral_mul_left_eq_self (fun x : FiniteAdelicLevelAtS S n m => φ (g * finiteAdelicGLToNormOne K n x.1)) ⟨k, hk⟩]
  simp [mul_assoc]
theorem eq_zero_of_integral_mul_cuspForm_eq_zero (hn : 1 ≤ n) (hB : InBruhat) {h : LocalGLProductOver S n → ℂ} (hl : IsLocallyConstant h) (hc : HasCompactSupport h)
    (H1 : ∀ x x', h x ≠ 0 → h x' ≠ 0 → ∏ v, ‖(x v).val.det‖ = ∏ v, ‖(x' v).val.det‖) (u : S)
    (H2 : ∀ j, 1 ≤ j → j < n → ∀ ν : Measure (unipotentRadicalGL (om n j) (Fv K u.1)), ν.IsHaarMeasure →
      ∀ x y, ∫ a, h (x * sg u a.1 * y) ∂ν = 0)
    (H3 : ∀ π : Cusp K (Fin n), Cen π.1 0 → ∀ m : S → ℕ, (∀ x, ∀ u ∈ CongruenceProductAtS S n m, h (x * u) = h x) →
      ∀ ψ ∈ π.1, (∀ k ∈ FiniteAdelicLevelAtS S n m, rt ((1, k) : GA K (Fin n)) ψ = ψ) → ∀ g, ∫ x, h x * ψ (g * jX S x) ∂νS S n = 0) :
    h = 0 := by
  obtain ⟨μ, D, hμ, hr, hD, hf, -, sp⟩ := setup K n
  obtain ⟨m, hm⟩ := exists_lvl hl hc
  obtain ⟨Ψ, c, i, ⟨C, hC⟩, hΨ⟩ := exists_Ψ hl hc H1 m hm
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have L2 : MemLp Ψ 2 (μ.restrict D) := .of_bound c.aestronglyMeasurable C (ae_of_all _ hC)
  have hj : Continuous fun x => jx S n x := continuous_jx
  have hk : Continuous fun k : FiniteAdelicLevelAtS S n m => finiteAdelicGLToNormOne K n k.1 := continuous_jf₂.comp continuous_subtype_val
  have hs' : HasCompactSupport (star h) := hc.comp_left (star_zero ℂ)
  obtain ⟨c1, i1, l1⟩ := SymplecticTransfer.E2.conv_L2 (ν := νS S n) hD hj.inv hl.continuous.star hs' c i L2
  have cu := cusp_T hB hl.continuous.star hs' u (fun j a b ν hν x y => by
    simp only [Pi.star_apply, ← starRingEnd_apply, integral_conj, H2 j a b ν hν, map_zero]) c i
  have : CompactSpace (FiniteAdelicLevelAtS S n m) := isCompact_iff_compactSpace.1 (isCompact_KS S m)
  have s1 : HasCompactSupport (star (1 : FiniteAdelicLevelAtS S n m → ℂ)) := by rw [star_one]; exact cs_one'
  have A := sp _ (WhittakerL2Bounds.conv_C2 (ν := normalizedHaar (FiniteAdelicLevelAtS S n m) Set.univ) hD hk.inv.measurable
    (continuous_one.star.integrable_of_hasCompactSupport s1) (SymplecticTransfer.E2.lb hk.inv s1 c1) ⟨c1, i1, l1, cu⟩)
    fun σ hσ φ hφ => ?_
  · have e := congrFun A 1
    have e2 : ∀ (k : FiniteAdelicLevelAtS S n m) x, star (h x) * Ψ ((finiteAdelicGLToNormOne K n k.1)⁻¹ * (jx S n x)⁻¹) = (‖h x‖ ^ 2 : ℝ) := fun k x => by
      by_cases hx : h x = 0
      · simp [hx]
      · rw [← _root_.mul_inv_rev, jx_mul_jf, hΨ _ k.2 x hx]
        simp [Complex.conj_mul']
    simp only [WhittakerL2Bounds.conv, Pi.inv_apply, one_mul, star_one, Pi.one_apply, Pi.star_apply] at e
    simp only [e2, integral_const, probReal_univ, one_smul, integral_complex_ofReal, Pi.zero_apply,
      Complex.ofReal_eq_zero] at e
    have cn : Continuous fun x => ‖h x‖ ^ 2 := hl.continuous.norm.pow 2
    funext x
    by_contra hx
    exact (cn.integral_pos_of_hasCompactSupport_nonneg_nonzero (hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
      (fun x => by positivity) (x := x) (by simpa using hx)).ne' e
  · have p := hσ.1.1 hφ
    have h1 : avK S n m φ ∈ σ := WhittakerL2Bounds.conv_mem hD hk.measurable
      (continuous_one.integrable_of_hasCompactSupport cs_one') (SymplecticTransfer.E2.lb hk cs_one' p.1) hσ.1 hφ
    have p1 := hσ.1.1 h1
    refine (SymplecticTransfer.E2.adj hD hk continuous_one cs_one' p.1 p.2.1 p.2.2.1 c1 i1 l1).trans
      ((SymplecticTransfer.E2.adj hD hj hl.continuous hc p1.1 p1.2.1 p1.2.2.1 c i L2).trans ?_)
    have : WhittakerL2Bounds.conv (νS S n) (fun x => jx S n x) h (avK S n m φ) = 0 := by
      obtain ⟨π, hπ0, hπ⟩ := exists_cusp_of_cuspRep hn hμ hD hσ
      have hψ := hπ _ h1
      have inv : ∀ k ∈ FiniteAdelicLevelAtS S n m, rt ((1, k) : GA K (Fin n)) (fun g => avK S n m φ (AutomorphicRepresentationsGL.pj g)) =
          fun g => avK S n m φ (AutomorphicRepresentationsGL.pj g) := fun k hk => funext fun g => by
        simp only [rt, AutomorphicRepresentationsGL.normOneProj_mul]
        exact avK_mul_jf_of_mem_level m φ hk (AutomorphicRepresentationsGL.pj g)
      funext g
      have := H3 π hπ0 m hm _ hψ inv g.1
      simp only [WhittakerL2Bounds.conv, Pi.zero_apply]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) this
      simp only [AutomorphicRepresentationsGL.normOneProj_mul, AutomorphicRepresentationsGL.normOneProj_coe]; rfl
    simp [this]
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory Matrix Filter Topology
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryWhittaker.AdelicProductDensity
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.NumberFieldFlath
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (Pl K)} {κ : Type} (Kf : Finset κ) (co : κ → ℂ)
  {hf : κ → ∀ v : S, FnL n v.1}
def hS (hf : κ → ∀ v : S, FnL n v.1) (x : LocalGLProductOver S n) : ℂ := ∑ k ∈ Kf, co k * ∏ v, hf k v (x v)
theorem hS_lc (hl : ∀ k v, IsLocallyConstant (hf k v)) : IsLocallyConstant (hS Kf co hf) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have : ∀ᶠ y in 𝓝 x, ∀ k ∈ Kf, ∀ v, hf k v (y v) = hf k v (x v) := (eventually_all_finset Kf).2 fun k _ =>
      eventually_all.2 fun v => ((hl k v).comp_continuous (continuous_apply v)).eventually_eq x
    filter_upwards [this] with y hy
    exact Finset.sum_congr rfl fun k hk => by simp only [hy k hk]
theorem hS_ne {x} (h : hS Kf co hf x ≠ 0) : ∃ k ∈ Kf, ∀ v, hf k v (x v) ≠ 0 :=
  let ⟨k, hk, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  ⟨k, hk, fun v => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul e) v (Finset.mem_univ v)⟩
theorem hS_cs (hc : ∀ k v, HasCompactSupport (hf k v)) : HasCompactSupport (hS Kf co hf) :=
  HasCompactSupport.intro (Kf.isCompact_biUnion fun k _ => isCompact_univ_pi fun v => (hc k v).isCompact)
    fun x hx => by
      by_contra h
      obtain ⟨k, hk, e⟩ := hS_ne Kf co h
      exact hx (Set.mem_biUnion hk fun v _ => subset_tsupport _ (e v))
theorem hS_int (hl : ∀ k v, IsLocallyConstant (hf k v)) (hc : ∀ k v, HasCompactSupport (hf k v))
    {f : ∀ v : S, FnL n v.1} (hs : ∀ v, FSmooth (f v)) (a : LocalGLProductOver S n) :
    ∫ x, hS Kf co hf x * ∏ v, f v (a v * x v) ∂νS S n = ∑ k ∈ Kf, co k * ∏ v, rightConvolution₂ (hf k v) (f v) (a v) := by
  simp only [hS, Finset.sum_mul, mul_assoc, ← Finset.prod_mul_distrib]
  rw [integral_finsetSum _ fun k _ => (Integrable.fintype_prod_dep fun v =>
    SymplecticTransfer.E2.lc_int (hl k v) (hc k v) (hs v) (a v)).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod fun v x => hf k v x * f v (a v * x)]; rfl
theorem rad_int {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {f : H → ℂ} (h : Continuous f) (hc : HasCompactSupport f) {U : Subgroup H} (hU : IsClosed (U : Set H))
    (ν : Measure U) [ν.IsHaarMeasure] (x y : H) : Integrable (fun a : U => f (x * a.1 * y)) ν :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop)
    ((hc.comp_homeomorph ((Homeomorph.mulLeft x).trans (Homeomorph.mulRight y))).comp_isClosedEmbedding
      hU.isClosedEmbedding_subtypeVal)
theorem hS_cusp (hl : ∀ k v, IsLocallyConstant (hf k v)) (hc : ∀ k v, HasCompactSupport (hf k v)) (u : S) {wt}
    (ν : Measure (unipotentRadicalGL wt (Fv K u.1))) [ν.IsHaarMeasure] (h0 : ∀ k x y, ∫ a, hf k u (x * a.1 * y) ∂ν = 0)
    (x y : LocalGLProductOver S n) : ∫ a, hS Kf co hf (x * sg u a.1 * y) ∂ν = 0 := by
  have e : ∀ k (a : GL (Fin n) (Fv K u.1)), ∏ v, hf k v ((x * sg u a * y : LocalGLProductOver S n) v) =
      hf k u (x u * a * y u) * ∏ v ∈ Finset.univ.erase u, hf k v (x v * y v) := fun k a => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
    congr 1
    · simp [sg_apply_self₂]
    · exact Finset.prod_congr rfl fun v hv => by simp [singlePlaceElement_of_ne (Finset.ne_of_mem_erase hv)]
  simp only [hS, e]
  rw [integral_finsetSum _ fun k _ => ?_]
  · simp [integral_const_mul, integral_mul_const, h0]
  refine (Integrable.mul_const ?_ _).const_mul _
  exact rad_int (hl k u).continuous (hc k u) (isClosed_unipotentRadicalGL wt) ν _ _
end UnitaryWhittaker.AdelicProductDensity
end
end
section
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AutomorphicRepresentationsGL AdelicProductDensity
theorem cuspidalDensityOnTori : CuspidalDensityOnTori₂ := by
  intro K _ _ n hn ψ hψ ⟨χ, hχ, hχv⟩ S 𝔤 hsc ⟨u, hu⟩ P hY
  classical
  by_contra hP
  have wh := LocalHarmonicAnalysis.GelfandKazhdan.inWhAll K n (fun v => LocalHarmonicAnalysis.inIrrAdm v) (fun v => LocalHarmonicAnalysis.casselmanCriterionGL_holds v)
  have IB : ∀ v : S, InBern n v.1 := fun v =>
    let ⟨s, h⟩ := WhittakerFunctionals.sepAdm K n v.1 (LocalHarmonicAnalysis.inIrrAdm v.1)
    WhittakerFunctionals.bernUni K n v.1 s h (LocalHarmonicAnalysis.casselmanCriterionGL_holds v.1) (LocalHarmonicAnalysis.inBern0 v.1 n)
  have IS : ∀ v : S, InSep n v.1 := fun v => (WhittakerFunctionals.sepAdm K n v.1 (LocalHarmonicAnalysis.inIrrAdm v.1)).1
  choose N π c J hJo hJK hcl hid hne hh using fun v : S => IB v (𝔤 v) (hsc v)
  let Y : Set (∀ v : S, (𝔤 v).Z) := {y | ∃ ρ : Cusp K (Fin n), Cen ρ.1 0 ∧ (∀ v ∉ S, (ρ.loc v).Sph) ∧
    ∀ v : S, Generic (ρ.loc v.1) (ψ v.1) ∧ Wh (ρ.loc v.1) (ψ v.1) ⊆ (𝔤 v).FamilyWhittakerModel (ψ v.1) (y v)}
  obtain ⟨κ', Kf, co, a, d, w, ha, hw, hv, z, hz⟩ := E2.alg (q := fun v : S => qv v.1) (fun _ => one_lt_residueCard₇ _)
    π c hcl hid Y hP fun y ⟨ρ, h1, h2, h3⟩ s => hY ρ h1 h2 y h3 s
  choose hf hl hc hact hcu using fun k v => hh v (a k v) (ha k v).1 (ha k v).2.1
  have h0 : hS Kf co hf = 0 := by
    have key : ∀ x, hS Kf co hf x ≠ 0 → ∏ v, ‖(x v).val.det‖ = w := fun x hx => by
      obtain ⟨k, hk, e⟩ := hS_ne Kf co hx
      rw [← hw k hk]
      exact Finset.prod_congr rfl fun v _ => Complex.ofReal_injective
        (E2.supp_det (IS v) (hJK v) (ha k v).2.2 (hl k v) (hc k v) (hact k v) _ (e v))
    refine eq_zero_of_integral_mul_cuspForm_eq_zero hn WhittakerFunctionals.inBruhat (hS_lc Kf co hl) (hS_cs Kf co hc) (fun x x' h h' => (key x h).trans (key x' h').symm) u
      (fun j h1 h2 ν hν => hS_cusp Kf co hl hc u ν fun k => hcu k u hu j h1 h2 ν hν)
      fun ρ hρ m hm ψ' hψ' hinv g => kill_gen ρ (hS_cs Kf co hc) hm (fun φ hφ hK hn0 g => ?_) hψ' hinv g
    have sph : ∀ w ∉ S, (ρ.loc w).Sph := fun w hw => by
      obtain ⟨g0, hg0⟩ := Function.ne_iff.1 hn0
      exact sph_of (locF K n ρ w).1.1 (slice_M ρ w hφ g0) (fun e => hg0 (by simpa using congrFun e 1))
        fun k hk => funext fun x => by
          show φ (g0 * finitePlaceEmbeddingGL w (x * k)) = φ (g0 * finitePlaceEmbeddingGL w x)
          rw [map_mul, ← mul_assoc]; exact congrFun (hK w hw k hk) _
    refine kill_fin ρ S Kf co hl hc hJo hJK 𝔤 a hact (fun y hy => hv y ⟨ρ, hρ, sph, fun v => ?_⟩) hφ g
    obtain ⟨T, hT, hT0, hs⟩ := hy v
    have L := locF K n ρ v.1
    exact ⟨gen_chi (by omega) hχ (hχv v.1) L.1, whittaker_subset_of_subquotient L.1.1 L.2.1 (WhittakerFunctionals.inGen n (hψ v.1).1) hT hT0 hs⟩
  have hI := fun v : S => LocalHarmonicAnalysis.inSupp hn wh (ψ v.1) (hψ v.1).1 (hψ v.1).2
  choose 𝒱 h1 h2 using fun v : S => (hI v).2.2.1 (𝔤 v) (z v)
  have h3 := fun v : S => E2.subquotient_of_le_whittakerModel (WhittakerFunctionals.inJac (hψ v.1).1 (hψ v.1).2 (wh v.1 (ψ v.1) (𝔤 v) (hψ v.1).1 (hψ v.1).2))
    (h1 v).1 (h2 v)
  choose f h4 h5 using fun v => hne v (z v) (𝒱 v) (h1 v) (h3 v)
  choose g h6 using fun v => Function.ne_iff.1 (h5 v)
  have := hS_int Kf co hl hc (f := f) (fun v => (h1 v).2.2.1 _ (h4 v)) g
  rw [h0] at this
  simp only [Pi.zero_apply, zero_mul, integral_zero] at this
  have e : ∀ k v, rightConvolution₂ (hf k v) (f v) (g v) = a k v (z v) * eJ (J v) (f v) (g v) := fun k v => by
    rw [(hact k v _ (h1 v)).1 _ (h3 v) _ (h4 v)]; rfl
  simp only [e, Finset.prod_mul_distrib, ← mul_assoc, ← Finset.sum_mul] at this
  exact mul_ne_zero hz (Finset.prod_ne_zero_iff.2 fun v _ => h6 v) this.symm
end UnitaryWhittaker
end
end
