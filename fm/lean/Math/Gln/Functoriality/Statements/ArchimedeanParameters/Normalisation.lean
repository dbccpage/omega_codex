import Gln.Functoriality.Statements.ArchimedeanExactness.TransportStatement
import Gln.Functoriality.Statements.ArchimedeanParameters.Converse
import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModules
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.IsobaricSums
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
open NumberField Matrix Complex Filter
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.ArchReciprocityNormalisation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open RamanujanSelberg (GK GLFin cj IsAdelicModelComparison)
open RamanujanSelberg.AdelicModelIsomorphism (real_unique complex_unique no_real_complex e_re e_co)
open ArchimedeanWeilGroup.ArchStandardModuleDictionary
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem res_re {φ : RealParameter₃} {p : ℤ × ℂ} (h : p ∈ restrictRealParameterToComplex φ) : ∃ a ∈ φ, p.2.re = a.2 := by
  rw [restrictRealParameterToComplex, Multiset.mem_bind] at h
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, ?_⟩
  rcases a with ⟨c | c, x⟩
  · simp at h; subst h; simp
  · simp at h; rcases h with rfl | rfl <;> simp
theorem parameter_at_embedding_eq_parE (π : Cusp K (Fin n)) (τ : K →+* ℂ) : AutomorphicRepComparison.atK π.parR π.parC τ = π.parameterAtEmbedding τ := by
  unfold AutomorphicRepComparison.atK Cusp.parameterAtEmbedding
  split_ifs <;> rfl
theorem parR_tw (π : Cusp K (Fin n)) (t : ℝ) (w : RP K) :
    (π.twAbs t).parR w = (π.parR w).map fun a => (a.1, a.2 + t) := by
  obtain ⟨χ, hχ⟩ := (AutomorphicRepresentationsGL.heckeAbs K).1 (t : ℂ)
  rw [show π.twAbs t = π.tw χ by simp only [Cusp.twAbs, Cusp.tw, hχ],
    ((LocalHarmonicAnalysis.locAll.2.1 K n π).1 w).2.2.2.1 χ false 0 t fun y => ?_, TotallyRealFunctoriality.tensorParameter_absChar]
  rw [hχ, show abI (adelicDet (jR w (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) = |(y : ℝ)| by
    simp [ideleNorm_eq_prod, adelicDet, jR, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite]]
  simp [chR]
theorem complexParameter_twAbs₃ (π : Cusp K (Fin n)) (t : ℝ) (w : CP K) :
    (π.twAbs t).parC w = (π.parC w).map fun a => (a.1, a.2 + (t : ℂ)) := by
  obtain ⟨χ, hχ⟩ := (AutomorphicRepresentationsGL.heckeAbs K).1 (t : ℂ)
  rw [show π.twAbs t = π.tw χ by simp only [Cusp.twAbs, Cusp.tw, hχ],
    ((LocalHarmonicAnalysis.locAll.2.1 K n π).2 w).2.2.1 χ 0 t fun y => ?_]
  · simp
  rw [hχ, show abI (adelicDet (jC w (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) = ‖(y : ℂ)‖ ^ 2 by
    simp [ideleNorm_eq_prod, adelicDet, jC, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite]]
  rw [chC, zpow_zero, one_mul, Complex.ofReal_pow, ← Complex.cpow_natCast,
    ← Complex.cpow_mul _ (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos])
      (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos.le])]
  rfl
theorem bound (π : Cusp K (Fin n)) (hn : 0 < n) (x : ℝ) (hu : (π.twAbs (-x : ℝ)).Unitary) (τ : K →+* ℂ) (p : ℤ × ℂ)
    (hp : p ∈ π.parameterAtEmbedding τ) : |p.2.re - x| < 1 / 2 := by
  have hms := RankinSelbergTheory.Main.ms K n (π.twAbs (-x : ℝ)) hn hu
  have hR : ∀ w, ∀ a ∈ π.parR w, |a.2 - x| < 1 / 2 := fun w a ha => by
    have := hms.1 w _ ((LocalHarmonicAnalysis.parR_iff _ w _).2 rfl) (a.1, a.2 + (-x)) (by
      rw [parR_tw]; exact Multiset.mem_map_of_mem (fun a => (a.1, a.2 + (-x))) ha)
    simpa [sub_eq_add_neg] using this
  have hC : ∀ w, ∀ a ∈ π.parC w, |a.2.re - x| < 1 / 2 := fun w a ha => by
    have := hms.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq _ w _).2 rfl) (a.1, a.2 + ((-x : ℝ) : ℂ)) (by
      rw [complexParameter_twAbs₃]; exact Multiset.mem_map_of_mem (fun a => (a.1, a.2 + ((-x : ℝ) : ℂ))) ha)
    simpa [sub_eq_add_neg] using this
  unfold Cusp.parameterAtEmbedding at hp
  split_ifs at hp with h t
  · obtain ⟨a, ha, e⟩ := res_re hp
    rw [e]; exact hR _ a ha
  · exact hC _ p hp
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
    exact hC _ a ha
theorem form_of (π : Cusp K (Fin n)) (hn : 0 < n) (hu : π.Unitary) (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (he : IsAdelicModelComparison e)
    {ψ : GK K n → ℂ} (hψ : ψ ∈ π.fin) (h0 : ψ ≠ 0) : RamanujanSelberg.IsCuspForm (fun g => ψ (e g)) ∧
      ∀ᶠ v in cofinite, RamanujanSelberg.Sat v (fun g => ψ (e g)) (RamanujanSelberg.satR π v) := by
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB K n e he
  refine ⟨RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom K n e ψ he (RamanujanSelberg.bdd K n π hn hu ψ hψ h0), ?_⟩
  filter_upwards [(LocalHarmonicAnalysis.flathAll K n π).unr, RamanujanSelberg.FiniteVectorLocalAveraging.ev_fix π hψ] with v a b
  obtain ⟨hK, -, -, -⟩ := RamanujanSelberg.hkL K n v
  obtain ⟨-, l, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hsph.1 (a _ l)
  refine And.intro ?_ (And.intro ?_ ?_)
  · rw [hsat α hα]; simp
  · intro k hk' g
    show ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = ψ (e g)
    rw [map_mul, hjF]
    exact congrFun (b k (hK ▸ hk')) (e g)
  · intro ϖ hϖ i hi g
    have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n π v α hα ψ hψ b ϖ hϖ i hi (e g)
    rw [hsat α hα]
    simp only [RamanujanSelberg.hecke, map_mul, hjF]
    exact h
theorem cj_dia_eq_dia_star (y : ℂˣ) : cj n (RamanujanSelberg.blockScalarDiagonal n y) = RamanujanSelberg.blockScalarDiagonal n (star y) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  by_cases h : a = b <;> simp [RamanujanSelberg.cj, RamanujanSelberg.blockScalarDiagonal, h]
theorem complexParameterDet_conj (φ : ComplexParameter₄) (x : (Quaternion ℝ)ˣ) (y : ℂˣ) (hxy : x.val = y.val) :
    complexParameterDet (cjC φ) x = complexParameterDet φ (ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star y)) := by
  have ex : (⟨x.val.re, x.val.imI⟩ : ℂ) = y.val := by rw [hxy]; simp
  have ey : (⟨(ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star y)).val.re, (ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star y)).val.imI⟩ : ℂ) = starRingEnd ℂ y.val := by
    apply Complex.ext <;> simp [ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat]
  unfold complexParameterDet cjC
  rw [Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp, ex, ey]
  exact (AutomorphicRepresentationsGL.Loc.chC_conj a.1 a.2 y.ne_zero).symm
theorem rightTranslate_comp_eq_smul {e : RamanujanSelberg.G K n ≃ₜ* GK K n} {h : RamanujanSelberg.G K n} {h' : GK K n} (hh : e h = h') {ψ : GK K n → ℂ} {c : ℂ}
    (H : SymplecticTransfer.rt h' ψ = c • ψ) : AutomorphicRepresentation.rt h (fun g => ψ (e g)) = c • fun g => ψ (e g) := by
  funext g
  show ψ (e (g * h)) = c • ψ (e g)
  rw [map_mul, hh]
  exact congrFun H (e g)
section temp
variable {π : Cusp K (Fin n)} {ρ : AutomorphicRepresentation.Rep K n} {e : RamanujanSelberg.G K n ≃ₜ* GK K n}
theorem realParameter_exponent_eq_zero_of_tempered (hn : 0 < n) (hu : π.Unitary) (he : IsAdelicModelComparison e)
    (mem : ∀ φ ∈ ρ.V, ∃ ψ ∈ π.fin, φ = fun g => ψ (e g)) (w : InfinitePlace K) (hw : w.IsReal)
    (hT : ρ.IsTemperedAlong (RamanujanSelberg.infinitePlaceEmbedding w (ringEquivRealOfIsReal hw))) : ∀ a ∈ π.parR ⟨w, hw⟩, a.2 = 0 := by
  obtain ⟨φ, hφ, h0, hl⟩ := hT
  obtain ⟨ψ, hψ, rfl⟩ := mem φ hφ
  obtain ⟨c1, c2⟩ := form_of π hn hu e he hψ (fun q => h0 (by subst q; rfl))
  exact (ArchimedeanWeilGroup.convI K ⟨⟨n, π⟩, hn, hu⟩ ⟨n, hn, _, c1⟩ ⟨rfl, c2⟩).1 w hw ⟨_, c1, .of_forall fun _ _ h => h, hl⟩
theorem complexParameter_re_eq_zero_of_tempered₂ (hn : 0 < n) (hu : π.Unitary) (he : IsAdelicModelComparison e)
    (mem : ∀ φ ∈ ρ.V, ∃ ψ ∈ π.fin, φ = fun g => ψ (e g)) (w : InfinitePlace K) (hw : w.IsComplex)
    (hT : ρ.IsTemperedAlong (RamanujanSelberg.infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw))) : ∀ a ∈ π.parC ⟨w, hw⟩, a.2.re = 0 := by
  obtain ⟨φ, hφ, h0, hl⟩ := hT
  obtain ⟨ψ, hψ, rfl⟩ := mem φ hφ
  obtain ⟨c1, c2⟩ := form_of π hn hu e he hψ (fun q => h0 (by subst q; rfl))
  exact (ArchimedeanWeilGroup.convI K ⟨⟨n, π⟩, hn, hu⟩ ⟨n, hn, _, c1⟩ ⟨rfl, c2⟩).2 w hw ⟨_, c1, .of_forall fun _ _ h => h, hl⟩
end temp
end ArchimedeanWeilGroup.ArchReciprocityNormalisation
namespace ArchimedeanWeilGroup
open ArchReciprocityNormalisation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open RamanujanSelberg (GK GLFin cj IsAdelicModelComparison)
open RamanujanSelberg.AdelicModelIsomorphism (real_unique complex_unique no_real_complex e_re e_co)
open ArchimedeanWeilGroup.ArchStandardModuleDictionary
theorem normRep (h : ArchimedeanWeilGroupFacts) (hd : AutomorphicRepComparison.ArchimedeanDictionary) (hm : FieldModelsExist) (ht : TrS) (hc : CenInf) : ArchimedeanLanglandsParameter.NormRep := by
  intro K _ _ n π τ a hC hR
  obtain ⟨k, _, ⟨σ⟩⟩ := hm.1 K
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  have hn : 0 < n := hC.1
  obtain ⟨π0, hO⟩ := AutomorphicRepComparison.dnR K n e he π hC
  obtain ⟨π', hcj⟩ := (ht k K σ n).1 π0
  obtain ⟨-, hV, hU, hE, -, -, -⟩ := AutomorphicRepComparison.ofR K n e he hn π π0 hO
  have hP := (hd.rc AutomorphicRepComparison.e0 AutomorphicRepComparison.e2 AutomorphicRepComparison.ofR k K σ n e π π0 π' τ a hn he hO hcj).1 hR
  obtain ⟨⟨hm1, hm2⟩, hcard⟩ := hd.tr k K σ n π' π0 hcj
  have hat : AdmissibleField.In.atEm (AutomorphicRepComparison.famC π') (τ.comp σ.toRingHom) = π0.parameterAtEmbedding τ := (hm2 τ).trans (parameter_at_embedding_eq_parE π0 τ)
  have hiff : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := by
    rw [real_comp]; exact isReal_mk_iff.symm
  obtain ⟨-, hpure, hwt⟩ := (hd.ex k K τ (τ.comp σ.toRingHom) n (AutomorphicRepComparison.famC π') hiff).2 a hP
  have mem : ∀ φ ∈ π.V, ∃ ψ ∈ π0.fin, φ = fun g => ψ (e g) := fun φ hφ => by
    have : φ ∈ (π.V : Set _) := hφ
    rw [hV] at this
    obtain ⟨ψ, hψ, rfl⟩ := this
    exact ⟨ψ, hψ, rfl⟩
  refine ⟨fun b l u hw => ⟨fun x hx i => ?_, fun φ hφ => ?_⟩, fun E x y hy φ hφ => ?_,
    fun E cE hE' x y hxy φ hφ => ?_, fun hu ht' => ?_⟩
  · have e1 := hwt b l u hw
    rw [hat] at e1
    have : (l i, u i) ∈ π0.parameterAtEmbedding τ := e1 ▸ Multiset.mem_map_of_mem (fun i => (l i, u i)) (Finset.mem_univ_val i)
    exact bound π0 hn x ((hE x).1 hx) τ _ this
  · obtain ⟨ψ, hψ, rfl⟩ := mem φ hφ
    have e1 := hwt b l u hw
    rw [hat] at e1
    refine (RamanujanSelberg.infE RamanujanSelberg.isoB K n e ψ τ _ he).2 ?_
    have q := RamanujanSelberg.fin_inf K n π0 ψ hψ τ
    rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, e1, pz, Multiset.map_map] at q
    exact q
  · have hr : (InfinitePlace.mk τ).IsReal := by
      by_contra q
      exact no_real_complex E (ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.1 q))
    obtain rfl : E = ringEquivRealOfIsReal hr := real_unique _ _
    obtain ⟨ψ, hψ, rfl⟩ := mem φ hφ
    have hr' := (real_comp σ τ).2 hr
    have eq := hm1 ⟨_, hr⟩ ⟨_, hr'⟩ (InfinitePlace.comap_mk _ _)
    have hcl : Cls a (trR (π0.parR ⟨_, hr⟩)) := by
      rw [← eq]; exact hP.1 hr'
    rw [(h.w4d K τ n a).1 (isReal_mk_iff.1 hr) _ hcl x]
    exact rightTranslate_comp_eq_smul (e_re he ⟨_, hr⟩ _) ((hc K n π0 hn).1 ⟨_, hr⟩ x.1 y (ArchimedeanWeilGroup.WeilGroupStructure.cases τ x) hy ψ hψ.1)
  · have hr : ¬ (InfinitePlace.mk τ).IsReal := fun q => no_real_complex (ringEquivRealOfIsReal q) E
    obtain ⟨E', cE', hE'', q⟩ := ex_co (n := n) he τ hr
    obtain rfl : E = E' := complex_unique _ E E' cE cE' (fun x => (hE' x).trans (hE'' x).symm)
    obtain ⟨ψ, hψ, rfl⟩ := mem φ hφ
    have hr' := fun q => hr ((real_comp σ τ).1 q)
    have hcl := hP.2 hr'
    rw [hat] at hcl
    rw [(h.w4d K τ n a).2 (fun q => hr (isReal_mk_iff.2 q)) _ hcl x]
    have c := not_isReal_iff_isComplex.1 hr
    rcases q with ⟨t, hj⟩ | ⟨t, hj⟩
    · have : π0.parameterAtEmbedding τ = π0.parC ⟨_, c⟩ := by
        unfold Cusp.parameterAtEmbedding; rw [dif_neg hr, if_pos t]
      rw [this]
      exact rightTranslate_comp_eq_smul (hj _) ((hc K n π0 hn).2 ⟨_, c⟩ x.1 y hxy ψ hψ.1)
    · have : π0.parameterAtEmbedding τ = cjC (π0.parC ⟨_, c⟩) := by
        unfold Cusp.parameterAtEmbedding; rw [dif_neg hr, if_neg t]; rfl
      rw [this, complexParameterDet_conj _ x.1 y hxy]
      have H := (hc K n π0 hn).2 ⟨_, c⟩ (ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star y)) (star y) rfl ψ hψ.1
      exact rightTranslate_comp_eq_smul ((hj _).trans (by rw [MonoidHom.comp_apply, cj_dia_eq_dia_star])) H
  · have hu0 := hU.1 hu
    refine (hpure 0).2 ?_
    rw [hat]
    intro p hp
    unfold Cusp.parameterAtEmbedding at hp
    split_ifs at hp with hr t
    · obtain ⟨b, hb, e1⟩ := res_re hp
      rw [e1]; exact realParameter_exponent_eq_zero_of_tempered hn hu0 he mem _ hr (ht'.2.1 _ hr) b hb
    · exact complexParameter_re_eq_zero_of_tempered₂ hn hu0 he mem _ _ (ht'.2.2 _ _) p hp
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hp
      exact complexParameter_re_eq_zero_of_tempered₂ hn hu0 he mem _ _ (ht'.2.2 _ _) b hb
end ArchimedeanWeilGroup
end
