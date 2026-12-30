import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Statement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.WhittakerCoefficients
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.ConjugationBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.AdelicFramePairing
open NumberField Matrix MeasureTheory Set Topology Function
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinSoluble.X.A12.Per.ConjugationFixedPoints
open AutomorphicRepresentationsGL
open RamanujanSelberg.AdelicModelIsomorphism (e isAdelicModelComparison_productModelEquiv psi)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK jG)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {n : ℕ}

theorem exists_slab_integral_eq_of_width [NeZero n] {b : ℝ} (hb : 1 < b) (μ : Measure (RankinSelbergTheory.G K n)) [μ.IsHaarMeasure] {D} (fd : RankinSelbergTheory.IsRationalFundamentalDomain n μ D) (μ₁ : Measure (G1 K (Fin n))) [μ₁.IsHaarMeasure]
    {D₁} (fd₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁) : ∃ c : ℝ, 0 < c ∧ ∀ F : RankinSelbergTheory.G K n → ℂ, (∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g) →
      (∀ (τ : ℝ) g, F (scA (aI τ) * g) = F g) → ∫ g in D, (RankinSelbergTheory.ad ⁻¹' Icc 1 b).indicator F g ∂μ = c * ∫ g in D₁, F g.1 ∂μ₁ := by
  obtain ⟨c, c0, hc⟩ := RankinSelbergTheory.D.split μ μ₁
  obtain ⟨fd', hc⟩ := hc D₁ fd₁
  have n0 := RankinSelbergTheory.archimedeanDimension_pos (K := K) (ι := Fin n)
  have l0 : 0 < Real.log b / RankinSelbergTheory.nd K (Fin n) := div_pos (Real.log_pos hb) n0
  refine ⟨c * (Real.log b / RankinSelbergTheory.nd K (Fin n)), by positivity, fun F inv cen => ?_⟩
  have sp (p : G1 K (Fin n) × ℝ) : (RankinSelbergTheory.ad ⁻¹' Icc 1 b).indicator F (RankinSelbergTheory.D.spl p) =
      F p.1.1 * (Icc 0 (Real.log b / RankinSelbergTheory.nd K (Fin n))).indicator (fun _ => (1 : ℂ)) p.2 := by
    have iff : RankinSelbergTheory.D.spl p ∈ RankinSelbergTheory.ad ⁻¹' Icc 1 b ↔ p.2 ∈ Icc 0 (Real.log b / RankinSelbergTheory.nd K (Fin n)) := by
      rw [mem_preimage, show RankinSelbergTheory.D.spl p = scA (aI p.2) * p.1.1 from rfl, RankinSelbergTheory.ad_eq, logNormDet_mul, tG_scA_aI, tG_eq_zero_of_mem_G1, add_zero, mem_Icc, mem_Icc, Real.one_le_exp_iff, mul_nonneg_iff_of_pos_left n0, le_div_iff₀' n0,
        Real.le_log_iff_exp_le (one_pos.trans hb)]
    by_cases h : RankinSelbergTheory.D.spl p ∈ RankinSelbergTheory.ad ⁻¹' Icc 1 b
    · rw [indicator_of_mem h, indicator_of_mem (iff.1 h), mul_one]; exact cen _ _
    · rw [indicator_of_notMem h, indicator_of_notMem (iff.not.1 h), mul_zero]
  rw [IsFundamentalDomain.setIntegral_eq fd fd', hc, integral_smul_nnreal_measure, RankinSelbergTheory.D.spl.measurableEmbedding.integral_map]
  · simp only [sp]
    rw [integral_prod_mul (fun g : G1 K (Fin n) => F g.1), integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le l0.le]
    simp only [NNReal.smul_def, Complex.real_smul, sub_zero, Complex.ofReal_mul]
    ring
  · rintro ⟨_, γ, h, rfl⟩ g
    show (RankinSelbergTheory.ad ⁻¹' Icc 1 b).indicator F (rationalToAdelicGL₄ K _ γ * g) = _
    simp only [indicator, mem_preimage, RankinSelbergTheory.ad_mul, RankinSelbergTheory.ad_rat, one_mul, inv]


theorem psi_cont : Continuous (psi (K := K)) :=
  ((continuous_pi RamanujanSelberg.AdelicModelIsomorphism.re_cont).prodMk (continuous_pi RamanujanSelberg.AdelicModelIsomorphism.co_cont)).prodMk RamanujanSelberg.AdelicModelIsomorphism.continuous_finiteAdelePart

theorem hom_ext {f g : AdeleRingProduct K →+* AdeleRingProduct L} (hf : Continuous f) (hg : Continuous g) (h : ∀ a, f (φK K a) = g (φK K a)) (x) : f x = g x := by
  refine Prod.ext (by_contra fun ne => ?_) (ext_ev fun w => ?_)
  · obtain ⟨C, c, hC⟩ := LocalHarmonicAnalysis.FlathNumberField.cocompact_field_in_adeles (K := K)
    obtain ⟨B, hB⟩ := c.exists_bound_of_continuousOn (f := fun x => (f x - g x).1) (hf.sub hg).fst.continuousOn
    obtain ⟨m, lt⟩ := exists_lt_nsmul (norm_sub_pos_iff.2 ne) B
    obtain ⟨q, hq⟩ := hC (m • x)
    have := hB _ hq
    rw [f.map_add, g.map_add, h, add_sub_add_right_eq_sub, map_nsmul, map_nsmul, ← nsmul_sub, Prod.smul_fst, RCLike.norm_nsmul ℝ] at this
    exact lt.not_ge this
  · have c {f : AdeleRingProduct K →+* AdeleRingProduct L} (hf : Continuous f) : Continuous fun x => ev w (f x).2 := (RestrictedProduct.continuous_eval w).comp hf.snd
    have k {f : AdeleRingProduct K →+* AdeleRingProduct L} (hf : Continuous f) (a : K) : ev w (f (x.1, algebraMap K _ a)).2 = ev w (f (φK K a)).2 :=
      TotallyDisconnectedSpace.eq_of_continuous _ ((c hf).comp (.prodMk_left (algebraMap K _ a))) x.1 (φK K a).1
    exact congrFun (strongApproximation_finiteAdeles.equalizer ((c hf).comp (.prodMk_right x.1)) ((c hg).comp (.prodMk_right x.1))
      (funext fun a => (k hf a).trans (by rw [h]; exact (k hg a).symm))) x.2

open CyclicBaseChange.E.TorusFrameConstruction in
theorem fixed_ring [Algebra K L] (E : _root_.CMBaseChange.Emb K L) (σ : L ≃ₐ[K] L) (tr : ∀ a, ∃ t, algebraMap K L t = a + σ a) {c : AdeleRingProduct L →+* AdeleRingProduct L} (hc : Continuous c)
    (rat : ∀ a, c (φK L a) = φK L (σ a)) : IsClosedEmbedding E.A ∧ ∀ y, c y = y ↔ ∃ x, E.A x = y := by
  rw [show E.A = iA K L from RingHom.ext (hom_ext (RankinSelbergTheory.AsC.A_cont E) continuous_adeleMap₃ fun a => (E.rat a).trans (adeleMap_algebraMap₄ a).symm)]
  have fix : ∀ x, c (iA K L x) = iA K L x := hom_ext (f := c.comp (iA K L)) (hc.comp continuous_adeleMap₃) continuous_adeleMap₃ fun a => by rw [RingHom.comp_apply, adeleMap_algebraMap₄, rat, σ.commutes]
  have b := Module.finBasis K L
  have inj : Injective (iA K L) := fun x y h =>
    congrFun ((AdelicFrameEquiv b).injective (a₁ := fun _ => x) (a₂ := fun _ => y) (by rw [adelicFrameEquiv_apply, adelicFrameEquiv_apply, Rb_apply_eq_sum, Rb_apply_eq_sum, h])) ⟨0, Module.finrank_pos⟩
  choose t ht using tr
  have key (y) (h : c y = y) : iA K L (φK K 2⁻¹ * ∑ i, (AdelicFrameEquiv b).symm y i * φK K (t (b i))) = y := by
    have : iA K L (∑ i, (AdelicFrameEquiv b).symm y i * φK K (t (b i))) = y + c y := by
      obtain ⟨x, rfl⟩ := (AdelicFrameEquiv b).surjective y
      rw [(AdelicFrameEquiv b).symm_apply_apply]
      simp only [adelicFrameEquiv_apply, Rb_apply_eq_sum, map_sum, map_mul, adeleMap_algebraMap₄, fix, rat, ht, map_add, mul_add, Finset.sum_add_distrib]
    rw [map_mul, this, h, mul_add, ← add_mul, ← map_add, ← map_add, show (2⁻¹ + 2⁻¹ : K) = 1 by norm_num, map_one, map_one, one_mul]
  exact ⟨LeftInverse.isClosedEmbedding (f := fun y => φK K 2⁻¹ * ∑ i, (AdelicFrameEquiv b).symm y i * φK K (t (b i))) (fun x => inj (key _ (fix x)))
    (continuous_const.mul (continuous_finset_sum _ fun i _ => ((continuous_apply i).comp (AdelicFrameEquiv b).symm.continuous).mul continuous_const)) continuous_adeleMap₃,
    fun y => ⟨fun h => ⟨_, key y h⟩, fun ⟨x, h⟩ => h ▸ fix x⟩⟩

theorem gl_lift {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} (inj : Injective f) (g : GL (Fin n) B) (h : ∀ i j, ∃ a, f a = g.val i j)
    (h' : ∀ i j, ∃ a, f a = g⁻¹.val i j) : ∃ x, GeneralLinearGroup.map f x = g := by
  choose a ha using h
  choose b hb using h'
  replace ha : (of a).map f = g.val := Matrix.ext ha
  replace hb : (of b).map f = g⁻¹.val := Matrix.ext hb
  refine ⟨⟨of a, of b, ?_, ?_⟩, Units.ext ha⟩ <;> apply Matrix.map_injective inj <;> simp [ha, hb]

theorem pull {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] {f : G →* H} (emb : IsClosedEmbedding f) {μ : Measure H} (ne : μ ≠ 0)
    (_ : IsFiniteMeasureOnCompacts μ) (sup : μ (f.range : Set H)ᶜ = 0) (inv : ∀ h ∈ f.range, μ.map (h * ·) = μ) {Γ : Subgroup G} {D} (fd : IsFundamentalDomain (Γ.map f) D μ) :
    ∃ ν : Measure G, ν.IsHaarMeasure ∧ IsFundamentalDomain Γ (f ⁻¹' D) ν ∧ ∀ F : H → ℂ, ∫ x in f ⁻¹' D, F (f x) ∂ν = ∫ x in D, F x ∂μ := by
  have me := emb.measurableEmbedding
  have mp : MeasurePreserving f (μ.comap f) μ := ⟨me.measurable, (me.map_comap μ).trans (Measure.restrict_eq_self_of_ae_mem sup)⟩
  have q := mp.quasiMeasurePreserving
  have : IsFiniteMeasureOnCompacts (μ.comap f) := ⟨fun _ c => (me.comap_apply ..).trans_lt (c.image emb.continuous).measure_lt_top⟩
  generalize μ.comap f = ν at *
  have : ν.IsMulLeftInvariant := ⟨fun g => me.map_injective <| by
    rw [Measure.map_map me.measurable (measurable_const_mul g), show f ∘ (g * ·) = (f g * ·) ∘ f from funext (f.map_mul g),
      ← Measure.map_map (measurable_const_mul _) me.measurable, mp.map_eq, inv _ ⟨g, rfl⟩]⟩
  have : NeZero ν := ⟨fun h => ne (by rw [← mp.map_eq, h, Measure.map_zero])⟩
  refine ⟨ν, {}, ⟨fd.1.preimage q, (q.ae fd.2).mono ?_, fun a b h => ?_⟩, fun F => mp.setIntegral_preimage_emb me F D⟩
  · rintro x ⟨⟨_, g, m, rfl⟩, h⟩
    exact ⟨⟨g, m⟩, show f (g * x) ∈ D by rwa [map_mul]⟩
  · refine ((fd.3 ((Γ.equivMapOfInjective f emb.injective).injective.ne h)).preimage q).mono ?_ ?_ <;>
      rintro _ ⟨x, m, rfl⟩ <;> exact ⟨f x, m, (f.map_mul ..).symm⟩

open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (E : _root_.CMBaseChange.Emb (maximalRealSubfield k) k)

theorem ab_eq (x : RamanujanSelberg.G k n) : ab x = RankinSelbergTheory.ad (e x) := by
  classical
  have : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  rw [RankinSelbergTheory.ad, abI, Fintype.prod_empty, one_mul, mul_comm]
  unfold ab
  refine congrArg₂ (· * ·) (finprod_congr fun w => ?_) (Fintype.prod_equiv (Equiv.subtypeUnivEquiv IsTotallyComplex.isComplex).symm _ _ fun w => ?_)
  · exact congrArg (‖·‖) ((AutomorphicRepresentationsGL.ev w).map_det (e x).2.val).symm
  · exact congrArg (‖Matrix.det ·‖ ^ 2) (show ArtinGalois.SliceCentralCharacter.cI w x = ((e x).1.2 ⟨w, IsTotallyComplex.isComplex w⟩).val from rfl)

theorem fixed : IsClosedEmbedding E.A ∧ ∀ y, g.c y = y ↔ ∃ x, E.A x = psi y := by
  obtain ⟨c, hc, h⟩ : ∃ c : AdeleRingProduct k →+* AdeleRingProduct k, Continuous c ∧ ∀ y, c (psi y) = psi (g.c y) :=
    ⟨((psi.symm.trans g.c).trans psi).toRingHom, psi_cont.comp (g.hc.1.comp RamanujanSelberg.AdelicModelIsomorphism.psi_symm_cont), fun y => congrArg (psi <| g.c ·) (psi.symm_apply_apply y)⟩
  exact (fixed_ring E (IsCMField.complexConj k) (fun a => ⟨⟨_, (IsCMField.complexConj_eq_self_iff k (a + IsCMField.complexConj k a)).1 (by simp [add_comm])⟩, rfl⟩) hc
    fun a => by rw [← Norm.psi_algebraMap, h, g.hc.2, Norm.psi_algebraMap]).imp_right fun H y => by rw [← H, h, psi.injective.eq_iff]

theorem exists_inc (n : ℕ) : ∃ f : RankinSelbergTheory.G (maximalRealSubfield k) n →* RamanujanSelberg.G k n, (∀ x, e (f x) = E.ι x) ∧ IsClosedEmbedding f ∧ f.range = ConjugationFixedSubgroup g n ∧
    (RankinSelbergTheory.ΓR (maximalRealSubfield k) n n).map f = RationalGeneralLinear k n ⊓ ConjugationFixedSubgroup g n := by
  obtain ⟨emb, fix⟩ := fixed g E
  obtain ⟨f, hf⟩ : ∃ f : RankinSelbergTheory.G (maximalRealSubfield k) n →* RamanujanSelberg.G k n, ∀ x, e (f x) = E.ι x := ⟨e.symm.toMonoidHom.comp E.ι, fun _ => e.apply_symm_apply _⟩
  have mem {y : RamanujanSelberg.G k n} : y ∈ ConjugationFixedSubgroup g n ↔ ∀ i j, g.c (y.val i j) = y.val i j := Units.ext_iff.trans Matrix.ext_iff.symm
  have inn (x) : f x ∈ ConjugationFixedSubgroup g n := mem.2 fun i j => (fix _).2 ⟨(jG x).val i j, by rw [← Norm.jG_e_apply_eq_psi, hf, RankinSelbergTheory.AsC.jG_iota_eq_map]; rfl⟩
  refine ⟨f, hf, ?_, le_antisymm (range_subset_iff.2 inn) fun y m => ?_, le_antisymm ?_ ?_⟩
  · refine (LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.comp (e (K := k) (n := n)).toHomeomorph.isClosedEmbedding).of_comp_iff.1 ?_
    convert (emb.generalLinearGroup_map (n := Fin n)).comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG using 1
    exact funext fun x => (congrArg jG (hf x)).trans (RankinSelbergTheory.AsC.jG_iota_eq_map E x)
  · obtain ⟨x, h⟩ := gl_lift emb.injective (jG (e y)) (fun i j => (fix _).1 (mem.1 m i j)) fun i j => (fix _).1 (mem.1 (Subgroup.inv_mem _ m) i j)
    exact ⟨LocalHarmonicAnalysis.FlathNumberField.tG x, e.injective (LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by rw [hf, RankinSelbergTheory.AsC.jG_iota_eq_map, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, h]))⟩
  · rintro _ ⟨_, ⟨γ, -, rfl⟩, rfl⟩
    exact ⟨(Norm.e_mem_rat _).1 ⟨_, ((hf _).trans (RankinSelbergTheory.AsC.ι_rat E γ)).symm⟩, inn _⟩
  · rintro _ ⟨⟨γ, rfl⟩, m⟩
    have re (a : k) (h : g.c (algebraMap k _ a) = algebraMap k _ a) : ∃ b, algebraMap (maximalRealSubfield k) k b = a :=
      ⟨⟨a, (IsCMField.complexConj_eq_self_iff k a).1 (AdeleRing.algebraMap_injective (𝓞 k) k ((g.hc.2 a).symm.trans h))⟩, rfl⟩
    obtain ⟨x, h⟩ := gl_lift (algebraMap (maximalRealSubfield k) k).injective γ (fun i j => re _ (mem.1 m i j)) fun i j => re _ (mem.1 (Subgroup.inv_mem _ m) i j)
    exact ⟨_, Norm.mem_ΓR.2 ⟨x, rfl⟩, e.injective (by rw [hf, RankinSelbergTheory.AsC.ι_rat, h, RamanujanSelberg.AdelicModelIsomorphism.e_rat isAdelicModelComparison_productModelEquiv])⟩

theorem slabPeriod_eq_const_mul_integral [NeZero n] {d : UnfoldingMeasureData g n} (hd : d.IsAdmissibleMeasureData) (μ : Measure (G1 (maximalRealSubfield k) (Fin n))) [μ.IsHaarMeasure] {D}
    (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 (maximalRealSubfield k) (Fin n)) D μ) : ∃ c : ℝ, 0 < c ∧ ∀ φ : RankinSelbergTheory.G k n → ℂ, (∀ γ x, φ (rationalToAdelicGL₄ k _ γ * x) = φ x) →
      (∀ (t : ℝ) x, φ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * x) = φ x) → globalPeriod d (fun y => φ (e y)) = c * ∫ x in D, φ (E.ι x.1) ∂μ := by
  have : BorelSpace (RamanujanSelberg.G k n) := ⟨rfl⟩
  obtain ⟨f, hf, emb, r, q⟩ := exists_inc g E n
  obtain ⟨ne, fin, sup, inv, fd, -⟩ := hd
  rw [← r] at sup inv
  rw [← q] at fd
  obtain ⟨ν, _, fd, int⟩ := pull emb ne fin sup (inv · · |>.1) fd
  obtain ⟨c, pos, h⟩ := exists_slab_integral_eq_of_width Real.one_lt_sqrt_two ν fd μ hD
  have sl : (determinantSlab₂ : Set (RamanujanSelberg.G k n)) = (RankinSelbergTheory.ad ∘ e) ⁻¹' Icc 1 2 := Set.ext fun x => iff_of_eq (congrArg (· ∈ Icc 1 2) (ab_eq x))
  refine ⟨c, pos, fun φ a b => ?_⟩
  rw [← h (φ <| E.ι ·) (fun _ _ => by rw [E.ι.map_mul, RankinSelbergTheory.AsC.ι_rat, a]) fun _ _ => by rw [E.ι.map_mul, RankinSelbergTheory.AsC.ι_sc, RankinSelbergTheory.AsC.iA_aI, b],
    globalPeriod, ← setIntegral_indicator (by rw [sl]; exact (isClosed_Icc.preimage (RankinSelbergTheory.ad_cont.comp e.continuous)).measurableSet), ← int]
  refine integral_congr_ae (.of_forall fun x => indicator_eq_indicator ?_ (congrArg φ (hf x)))
  rw [sl, mem_preimage, Function.comp_apply, hf, RankinSelbergTheory.AsC.ad_ι]
  exact (one_le_sq_iff₀ (RankinSelbergTheory.ad_pos x).le).and (Real.le_sqrt' (RankinSelbergTheory.ad_pos x)).symm

end ArtinSoluble.X.A12.Per.ConjugationFixedPoints
