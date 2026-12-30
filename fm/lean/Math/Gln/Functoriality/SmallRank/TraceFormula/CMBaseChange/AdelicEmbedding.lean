import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.ArchimedeanStatements
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.Main
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L} (b : CMBaseChangeDatum σ m n T N wI)
theorem θS_val (g : FiniteAdelicGLAwayFrom₂ n b.SL) : (b.θS g).1 = GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH σ.toRingEquiv) g.1 :=
  (congrArg Prod.snd (b.θ_S g)).trans (congrArg Prod.snd (AutomorphicRepresentationsGL.adelicTransport_finite σ.toRingEquiv g.1))
theorem galoisTwist_awayEmbedding (hx : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (hext : ∀ g g' : GF L n, (∀ v, cp v g = cp v g') → g = g') (g : FiniteAdelicGLAwayFrom₂ n (T ∪ N)) : b.θS (b.jS g) = b.jS g := by
  refine Subtype.ext (hext _ _ fun y => ?_)
  obtain ⟨u, ι, hι⟩ := hx (AutomorphicRepresentationsGL.plE σ.toRingEquiv y)
  have e1 : IsExt ((AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv y).toRingHom.comp ι) := ⟨(AutomorphicRepresentationsGL.continuous_completionTransportEquiv y).comp hι.1, fun a => by
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hι.2]
    exact (AutomorphicRepresentationsGL.completionTransportEquiv_toV y _).trans (congrArg _ (σ.commutes a))⟩
  rw [θS_val, cp_generalLinearGroup_map, b.j_S g u y _ e1, show (AutomorphicRepresentationsGL.ev y).comp (AutomorphicRepresentationsGL.afH σ.toRingEquiv) =
    (AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv y).toRingHom.comp (AutomorphicRepresentationsGL.ev (AutomorphicRepresentationsGL.plE σ.toRingEquiv y)) from rfl, ← generalLinearGroup_map_map]
  change GeneralLinearGroup.map _ (cp _ (b.jS g).1) = _
  rw [b.j_S g u _ ι hι, generalLinearGroup_map_map]
theorem galoisTwist_archimedeanEmbedding (x : ArchimedeanGL₄ F n) : θR L n (jR n wI x) = jR n wI x :=
  Prod.ext rfl (funext fun y => Units.ext (Matrix.ext fun i j => Complex.conj_ofReal _))
def pL : (CMLocalGLProduct n T × ∀ u : N, GLv (Fin n) u.1) × (FiniteAdelicGLAwayFrom₂ n (T ∪ N) × ArchimedeanGL₄ F n) →*
    ((Fin (m + 1) → CMLocalGLProduct n T) × ∀ u : N, GLv (Fin n) (b.w u)) × (FiniteAdelicGLAwayFrom₂ n b.SL × ArchimedeanGL₄ L n) :=
  ((MonoidHom.pi fun _ => (MonoidHom.fst _ _).comp (MonoidHom.fst _ _)).prod
    (MonoidHom.pi fun u => ((b.le u).j n).comp ((Pi.evalMonoidHom _ u).comp ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))))).prod
    ((b.jS.comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))).prod
      ((jR n wI).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))))
theorem componentEmbedding_apply (y) : pL b y = ((fun _ => y.1.1, fun u => (b.le u).j n (y.1.2 u)), (b.jS y.2.1, jR n wI y.2.2)) := rfl
def iota : GA F (Fin n) →* GA L (Fin n) := b.eL.symm.toMulEquiv.toMonoidHom.comp ((pL b).comp b.eF.toMulEquiv.toMonoidHom)
theorem extSplitting_iota (g : GA F (Fin n)) : b.eL (iota b g) = pL b (b.eF g) := b.eL.apply_symm_apply _
theorem iota_rat (γ : GL (Fin n) F) : iota b (rationalToAdelicGL₄ F _ γ) = rationalToAdelicGL₄ L _ (GeneralLinearGroup.map (algebraMap F L) γ) :=
  b.eL.injective (by rw [extSplitting_iota, b.rat, componentEmbedding_apply, b.F_inf])
theorem baseSplitting_central_split_eq_one (t : ℝ) : (b.eF (scA (aI t))).1.1 = 1 :=
  funext fun u => by rw [b.F_T, scalarIdele_archimedean_snd]; exact map_one _
theorem baseSplitting_central_nonsplit_eq_one (t : ℝ) : (b.eF (scA (aI t))).1.2 = 1 :=
  funext fun u => by rw [b.F_N, scalarIdele_archimedean_snd]; exact map_one _
theorem baseSplitting_central_away_eq_one (hext : ∀ g g' : GF F n, (∀ v, cp v g = cp v g') → g = g') (t : ℝ) : (b.eF (scA (aI t))).2.1 = 1 := by
  refine Subtype.ext (hext _ _ fun w => ?_)
  by_cases hw : w ∈ T ∪ N
  · rw [component_eq_one_of_mem _ hw]; exact (component_eq_one_of_mem 1 hw).symm
  · rw [b.F_S _ w hw, scalarIdele_archimedean_snd]; rfl
theorem iota_a (hext : ∀ g g' : GF F n, (∀ v, cp v g = cp v g') → g = g') (t : ℝ) :
    iota b (scA (aI t)) = scA (aI t) :=
  b.eL.injective (by
    rw [extSplitting_iota, b.cen, componentEmbedding_apply, baseSplitting_central_split_eq_one, baseSplitting_central_nonsplit_eq_one, baseSplitting_central_away_eq_one b hext, b.F_inf]
    exact Prod.ext (Prod.ext rfl (funext fun u => map_one _)) (Prod.ext (map_one _) rfl))
theorem iota_emb [T2Space (CMLocalGLProduct n T)] (hj : ∀ u, Topology.IsClosedEmbedding ((b.le u).j n))
    (hjS : Topology.IsClosedEmbedding b.jS) (hjR : Topology.IsClosedEmbedding (jR n wI)) :
    Topology.IsClosedEmbedding (iota b) := by
  have hd : Topology.IsClosedEmbedding (fun y : CMLocalGLProduct n T => fun _ : Fin (m + 1) => y) :=
    Function.LeftInverse.isClosedEmbedding (f := fun x => x 0) (fun _ => rfl) (continuous_apply 0) (by fun_prop)
  have hp : Topology.IsClosedEmbedding (pL b) :=
    (hd.prodMap (Topology.IsClosedEmbedding.piMap fun u => hj u)).prodMap (hjS.prodMap hjR)
  exact b.eL.symm.toHomeomorph.isClosedEmbedding.comp (hp.comp b.eF.toHomeomorph.isClosedEmbedding)
theorem extSplitting_twistedNorm (d : ℕ) (x : GA L (Fin n)) : b.eL (nrm (th σ n) d x) =
    ((nrm (GeometricComparison.shift (CMLocalGLProduct n T) m) d (b.eL x).1.1, fun u => nrm ((b.le u).θ n) d ((b.eL x).1.2 u)),
      (nrm b.θS d (b.eL x).2.1, nrm (θR L n) d (b.eL x).2.2)) := by
  have h1 := nrm_map (th σ n) (GeometricComparison.shift (CMLocalGLProduct n T) m) (((MonoidHom.fst _ _).comp (MonoidHom.fst _ _)).comp
    b.eL.toMulEquiv.toMonoidHom) (fun x => by simp only [MonoidHom.comp_apply]; erw [th_apply, b.cj]; rfl) d x
  have h2 := fun u : N => nrm_map (th σ n) ((b.le u).θ n) (((Pi.evalMonoidHom _ u).comp ((MonoidHom.snd _ _).comp
    (MonoidHom.fst _ _))).comp b.eL.toMulEquiv.toMonoidHom) (fun x => by simp only [MonoidHom.comp_apply]; erw [th_apply, b.cj]; rfl) d x
  have h3 := nrm_map (th σ n) b.θS (((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)).comp b.eL.toMulEquiv.toMonoidHom)
    (fun x => by simp only [MonoidHom.comp_apply]; erw [th_apply, b.cj]; rfl) d x
  have h4 := nrm_map (th σ n) (θR L n) (((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)).comp b.eL.toMulEquiv.toMonoidHom)
    (fun x => by simp only [MonoidHom.comp_apply]; erw [th_apply, b.cj]; exact congrArg (θR L n) (b.L_inf x).symm) d x
  exact Prod.ext (Prod.ext h1 (funext h2)) (Prod.ext h3 h4)
theorem nrm_δL (hσ : orderOf σ = m + 1) (hext : ∀ g g' : GF F n, (∀ v, cp v g = cp v g') → g = g')
    (γ : GL (Fin n) F) (δ : GL (Fin n) L)
    (hδ : nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ) (c : ℝ) (k : ℤ) :
    nrm (th σ n) (m + 1) (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) = iota b (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k) := by
  rw [nrm_mul_cen _ _ _ _ (by rw [map_zpow, th_a]) (a_cen c k), map_mul, map_zpow, iota_rat,
    show ((m : ℝ) + 1) * c = ((m + 1 : ℕ) : ℝ) * c by push_cast; ring, scalarIdele_natCast_mul, map_pow, iota_a b hext,
    ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm k]
  congr 1
  rw [← nrm_map (GeneralLinearGroup.map σ.toRingHom) (th σ n) (rationalToAdelicGL₄ L (Fin n)) (fun x => (th_rat x).symm), hδ]
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.GeometricComparison
open Subgroup (mem_centralizer_singleton_iff)
section tor
variable {G A C D ι : Type} {B : ι → Type} [Group G] [Group A] [Group C] [Group D] [∀ u, Group (B u)] [TopologicalSpace G]
  [TopologicalSpace A] [TopologicalSpace C] [TopologicalSpace D] [∀ u, TopologicalSpace (B u)] [IsTopologicalGroup G]
  [IsTopologicalGroup A] [IsTopologicalGroup C] [IsTopologicalGroup D] [∀ u, IsTopologicalGroup (B u)]
  (e : G ≃ₜ* (A × ∀ u, B u) × (C × D)) (g : G)
def centralizerProductEquiv : ElementCentralizer g ≃ₜ* (ElementCentralizer (e g).1.1 × ∀ u, ElementCentralizer ((e g).1.2 u)) × (ElementCentralizer (e g).2.1 × ElementCentralizer (e g).2.2) where
  toFun t := by
    have h : e t * e g = e g * e t := by rw [← map_mul, ← map_mul, mem_centralizer_singleton_iff.1 t.2]
    exact ((⟨(e t).1.1, mem_centralizer_singleton_iff.2 (congrArg (·.1.1) h)⟩,
      fun u => ⟨(e t).1.2 u, mem_centralizer_singleton_iff.2 (congrFun (congrArg (·.1.2) h) u)⟩),
      (⟨(e t).2.1, mem_centralizer_singleton_iff.2 (congrArg (·.2.1) h)⟩,
       ⟨(e t).2.2, mem_centralizer_singleton_iff.2 (congrArg (·.2.2) h)⟩))
  invFun t := ⟨e.symm ((t.1.1.1, fun u => (t.1.2 u).1), (t.2.1.1, t.2.2.1)), mem_centralizer_singleton_iff.2 (e.injective (by
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact Prod.ext (Prod.ext (mem_centralizer_singleton_iff.1 t.1.1.2)
      (funext fun u => mem_centralizer_singleton_iff.1 (t.1.2 u).2))
      (Prod.ext (mem_centralizer_singleton_iff.1 t.2.1.2) (mem_centralizer_singleton_iff.1 t.2.2.2))))⟩
  left_inv t := Subtype.ext (by simp)
  right_inv t := by simp
  map_mul' s t := by ext <;> simp
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.prodMk ?_ (continuous_pi fun u => ?_)) (Continuous.prodMk ?_ ?_) <;>
      refine Continuous.subtype_mk ?_ _ <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (e.symm.continuous.comp ?_) _; fun_prop
end tor
section prp
variable {T H T' H' : Type} [Group T] [Group H] [Group T'] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
theorem proper_prodMap {i : T →* H} {i' : T' →* H'} {θ : H →* H} {θ' : H' →* H'} {δ : H} {δ' : H'}
    (h : IsTwistedConjProperMod i θ δ) (h' : IsTwistedConjProperMod i' θ' δ') : IsTwistedConjProperMod (i.prodMap i') (θ.prodMap θ') (δ, δ') := by
  intro Q hQ
  obtain ⟨C₁, hC₁, hx₁⟩ := h _ (hQ.image continuous_fst)
  obtain ⟨C₂, hC₂, hx₂⟩ := h' _ (hQ.image continuous_snd)
  refine ⟨C₁ ×ˢ C₂, hC₁.prod hC₂, fun x hxQ => ?_⟩
  obtain ⟨t₁, q₁, hq₁, e₁⟩ := hx₁ x.1 ⟨_, hxQ, rfl⟩
  obtain ⟨t₂, q₂, hq₂, e₂⟩ := hx₂ x.2 ⟨_, hxQ, rfl⟩
  exact ⟨(t₁, t₂), (q₁, q₂), ⟨hq₁, hq₂⟩, Prod.ext e₁ e₂⟩
end prp
theorem continuous_hasCompactSupport_prod_mul {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {φ : X → ℂ} {ψ : Y → ℂ}
    (h : Continuous φ ∧ HasCompactSupport φ) (h' : Continuous ψ ∧ HasCompactSupport ψ) :
    Continuous (fun y : X × Y => φ y.1 * ψ y.2) ∧ HasCompactSupport (fun y : X × Y => φ y.1 * ψ y.2) := by
  refine ⟨(h.1.comp continuous_fst).mul (h'.1.comp continuous_snd), HasCompactSupport.intro (h.2.prod h'.2) fun y hy => ?_⟩
  simp only [Set.mem_prod, not_and_or] at hy
  rcases hy with hy | hy
  · rw [image_eq_zero_of_notMem_tsupport hy]; simp
  · rw [image_eq_zero_of_notMem_tsupport hy]; simp
section fac
variable {H A C D ι T TA TC TD : Type} {B TB : ι → Type} [Fintype ι]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
  [Group C] [TopologicalSpace C] [MeasurableSpace C] [LG C] [Group D] [TopologicalSpace D] [MeasurableSpace D] [LG D]
  [∀ u, Group (B u)] [∀ u, TopologicalSpace (B u)] [∀ u, MeasurableSpace (B u)] [∀ u, LG (B u)]
  [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group TA] [TopologicalSpace TA] [MeasurableSpace TA] [LG TA]
  [Group TC] [TopologicalSpace TC] [MeasurableSpace TC] [LG TC] [Group TD] [TopologicalSpace TD] [MeasurableSpace TD] [LG TD]
  [∀ u, Group (TB u)] [∀ u, TopologicalSpace (TB u)] [∀ u, MeasurableSpace (TB u)] [∀ u, LG (TB u)]
theorem oi2 (hQT : QuotientIntegralTransport) (hQM : QuotientIntegralExistence) (νC : Measure TC) [IsTwoSidedHaarMeasure νC] (μC : Measure C) [IsTwoSidedHaarMeasure μC] (νD : Measure TD) [IsTwoSidedHaarMeasure νD]
    (μD : Measure D) [IsTwoSidedHaarMeasure μD] (iC : TC →* C) (hiC : Topology.IsClosedEmbedding iC) (iD : TD →* D)
    (hiD : Topology.IsClosedEmbedding iD) (θC : C →* C) (θD : D →* D) (cC : Continuous θC) (cD : Continuous θD)
    (δC : C) (δD : D) (fC : ∀ t, (θC (iC t))⁻¹ * δC * iC t = δC) (fD : ∀ t, (θD (iD t))⁻¹ * δD * iD t = δD)
    (pC : IsTwistedConjProperMod iC θC δC) (pD : IsTwistedConjProperMod iD θD δD) (φC : C → ℂ) (φD : D → ℂ) (gC : Continuous φC ∧ HasCompactSupport φC)
    (gD : Continuous φD ∧ HasCompactSupport φD) :
    TwistedOrbitalIntegral₂ (iC.prodMap iD) (νC.prod νD) (μC.prod μD) (θC.prodMap θD) (δC, δD) (fun y => φC y.1 * φD y.2) =
      TwistedOrbitalIntegral₂ iC νC μC θC δC φC * TwistedOrbitalIntegral₂ iD νD μD θD δD φD := by
  have jC := int_tw hQM νC μC iC hiC θC cC _ φC gC.1 gC.2 fC pC
  have jD := int_tw hQM νD μD iD hiD θD cD _ φD gD.1 gD.2 fD pD
  have mC : Measurable (fun y => φC ((θC y)⁻¹ * δC * y)) := (gC.1.comp (by fun_prop)).measurable
  have mD : Measurable (fun y => φD ((θD y)⁻¹ * δD * y)) := (gD.1.comp (by fun_prop)).measurable
  exact ((hQT TC C νC μC iC hiC TD D νD μD iD hiD).2.2 _ _ mC (inv_tw iC θC _ φC fC) mD (inv_tw iD θD _ φD fD) jC jD).2
theorem twistedOrbitalIntegral_four_factors (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hQM : QuotientIntegralExistence) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (μA : Measure A) [IsTwoSidedHaarMeasure μA]
    (μB : ∀ u, Measure (B u)) [∀ u, IsTwoSidedHaarMeasure (μB u)] (μC : Measure C) [IsTwoSidedHaarMeasure μC] (μD : Measure D) [IsTwoSidedHaarMeasure μD]
    (e : H ≃ₜ* (A × ∀ u, B u) × (C × D)) (he : μ.map e = (μA.prod (Measure.pi μB)).prod (μC.prod μD))
    (i : T →* H) (hi : Topology.IsClosedEmbedding i) (iA : TA →* A) (hiA : Topology.IsClosedEmbedding iA)
    (iB : ∀ u, TB u →* B u) (hiB : ∀ u, Topology.IsClosedEmbedding (iB u)) (iC : TC →* C)
    (hiC : Topology.IsClosedEmbedding iC) (iD : TD →* D) (hiD : Topology.IsClosedEmbedding iD)
    (s : T ≃ₜ* (TA × ∀ u, TB u) × (TC × TD)) (hs : ∀ t, e (i t) = prodPiProdMonoidHom iA iB (iC.prodMap iD) (s t))
    (νA : Measure TA) [IsTwoSidedHaarMeasure νA] (νB : ∀ u, Measure (TB u)) [∀ u, IsTwoSidedHaarMeasure (νB u)] (νC : Measure TC) [IsTwoSidedHaarMeasure νC]
    (νD : Measure TD) [IsTwoSidedHaarMeasure νD] [IsTwoSidedHaarMeasure (((νA.prod (Measure.pi νB)).prod (νC.prod νD)).map s.symm)]
    (θ : H →* H) (θA : A →* A) (θB : ∀ u, B u →* B u) (θC : C →* C) (θD : D →* D) (cA : Continuous θA)
    (cB : ∀ u, Continuous (θB u)) (cC : Continuous θC) (cD : Continuous θD)
    (hθ : ∀ x, e (θ x) = ((θA (e x).1.1, fun u => θB u ((e x).1.2 u)), (θC (e x).2.1, θD (e x).2.2))) (δ : H)
    (fA : ∀ t, (θA (iA t))⁻¹ * (e δ).1.1 * iA t = (e δ).1.1)
    (fB : ∀ u t, (θB u (iB u t))⁻¹ * (e δ).1.2 u * iB u t = (e δ).1.2 u)
    (fC : ∀ t, (θC (iC t))⁻¹ * (e δ).2.1 * iC t = (e δ).2.1)
    (fD : ∀ t, (θD (iD t))⁻¹ * (e δ).2.2 * iD t = (e δ).2.2)
    (pA : IsTwistedConjProperMod iA θA (e δ).1.1) (pB : ∀ u, IsTwistedConjProperMod (iB u) (θB u) ((e δ).1.2 u)) (pC : IsTwistedConjProperMod iC θC (e δ).2.1)
    (pD : IsTwistedConjProperMod iD θD (e δ).2.2) (φA : A → ℂ) (φB : ∀ u, B u → ℂ) (φC : C → ℂ) (φD : D → ℂ)
    (gA : Continuous φA ∧ HasCompactSupport φA) (gB : ∀ u, Continuous (φB u) ∧ HasCompactSupport (φB u))
    (gC : Continuous φC ∧ HasCompactSupport φC) (gD : Continuous φD ∧ HasCompactSupport φD) :
    Integrable (fun x => (fun y => φA (e y).1.1 * (∏ u, φB u ((e y).1.2 u)) * (φC (e y).2.1 * φD (e y).2.2)) ((θ x)⁻¹ * δ * x))
      (qm i (((νA.prod (Measure.pi νB)).prod (νC.prod νD)).map s.symm) μ) ∧
    TwistedOrbitalIntegral₂ i (((νA.prod (Measure.pi νB)).prod (νC.prod νD)).map s.symm) μ θ δ
      (fun y => φA (e y).1.1 * (∏ u, φB u ((e y).1.2 u)) * (φC (e y).2.1 * φD (e y).2.2)) =
      TwistedOrbitalIntegral₂ iA νA μA θA (e δ).1.1 φA * (∏ u, TwistedOrbitalIntegral₂ (iB u) (νB u) (μB u) (θB u) ((e δ).1.2 u) (φB u)) *
        (TwistedOrbitalIntegral₂ iC νC μC θC (e δ).2.1 φC * TwistedOrbitalIntegral₂ iD νD μD θD (e δ).2.2 φD) := by
  obtain ⟨h1, h2⟩ := side hQT hQP hQM μ μA μB (μC.prod μD) e he i hi iA hiA iB hiB (iC.prodMap iD) (hiC.prodMap hiD)
    s hs νA νB (νC.prod νD) θ θA θB (θC.prodMap θD) cA cB (cC.prodMap cD) hθ δ fA fB
    (fun t => Prod.ext (fC t.1) (fD t.2)) pA pB (proper_prodMap pC pD) φA φB (fun y => φC y.1 * φD y.2) gA gB (continuous_hasCompactSupport_prod_mul gC gD)
  exact ⟨h1, h2.trans (by
    rw [show TwistedOrbitalIntegral₂ (iC.prodMap iD) (νC.prod νD) (μC.prod μD) (θC.prodMap θD) (e δ).2 (fun y => φC y.1 * φD y.2) = _ from
      oi2 hQT hQM νC μC νD μD iC hiC iD hiD θC θD cC cD _ _ fC fD pC pD φC φD gC gD])⟩
end fac
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison
theorem sep_scal {K : Type} [Field K] {n : ℕ} (g : GL (Fin n) K) (u : Kˣ) (h : g.val.charpoly.Separable) :
    (g * GeneralLinearGroup.scalar (Fin n) u).val.charpoly.Separable := by
  have e0 : (g * GeneralLinearGroup.scalar (Fin n) u).val = (u : K) • g.val := by
    ext i j
    simp [GeneralLinearGroup.scalar, Matrix.scalar_apply, mul_comm]
  rw [e0]
  set M := g.val
  let f : K[X] →+* K[X] := Polynomial.compRingHom (C ((u⁻¹ : Kˣ) : K) * X)
  have hf : ∀ p : K[X], f p = p.comp (C ((u⁻¹ : Kˣ) : K) * X) := fun _ => rfl
  have hc : C ((u⁻¹ : Kˣ) : K) * C (u : K) = 1 := by rw [← C_mul]; simp
  have hm : (charmatrix M).map f = (C ((u⁻¹ : Kˣ) : K)) • charmatrix ((u : K) • M) := by
    ext1 i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, charmatrix_apply_eq, hf, sub_comp, X_comp, C_comp]
      rw [mul_sub, C_mul (a := (u : K)), ← mul_assoc, hc, one_mul]
    · simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, charmatrix_apply_ne _ _ _ hij, hf, neg_comp, C_comp]
      rw [mul_neg, C_mul (a := (u : K)), ← mul_assoc, hc, one_mul]
  have e1 : f M.charpoly = (C ((u⁻¹ : Kˣ) : K)) ^ n * ((u : K) • M).charpoly := by
    have := RingHom.map_det f (charmatrix M)
    rw [Matrix.charpoly, this]
    change ((charmatrix M).map f).det = _
    rw [hm, Matrix.det_smul, Fintype.card_fin]; rfl
  have hu : IsUnit (C ((u⁻¹ : Kˣ) : K)) := (u⁻¹.isUnit).map C
  have c1 : IsCoprime (f M.charpoly) (f (derivative M.charpoly)) := (show IsCoprime _ _ from h).map f
  have hd : derivative (f M.charpoly) = C ((u⁻¹ : Kˣ) : K) * f (derivative M.charpoly) := by
    rw [hf, hf, derivative_comp]; simp
  have c2 : IsCoprime (f M.charpoly) (derivative (f M.charpoly)) := by
    rw [hd]; exact (isCoprime_mul_unit_left_right hu _ _).2 c1
  rw [e1, ← C_pow, derivative_C_mul] at c2
  exact (isCoprime_mul_unit_left (by rw [C_pow]; exact hu.pow n) _ _).1 c2
theorem central_zpow_archimedean_commute {K : Type} [Field K] [NumberField K] {n : ℕ} (t : ℝ) (k : ℤ) (w : ArchimedeanGL₄ K n) :
    Commute ((scA (aI t) : GA K (Fin n)) ^ k).1 w := by
  have := (a_cen t k ((w, 1) : GA K (Fin n))).eq
  exact congrArg Prod.fst this
theorem a_inf {K : Type} [Field K] [NumberField K] {n : ℕ} (t : ℝ) (k : ℤ) (w : RP K) :
    ((scA (aI t) : GA K (Fin n)) ^ k).1.1 w =
      GeneralLinearGroup.scalar (Fin n) ((Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) ^ k) := by
  let ψ : GA K (Fin n) →* GL (Fin n) ℝ := (Pi.evalMonoidHom _ w).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))
  exact (map_zpow ψ _ k).trans (map_zpow (GeneralLinearGroup.scalar (Fin n)) _ k).symm
theorem reg {K : Type} [Field K] [NumberField K] {n : ℕ} (γ : GL (Fin n) K) (hγ : γ.val.charpoly.Separable) (t : ℝ) (k : ℤ) :
    IsRegularSemisimpleAtRealPlaces (rationalToAdelicGL₄ K _ γ * (scA (aI t) : GA K (Fin n)) ^ k).1 := fun w => by
  rw [show (rationalToAdelicGL₄ K _ γ * (scA (aI t) : GA K (Fin n)) ^ k).1.1 w =
    GeneralLinearGroup.map (AutomorphicRepresentationsGL.reE w) γ * ((scA (aI t) : GA K (Fin n)) ^ k).1.1 w from rfl, a_inf]
  exact sep_scal _ _ (sep_map _ γ hγ)
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L} (b : CMBaseChangeDatum σ m n T N wI)
theorem unimodular_haar_localProduct (m₀ : Measure (CMLocalGLProduct n T)) [m₀.IsHaarMeasure] : IsTwoSidedHaarMeasure m₀ :=
  of_haar (Measure.pi fun v : T => mv n v.1) m₀
section comp
variable (hAP : AdelicToriProperties) (hn : 0 < n) {γ : GL (Fin n) F} (hγ : γ.val.charpoly.Separable)
include hAP hn hγ
theorem split_centralizer_proper_and_comm : IsTwistedConjProperMod (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype id (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 ∧
    ∀ x ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1, ∀ y ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1, x * y = y * x := by
  have h2 : ∀ u : T, (((b.eF (rationalToAdelicGL₄ F _ γ)).1.1 u).val.charpoly.Separable) := fun u => by
    rw [b.F_T, component_rational_eq_map]; exact sep_map _ γ hγ
  exact ⟨ProperConjugation.prp_centralizer_pi fun u => ProperConjugation.isTwistedConjProperMod_of_separable hn (h2 u), ProperConjugation.comm_pi fun u => ProperConjugation.elementCentralizer_comm_of_separable hn (h2 u)⟩
theorem B_sep (u : N) : ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u).val.charpoly.Separable := by
  rw [b.F_N, component_rational_eq_map]; exact sep_map _ γ hγ
theorem away_component_hasCharpoly : HasCharpolyAwayFrom (T ∪ N) (b.eF (rationalToAdelicGL₄ F _ γ)).2.1.1 γ.val.charpoly := fun w hw => by
  rw [b.F_S _ w hw, component_rational_eq_map, charpoly_generalLinearGroup_map]
theorem away_centralizer_proper_and_comm : IsTwistedConjProperMod (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1).subtype id (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 ∧
    ∀ x ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1, ∀ y ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1, x * y = y * x := by
  have := (hAP F n hn).1 (T ∪ N) _ _ hγ (C_eval hAP hn hγ) (away_component_hasCharpoly b hAP hn hγ)
  exact ⟨this.1, this.2.2.1⟩
theorem archimedean_centralizer_proper_and_comm : IsTwistedConjProperMod (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2).subtype id (b.eF (rationalToAdelicGL₄ F _ γ)).2.2 ∧
    ∀ x ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2, ∀ y ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2, x * y = y * x := by
  have h1 := (hAP F n hn).2.1 (b.eF (rationalToAdelicGL₄ F _ γ)).2.2 (fun w => by rw [b.F_inf]; exact sep_map _ γ hγ)
    (fun w => by rw [b.F_inf]; exact sep_map _ γ hγ)
  exact ⟨h1.1, h1.2.1⟩
end comp
theorem baseSplitting_rational_mul_central_zpow (hext : ∀ g g' : GF F n, (∀ v, cp v g = cp v g') → g = g') (γ : GL (Fin n) F) (t : ℝ) (k : ℤ) :
    (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k)).1.1 = (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 ∧
    (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k)).1.2 = (b.eF (rationalToAdelicGL₄ F _ γ)).1.2 ∧
    (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k)).2.1 = (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 ∧
    (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k)).2.2 = (b.eF (rationalToAdelicGL₄ F _ γ)).2.2 * ((scA (aI t) : GA F (Fin n)) ^ k).1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_mul, map_zpow, Prod.fst_mul, Prod.fst_mul, fst_zpow', fst_zpow', baseSplitting_central_split_eq_one, _root_.one_zpow, mul_one]
  · rw [map_mul, map_zpow, Prod.fst_mul, Prod.snd_mul, fst_zpow', snd_zpow', baseSplitting_central_nonsplit_eq_one, _root_.one_zpow, mul_one]
  · rw [map_mul, map_zpow, Prod.snd_mul, Prod.fst_mul, snd_zpow', fst_zpow', baseSplitting_central_away_eq_one b hext, _root_.one_zpow, mul_one]
  · rw [b.F_inf, b.F_inf]; rfl
def Psi (m₀ : Measure (CMLocalGLProduct n T)) (φ₀ : Fin (m + 1) → CMLocalGLProduct n T → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (B : ArchimedeanGL₄ F n → ℂ)
    (y : GA F (Fin n)) : ℂ :=
  cvF m₀ m φ₀ (b.eF y).1.1 * (∏ u, f u ((b.eF y).1.2 u)) * (one (T ∪ N) (b.eF y).2.1 * B (b.eF y).2.2)
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem base_class_contribution (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hQM : QuotientIntegralExistence) (hAP : AdelicToriProperties) (hn : 0 < n) (hsF : Soft F n) (γ : GL (Fin n) F)
    (hγ : Irreducible γ.val.charpoly) (c : ℝ) (k : ℤ) (μF : Measure (GA F (Fin n))) (m₀ : Measure (CMLocalGLProduct n T))
    (mF : ∀ u : N, Measure (GLv (Fin n) u.1)) (sF : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) [m₀.IsHaarMeasure]
    [∀ u, (mF u).IsHaarMeasure] [sF.IsHaarMeasure]
    (hμF : μF.map b.eF = (m₀.prod (Measure.pi mF)).prod (sF.prod (mI F n)))
    (νA : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1)) (νB : ∀ u : N, Measure (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)))
    (νS : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1)) (νI : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2))
    [νA.IsHaarMeasure] [∀ u, (νB u).IsHaarMeasure] [νS.IsHaarMeasure] [νI.IsHaarMeasure]
    (φ₀ : Fin (m + 1) → CMLocalGLProduct n T → ℂ) (hφ₀ : ∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k))
    (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (hf : ∀ u, IsLocallyConstantCompactSupport₂ (f u)) (B : ArchimedeanGL₄ F n → ℂ)
    (hB : Continuous B ∧ HasCompactSupport B) :
    Integrable (fun x => Psi b m₀ φ₀ f B ((MonoidHom.id _ x)⁻¹ * (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k) * x))
      (qm (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm) μF) ∧
    TwistedOrbitalIntegral₂ (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm) μF
      (MonoidHom.id _) (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k) (Psi b m₀ φ₀ f B) =
    TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype νA m₀ id (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 (cvF m₀ m φ₀) *
      (∏ u, TwistedOrbitalIntegral₂ (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)).subtype (νB u) (mF u) id ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u) (f u)) *
      (TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1).subtype νS sF id (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 (one (T ∪ N)) *
       TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2).subtype νI (mI F n) id
         (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).2.2 B) := by
  haveI := fun v : Pl F => hsF.hasCompactOpenSubgroupBasis_local v; haveI := hsF.lgS (T ∪ N)
  have hsep : γ.val.charpoly.Separable := hγ.separable
  obtain ⟨pA0, cA0⟩ := split_centralizer_proper_and_comm b hAP hn hsep
  obtain ⟨pS0, cS0⟩ := away_centralizer_proper_and_comm b hAP hn hsep
  obtain ⟨pI0, cI0⟩ := archimedean_centralizer_proper_and_comm b hAP hn hsep
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ u, LG (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) := fun u => LG.sub _ (Set.isClosed_centralizer _)
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : IsTwoSidedHaarMeasure νA := IsTwoSidedHaarMeasure.of_comm' νA (fun x y => Subtype.ext (cA0 x x.2 y y.2))
  haveI : ∀ u, IsTwoSidedHaarMeasure (νB u) := fun u => IsTwoSidedHaarMeasure.of_comm' _ (fun x y =>
    Subtype.ext (ProperConjugation.elementCentralizer_comm_of_separable hn (B_sep b hAP hn hsep u) x x.2 y y.2))
  haveI : IsTwoSidedHaarMeasure νS := IsTwoSidedHaarMeasure.of_comm' νS (fun x y => Subtype.ext (cS0 x x.2 y y.2))
  haveI : IsTwoSidedHaarMeasure νI := IsTwoSidedHaarMeasure.of_comm' νI (fun x y => Subtype.ext (cI0 x x.2 y y.2))
  haveI := hsF.lgA
  haveI := unimodular_haar_localProduct m₀; haveI := fun u : N => hsF.localHaarTwoSided u.1 (mF u) inferInstance
  haveI := hsF.uhS _ sF inferInstance
  haveI : IsTwoSidedHaarMeasure ((m₀.prod (Measure.pi mF)).prod (sF.prod (mI F n))) := inferInstance
  haveI : μF.IsHaarMeasure := haar_of_map b.eF μF _ hμF
  haveI := hsF.uhA μF inferInstance
  haveI : LG (ElementCentralizer (rationalToAdelicGL₄ F _ γ)) := LG.sub _ (Set.isClosed_centralizer _)
  have cT := ((hAP F n hn).2.2.2 1 one_pos γ hγ).2.1
  haveI : IsTwoSidedHaarMeasure ((νA.prod (Measure.pi νB)).prod (νS.prod νI)) := inferInstance
  haveI : (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm).IsHaarMeasure :=
    (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm.isHaarMeasure_map _
  haveI : IsTwoSidedHaarMeasure (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm) :=
    IsTwoSidedHaarMeasure.of_comm' _ (fun x y => Subtype.ext (cT x x.2 y y.2))
  obtain ⟨e0, e1, e2, e3⟩ := baseSplitting_rational_mul_central_zpow b hsF.ext γ ((m + 1) * c) k
  have hz := central_zpow_archimedean_commute (K := F) (n := n) ((m + 1) * c) k
  obtain ⟨h1, h2⟩ := twistedOrbitalIntegral_four_factors qt qp qm' μF m₀ mF sF (mI F n) b.eF hμF (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype (isClosedEmbedding_elementCentralizer_subtype (rationalToAdelicGL₄ F _ γ))
    (ElementCentralizer _).subtype (isClosedEmbedding_elementCentralizer_subtype _) (fun u => (ElementCentralizer _).subtype) (fun u => isClosedEmbedding_elementCentralizer_subtype _) (ElementCentralizer _).subtype (isClosedEmbedding_elementCentralizer_subtype _) (ElementCentralizer _).subtype (isClosedEmbedding_elementCentralizer_subtype _)
    (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)) (fun t => rfl) νA νB νS νI
    (MonoidHom.id _) (MonoidHom.id _) (fun u => MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _) continuous_id
    (fun u => continuous_id) continuous_id continuous_id (fun x => rfl) ((rationalToAdelicGL₄ F _ γ) * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)
    (fun t => by rw [e0]; exact fix0 (Subgroup.mem_centralizer_singleton_iff.1 t.2))
    (fun u t => by rw [e1]; exact fix0 (Subgroup.mem_centralizer_singleton_iff.1 t.2))
    (fun t => by rw [e2]; exact fix0 (Subgroup.mem_centralizer_singleton_iff.1 t.2))
    (fun t => by rw [e3]; exact fix_cen _ _ _ hz (Subgroup.mem_centralizer_singleton_iff.1 t.2))
    (by rw [e0]; exact pA0) (fun u => by rw [e1]; exact ProperConjugation.isTwistedConjProperMod_of_separable hn (B_sep b hAP hn hsep u))
    (by rw [e2]; exact pS0) (by rw [e3]; exact isTwistedConjProperMod_mul_of_commute _ _ _ hz pI0) (cvF m₀ m φ₀) f (one (T ∪ N)) B (BruhatQuotientIntegral.continuous_hasCompactSupport_iterConvolution m φ₀ hφ₀)
    (fun u => ⟨(hf u).1.continuous, (hf u).2⟩) ⟨(hsF.one_locConstCompact _).1.continuous, (hsF.one_locConstCompact _).2⟩ hB
  rw [e0, e1, e2] at h2
  exact ⟨h1, h2⟩
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison
theorem centralizer_mul_central₂ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G] (γ z : G) (hz : ∀ g, Commute z g) : ElementCentralizer (γ * z) = ElementCentralizer γ :=
  Subgroup.ext fun x => by
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    exact ⟨fun h => (comm_of_cen x γ z hz h).eq, fun h => (Commute.mul_right h (hz x).symm).eq⟩
theorem subgroup_pred_of_eq {G : Type} [Group G] {S S' : Subgroup G} (h : S = S') (P : Subgroup G → Prop) (p : P S) : P S' := h ▸ p
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L} (b : CMBaseChangeDatum σ m n T N wI)
theorem le_fix' (u : N) (y : GLv (Fin n) u.1) : (b.le u).θ n ((b.le u).j n y) = (b.le u).j n y :=
  Units.ext (Matrix.ext fun i j => ((b.le u).fix _).2 ⟨_, rfl⟩)
theorem θR_cont (n : ℕ) : Continuous (θR L n) := by
  change Continuous (fun x : ArchimedeanGL₄ L n => (x.1, fun w => GeneralLinearGroup.map (starRingEnd ℂ) (x.2 w)))
  refine continuous_fst.prodMk (continuous_pi fun w => ?_)
  exact (AutomorphicRepresentationsGL.glmap_cont Complex.continuous_conj).comp ((continuous_apply w).comp continuous_snd)
theorem twisted_fixed_of_four_components {H A C D ι T TA TC TD : Type} {B TB : ι → Type} [Group H] [Group A] [Group C] [Group D] [∀ u, Group (B u)] [Group T]
    [Group TA] [Group TC] [Group TD] [∀ u, Group (TB u)] [TopologicalSpace H] [TopologicalSpace A] [TopologicalSpace C]
    [TopologicalSpace D] [∀ u, TopologicalSpace (B u)]
    (e : H ≃ₜ* (A × ∀ u, B u) × (C × D)) (i : T →* H) (iA : TA →* A) (iB : ∀ u, TB u →* B u) (iC : TC →* C) (iD : TD →* D)
    (s : T ≃* (TA × ∀ u, TB u) × (TC × TD)) (hs : ∀ t, e (i t) = prodPiProdMonoidHom iA iB (iC.prodMap iD) (s t)) (θ : H →* H) (θA : A →* A)
    (θB : ∀ u, B u →* B u) (θC : C →* C) (θD : D →* D)
    (hθ : ∀ x, e (θ x) = ((θA (e x).1.1, fun u => θB u ((e x).1.2 u)), (θC (e x).2.1, θD (e x).2.2)))
    (δ : H) (fA : ∀ t, (θA (iA t))⁻¹ * (e δ).1.1 * iA t = (e δ).1.1)
    (fB : ∀ u t, (θB u (iB u t))⁻¹ * (e δ).1.2 u * iB u t = (e δ).1.2 u)
    (fC : ∀ t, (θC (iC t))⁻¹ * (e δ).2.1 * iC t = (e δ).2.1)
    (fD : ∀ t, (θD (iD t))⁻¹ * (e δ).2.2 * iD t = (e δ).2.2) (t : T) : (θ (i t))⁻¹ * δ * i t = δ :=
  fix_e e i iA iB (iC.prodMap iD) s hs θ θA θB (θC.prodMap θD) hθ δ fA fB (fun t => Prod.ext (fC t.1) (fD t.2)) t
def Phi (φ₀ : Fin (m + 1) → CMLocalGLProduct n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (A : ArchimedeanGL₄ L n → ℂ) (y : GA L (Fin n)) : ℂ :=
  (∏ k, φ₀ k ((b.eL y).1.1 k)) * (∏ u, φ u ((b.eL y).1.2 u)) * (one b.SL (b.eL y).2.1 * A (b.eL y).2.2)
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
theorem ext_class_contribution (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hQM : QuotientIntegralExistence) (hQS : OrbitalIntegralCyclicShift) (hAP : AdelicToriProperties) (hn : 0 < n) (hσ : orderOf σ = m + 1) (hsF : Soft F n) (hsL : Soft L n)
    (hx : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (hTPL : ∀ u : N, TwistedCentraliserProperties ((b.le u).j n) ((b.le u).θ n) (m + 1) Sep) (hTPS : TwistedCentraliserProperties b.jS b.θS (m + 1) (HasRegularRationalCharpoly _))
    (hTPI : TwistedCentraliserProperties (jR n wI) (θR L n) (m + 1) IsRegularSemisimpleAtRealPlaces)
    (γ : GL (Fin n) F) (hγ : Irreducible γ.val.charpoly) (δ : GL (Fin n) L)
    (hδc : Commute δ (GeneralLinearGroup.map (algebraMap F L) γ))
    (hδn : nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ)
    (c : ℝ) (k : ℤ) (μL : Measure (GA L (Fin n))) (m₀ : Measure (CMLocalGLProduct n T))
    (mF : ∀ u : N, Measure (GLv (Fin n) u.1)) (mL : ∀ u : N, Measure (GLv (Fin n) (b.w u)))
    (sF : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) (sL : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)) [m₀.IsHaarMeasure]
    [∀ u, (mF u).IsHaarMeasure] [∀ u, (mL u).IsHaarMeasure] [sF.IsHaarMeasure] [sL.IsHaarMeasure]
    (hμL : μL.map b.eL = ((Measure.pi fun _ => m₀).prod (Measure.pi mL)).prod (sL.prod (mI L n)))
    (νA : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1)) (νB : ∀ u : N, Measure (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)))
    (νS : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1)) (νI : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2))
    [νA.IsHaarMeasure] [∀ u, (νB u).IsHaarMeasure] [νS.IsHaarMeasure] [νI.IsHaarMeasure]
    (φ₀ : Fin (m + 1) → CMLocalGLProduct n T → ℂ) (hφ₀ : ∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k))
    (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (a : N → ℂ) (cU : ℝ)
    (hφ : ∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mF u) (mL u) Sep (a u) (φ u) (f u))
    (hOMS : OrbitalIntegralsMatch b.jS b.θS (m + 1) sF sL (HasRegularRationalCharpoly _) cU (one b.SL) (one (T ∪ N)))
    (A : ArchimedeanGL₄ L n → ℂ) (Bf : ArchimedeanGL₄ F n → ℂ) (hA : Continuous A ∧ HasCompactSupport A)
    (hOMI : OrbitalIntegralsMatch (jR n wI) (θR L n) (m + 1) (mI F n) (mI L n) IsRegularSemisimpleAtRealPlaces 1 A Bf) :
    Integrable (fun x => Phi b φ₀ φ A ((th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * x))
      (qm ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype)
        (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm) μL) ∧
    (∀ t : ElementCentralizer (rationalToAdelicGL₄ F _ γ), (th σ n (iota b t))⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * iota b t =
      rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) ∧
    TwistedOrbitalIntegral₂ ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype) (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm)
      μL (th σ n) (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) (Phi b φ₀ φ A) = cU * (∏ u, a u) *
    (TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype νA m₀ id (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 (cvF m₀ m φ₀) *
      (∏ u, TwistedOrbitalIntegral₂ (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)).subtype (νB u) (mF u) id ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u) (f u)) *
      (TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1).subtype νS sF id (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 (one (T ∪ N)) *
       TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2).subtype νI (mI F n) id
         (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).2.2 Bf)) := by
  haveI := fun v : Pl F => hsF.hasCompactOpenSubgroupBasis_local v; haveI := fun v : Pl L => hsL.hasCompactOpenSubgroupBasis_local v
  haveI := hsF.lgS (T ∪ N); haveI := hsL.lgS b.SL
  have hsep : γ.val.charpoly.Separable := hγ.separable
  obtain ⟨pA0, cA0⟩ := split_centralizer_proper_and_comm b hAP hn hsep
  obtain ⟨pS0, cS0⟩ := away_centralizer_proper_and_comm b hAP hn hsep
  obtain ⟨pI0, cI0⟩ := archimedean_centralizer_proper_and_comm b hAP hn hsep
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ u, LG (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) := fun u => LG.sub _ (Set.isClosed_centralizer _)
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : IsTwoSidedHaarMeasure νA := IsTwoSidedHaarMeasure.of_comm' νA (fun x y => Subtype.ext (cA0 x x.2 y y.2))
  haveI : ∀ u, IsTwoSidedHaarMeasure (νB u) := fun u => IsTwoSidedHaarMeasure.of_comm' _ (fun x y =>
    Subtype.ext (ProperConjugation.elementCentralizer_comm_of_separable hn (B_sep b hAP hn hsep u) x x.2 y y.2))
  haveI : IsTwoSidedHaarMeasure νS := IsTwoSidedHaarMeasure.of_comm' νS (fun x y => Subtype.ext (cS0 x x.2 y y.2))
  haveI : IsTwoSidedHaarMeasure νI := IsTwoSidedHaarMeasure.of_comm' νI (fun x y => Subtype.ext (cI0 x x.2 y y.2))
  haveI := hsF.lgA; haveI := hsL.lgA
  haveI := unimodular_haar_localProduct m₀; haveI := fun u : N => hsL.localHaarTwoSided _ (mL u) inferInstance
  haveI := hsL.uhS _ sL inferInstance
  haveI : IsTwoSidedHaarMeasure (((Measure.pi fun _ : Fin (m + 1) => m₀).prod (Measure.pi mL)).prod (sL.prod (mI L n))) := inferInstance
  haveI : μL.IsHaarMeasure := haar_of_map b.eL μL _ hμL
  haveI := hsL.uhA μL inferInstance
  haveI : LG (ElementCentralizer (rationalToAdelicGL₄ F _ γ)) := LG.sub _ (Set.isClosed_centralizer _)
  have cT := ((hAP F n hn).2.2.2 1 one_pos γ hγ).2.1
  haveI : IsTwoSidedHaarMeasure ((νA.prod (Measure.pi νB)).prod (νS.prod νI)) := inferInstance
  haveI : (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm).IsHaarMeasure :=
    (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm.isHaarMeasure_map _
  haveI : IsTwoSidedHaarMeasure (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm) :=
    IsTwoSidedHaarMeasure.of_comm' _ (fun x y => Subtype.ext (cT x x.2 y y.2))
  have hN := nrm_δL b hσ hsF.ext γ δ hδn c k
  have hNe := extSplitting_twistedNorm b (m + 1) (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)
  rw [hN, extSplitting_iota, componentEmbedding_apply] at hNe
  obtain ⟨e0, e1, e2, e3⟩ := baseSplitting_rational_mul_central_zpow b hsF.ext γ ((m + 1) * c) k
  have hz := central_zpow_archimedean_commute (K := F) (n := n) ((m + 1) * c) k
  have nA := (congrArg (fun p => p.1.1) hNe).symm
  dsimp only at nA
  have nB := fun u => (congrFun (congrArg (fun p => p.1.2) hNe) u).symm
  have nS := (congrArg (fun p => p.2.1) hNe).symm
  have nI := (congrArg (fun p => p.2.2) hNe).symm
  dsimp only at nB nS nI
  simp only [e0] at nA
  simp only [e1] at nB
  simp only [e2] at nS
  have hcL : Commute (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) (iota b (rationalToAdelicGL₄ F _ γ * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)) := by
    rw [map_mul, iota_rat, map_zpow, iota_a b hsF.ext]
    exact ((hδc.map (rationalToAdelicGL₄ L (Fin n))).mul_right (a_cen _ _ _).symm).mul_left (a_cen c k _)
  have hcE := hcL.map b.eL.toMulEquiv.toMonoidHom
  change Commute (b.eL _) (b.eL _) at hcE
  rw [extSplitting_iota, componentEmbedding_apply] at hcE
  have hdA : ∀ j, Commute ((b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 j) (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 := fun j => by
    rw [← e0]; have h := congrArg (fun p => p.1.1 j) hcE.eq; exact h
  have cB : ∀ u, Commute ((b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.2 u) ((b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) :=
    fun u => by rw [← e1]; have h := congrArg (fun p => p.1.2 u) hcE.eq; exact h
  have cS : Commute (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.1 (b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2.1) := by
    rw [← e2]; have h := congrArg (fun p => p.2.1) hcE.eq; exact h
  have cI : Commute (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.2
      (jR n wI (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).2.2) := by
    have h := congrArg (fun p => p.2.2) hcE.eq; exact h
  have hct : ∀ (t : ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1) j, Commute ((b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 j) (t : CMLocalGLProduct n T) :=
    fun t j => cA0 _ (Subgroup.mem_centralizer_singleton_iff.2 (hdA j).eq) t t.2
  have qs := hQS (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1) (CMLocalGLProduct n T) νA m₀ (ElementCentralizer _).subtype (isClosedEmbedding_elementCentralizer_subtype _) m
    (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 (b.eF (rationalToAdelicGL₄ F _ γ)).1.1
    ((MonoidHom.pi fun _ => MonoidHom.id _).comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype) (fun t j => rfl) hct
    (by rw [← nrm_shift, nA]) pA0
  have tB := fun u => (hTPL u).2 ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u) (B_sep b hAP hn hsep u) _ (cB u) (nB u)
  have hR : HasRegularRationalCharpoly _ (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 := ⟨_, hsep, C_eval hAP hn hsep, away_component_hasCharpoly b hAP hn hsep⟩
  have tS := hTPS.2 (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 hR _ cS nS
  have hRI : IsRegularSemisimpleAtRealPlaces (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).2.2 := by
    rw [b.F_inf]; exact reg γ hsep _ k
  have tI := hTPI.2 _ hRI _ cI nI
  have hCz : ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).2.2 = ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2 := by
    rw [e3]; exact centralizer_mul_central₂ _ _ hz
  have pI := subgroup_pred_of_eq hCz (fun S => IsTwistedConjProperMod ((jR n wI).comp S.subtype) (θR L n) (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.2) tI.1
  have kI := subgroup_pred_of_eq hCz (fun S => ∀ t ∈ S, Commute (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.2 (jR n wI t)) tI.2.1
  have oI := subgroup_pred_of_eq hCz (fun S => ∀ ν : Measure S, ν.IsHaarMeasure → TwistedOrbitalIntegral₂ ((jR n wI).comp S.subtype) ν (mI L n) (θR L n)
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.2 A =
      1 * TwistedOrbitalIntegral₂ S.subtype ν (mI F n) id (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).2.2 Bf)
    (fun ν hν => (hOMI _ hRI).1 _ cI nI ν hν) νI inferInstance
  have fA : ∀ t, (shift (CMLocalGLProduct n T) m (((MonoidHom.pi fun _ => MonoidHom.id _).comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype) t))⁻¹ *
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 * ((MonoidHom.pi fun _ => MonoidHom.id _).comp (ElementCentralizer _).subtype) t =
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 := fun t => funext fun j => fix0 (hct t j).eq.symm
  have fB : ∀ u (t : ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)), ((b.le u).θ n (((b.le u).j n).comp (ElementCentralizer _).subtype t))⁻¹ *
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.2 u * ((b.le u).j n).comp (ElementCentralizer _).subtype t =
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.2 u := fun u t => by
    rw [MonoidHom.comp_apply, le_fix']; exact fix0 ((tB u).2.1 t t.2).eq.symm
  have fS : ∀ t : ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1, (b.θS.toMulEquiv.toMonoidHom (b.jS.comp (ElementCentralizer _).subtype t))⁻¹ *
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.1 * b.jS.comp (ElementCentralizer _).subtype t = (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.1 :=
    fun t => by
      change (b.θS (b.jS t))⁻¹ * _ * _ = _; rw [galoisTwist_awayEmbedding b hx hsL.ext]; exact fix0 (tS.2.1 t t.2).eq.symm
  have fI : ∀ t : ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2, (θR L n ((jR n wI).comp (ElementCentralizer _).subtype t))⁻¹ *
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.2 * (jR n wI).comp (ElementCentralizer _).subtype t = (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.2 :=
    fun t => by
      rw [MonoidHom.comp_apply, galoisTwist_archimedeanEmbedding]; exact fix0 (kI t t.2).eq.symm
  have hs : ∀ t, b.eL ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype t) = prodPiProdMonoidHom ((MonoidHom.pi fun _ => MonoidHom.id _).comp
      (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype) (fun u => ((b.le u).j n).comp (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)).subtype)
      ((b.jS.comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1).subtype).prodMap ((jR n wI).comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2).subtype))
      (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ) t) := fun t => by
    rw [MonoidHom.comp_apply, extSplitting_iota]; rfl
  have hθ : ∀ x, b.eL (th σ n x) = ((shift (CMLocalGLProduct n T) m (b.eL x).1.1, fun u => (b.le u).θ n ((b.eL x).1.2 u)),
      (b.θS.toMulEquiv.toMonoidHom (b.eL x).2.1, θR L n (b.eL x).2.2)) := fun x => by
    rw [th_apply, b.cj, b.L_inf]; rfl
  obtain ⟨h1, h2⟩ := twistedOrbitalIntegral_four_factors hQT hQP hQM μL (Measure.pi fun _ => m₀) mL sL (mI L n) b.eL hμL
    ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype) ((iota_emb b (fun u => (hTPL u).1) hTPS.1 hTPI.1).comp (isClosedEmbedding_elementCentralizer_subtype _))
    ((MonoidHom.pi fun _ => MonoidHom.id (CMLocalGLProduct n T)).comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype)
    ((diag_emb _ m).comp (isClosedEmbedding_elementCentralizer_subtype _))
    (fun u => ((b.le u).j n).comp (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)).subtype) (fun u => ((hTPL u).1).comp (isClosedEmbedding_elementCentralizer_subtype _))
    (b.jS.comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1).subtype) (hTPS.1.comp (isClosedEmbedding_elementCentralizer_subtype _))
    ((jR n wI).comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2).subtype) (hTPI.1.comp (isClosedEmbedding_elementCentralizer_subtype _)) (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)) hs νA νB νS νI
    (th σ n) (shift _ m) (fun u => (b.le u).θ n) b.θS.toMulEquiv.toMonoidHom (θR L n) (shift_cont _ m) (fun u => le_cont _)
    b.θS.continuous (θR_cont n) hθ _ fA fB fS fI qs.1 (fun u => (tB u).1) tS.1 pI (fun x => ∏ j, φ₀ j (x j)) φ (one b.SL) A
    (continuous_and_hasCompactSupport_prod φ₀ hφ₀) (fun u => ⟨(hφ u).1.1.continuous, (hφ u).1.2⟩) ⟨(hsL.one_locConstCompact _).1.continuous, (hsL.one_locConstCompact _).2⟩ hA
  refine ⟨h1, ?_, ?_⟩
  · exact twisted_fixed_of_four_components b.eL _ _ _ _ _ (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).toMulEquiv hs _ _ _ _ _ hθ _ fA fB fS fI
  have qA := (qs.2 φ₀ hφ₀).2.2
  have oB := fun u => ((hφ u).2 _ (B_sep b hAP hn hsep u)).1 _ (cB u) (nB u) (νB u) inferInstance
  have oS := (hOMS _ hR).1 _ cS nS νS inferInstance
  change TwistedOrbitalIntegral₂ _ _ _ _ _ (fun y => (fun x => ∏ j, φ₀ j (x j)) (b.eL y).1.1 * (∏ u, φ u ((b.eL y).1.2 u)) *
    (one b.SL (b.eL y).2.1 * A (b.eL y).2.2)) = _
  rw [h2]
  erw [qA, oS, oI]
  rw [Finset.prod_congr rfl (fun u _ => oB u), Finset.prod_mul_distrib]
  ring
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
section
open scoped TensorProduct
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.GeometricComparison SimpleTraceFormula.CyclicCentraliserAlgebra DefiniteUnitaryGroup.CyclicAlgebraConstruction DefiniteUnitaryGroup.HasseNormPrinciple
section hasse
variable {F L K : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L] [Field K] [NumberField K] [Algebra F K]
theorem hasse' (hp : (Module.finrank F L).Prime) (h2 : Module.finrank F L = 2) (hF : IsField (K ⊗[F] L)) (a : K) (ha : a ≠ 0)
    (h : ∀ u : Pl K, ∃ y : Fv K u ⊗[F] L, Algebra.norm (Fv K u) y = algebraMap K _ a)
    (hr : ∀ φ : K →+* ℝ, 0 < φ a) :
    ∃ y : K ⊗[F] L, Algebra.norm K y = a := by
  let _ := hF.toField
  have hd : Module.finrank K (K ⊗[F] L) = Module.finrank F L := Module.finrank_baseChange
  let t : (L ≃ₐ[F] L) → ((K ⊗[F] L) ≃ₐ[K] (K ⊗[F] L)) := fun g => Algebra.TensorProduct.congr AlgEquiv.refl g
  have ht : Function.Injective t := fun g g' hg => AlgEquiv.ext fun x => one_tmul_inj (K := K) (by
    simpa [t] using DFunLike.congr_fun hg (1 ⊗ₜ x))
  have hc : Nat.card ((K ⊗[F] L) ≃ₐ[K] (K ⊗[F] L)) = Module.finrank K (K ⊗[F] L) := le_antisymm
    (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le)
    (by rw [hd, ← IsGalois.card_aut_eq_finrank]; exact Nat.card_le_card_of_injective t ht)
  have := IsGalois.of_card_aut_eq_finrank K (K ⊗[F] L) hc
  have : Fact (Module.finrank F L).Prime := ⟨hp⟩
  exact ClassFieldsTheory.hasseNorm K (K ⊗[F] L) (isCyclic_of_prime_card (hc.trans hd)) a ha (fun u => by
      obtain ⟨y, hy⟩ := h u
      let ε := (Algebra.TensorProduct.cancelBaseChange F K (Fv K u) (Fv K u) L).symm
      exact ⟨ε y, by rw [Algebra.norm_eq_of_algEquiv, hy]⟩)
    fun φ => by
      letI := φ.toAlgebra
      refine ⟨algebraMap ℝ _ (Real.sqrt (φ a)), ?_⟩
      have e : Module.finrank ℝ (ℝ ⊗[K] (K ⊗[F] L)) = 2 := by rw [Module.finrank_baseChange, hd, h2]
      rw [Algebra.norm_algebraMap, e, Real.sq_sqrt (hr φ).le]
end hasse
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L}
theorem sl_N (hn : 0 < n) (b : CMBaseChangeDatum σ m n T N wI) (u : N) (l : L) :
    (b.le u).s (algebraMap L _ l) = algebraMap L _ (σ l) := by
  by_cases l0 : l = 0
  · simp [l0]
  let c : Lˣ := Units.mk0 l l0
  let gl : GL (Fin n) L := GeneralLinearGroup.scalar (Fin n) c
  have h1 := congrArg (fun z => z.1.2 u) (b.cj (rationalToAdelicGL₄ L _ gl))
  simp only at h1
  rw [b.L_N, b.L_N, galoisConj_rationalPoint, component_rational_eq_map, component_rational_eq_map] at h1
  have := congrArg (fun z : GL (Fin n) _ => z.val ⟨0, hn⟩ ⟨0, hn⟩) h1
  simpa [gl, c, GeneralLinearGroup.scalar] using this.symm
variable [FiniteDimensional F L] [IsGalois F L]
theorem local_all (hd : Module.finrank F L = m + 1) (hm : 0 < m) (ho : orderOf σ = m + 1) (hn : 0 < n)
    (h1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (h2 : ∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u')
    (h3 : ∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι')
    (h6 : ∀ T N : Finset (Pl F), (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) → Nonempty (CMBaseChangeDatum σ m n T N wI))
    (b : CMBaseChangeDatum σ m n T N wI) {γ : GL (Fin n) F} (hs : γ.val.charpoly.Separable)
    (hNl : ∀ u : N, ∃ δ, Commute δ ((b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) ∧
      nrm ((b.le u).θ n) (m + 1) δ = (b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u))
    (hSl : ∃ δ, Commute δ (b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2.1) ∧ nrm b.θS (m + 1) δ = b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2.1)
    {E : Type} [Field E] [Algebra F E] (hE : IsField (E ⊗[F] L)) (u : Pl F) (φ : Fv F u →ₐ[F] E)
    {a : E} (ha : aeval a γ.val.charpoly = 0) : ∃ y : E ⊗[F] L, Algebra.norm E y = a := by
  have hσ := gen hd ho
  have hns := noSplit (by omega) hE φ
  have huT : u ∉ T := fun h => hns ⟨b.wT ⟨u, h⟩ ⟨0, by omega⟩, (b.ιT ⟨u, h⟩ _).toRingHom, (b.ιT_ext _ _).1,
    (b.ιT ⟨u, h⟩ _).surjective⟩
  by_cases huN : u ∈ N
  · let u' : N := ⟨u, huN⟩
    obtain ⟨δ, hc, hN⟩ := hNl u'
    have e : (b.le u').j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u') =
        GeneralLinearGroup.map (b.le u').ι (GeneralLinearGroup.map (algebraMap F (Fv F u)) γ) := by
      rw [b.F_N]; exact congrArg _ (component_rational_eq_map u γ)
    rw [e] at hc hN
    exact loc_core hd hσ hn hE u φ (b.le_ext u') (b.le u').s.toRingHom (fun c => ((b.le u').fix _).2 ⟨c, rfl⟩)
      (sl_N hn b u') hs ha δ hc hN
  · have huS : u ∉ T ∪ N := by simp [huT, huN]
    obtain ⟨δ, hc, hN⟩ := hSl
    obtain ⟨b'⟩ := h6 ∅ {u} (by simp) (by simpa using hns)
    let u' : ({u} : Finset (Pl F)) := ⟨u, Finset.mem_singleton_self u⟩
    let x := b'.w u'
    let ι := (b'.le u').ι
    have hι : IsExt ι := b'.le_ext u'
    have hy : AutomorphicRepresentationsGL.plE σ.toRingEquiv x = x := by
      obtain ⟨u2, ι2, hi2⟩ := h1 (AutomorphicRepresentationsGL.plE σ.toRingEquiv x)
      have e1 : IsExt ((AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv x).toRingHom.comp ι2) := ⟨(AutomorphicRepresentationsGL.continuous_completionTransportEquiv x).comp hi2.1, fun a => by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hi2.2]
        exact (AutomorphicRepresentationsGL.completionTransportEquiv_toV x _).trans (congrArg _ (σ.commutes a))⟩
      obtain rfl := h2 x u2 u _ ι e1 hι
      exact b'.w_uniq u' _ ι2 hi2
    obtain ⟨s, sc, sl, sg⟩ := sData (n := n) x hy
    have sι : ∀ c, s (ι c) = ι c := fun c => by
      have e2 : IsExt (s.toRingHom.comp ι) := ⟨sc.comp hι.1, fun a => by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hι.2]
        exact (sl _).trans (congrArg _ (σ.commutes a))⟩
      exact congrArg (fun f : Fv F u →+* Fv L x => f c) (h3 x u _ ι e2 hι)
    let π : FiniteAdelicGLAwayFrom₂ n b.SL →* GL (Fin n) (Fv L x) := (cp x).comp (FiniteAdelicGLAwayFrom₂ n b.SL).subtype
    have hπ : ∀ g, π (b.θS g) = GeneralLinearGroup.map s.toRingHom (π g) := fun g => by
      change cp x (b.θS g).1 = _
      rw [θS_val b]; exact sg _
    have eJ : π (b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2.1) =
        GeneralLinearGroup.map ι (GeneralLinearGroup.map (algebraMap F (Fv F u)) γ) := by
      change cp x (b.jS _).1 = _
      rw [b.j_S _ u x ι hι, b.F_S _ u huS, component_rational_eq_map]
    refine loc_core hd hσ hn hE u φ hι s.toRingHom sι sl hs ha (π δ) ?_ ?_
    · rw [← eJ]; exact hc.map π
    · rw [← eJ, ← hN]; exact (nrm_map _ _ π hπ _ _).symm
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
section
open scoped TensorProduct
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.GeometricComparison SimpleTraceFormula.CyclicCentraliserAlgebra DefiniteUnitaryGroup.CyclicAlgebraConstruction DefiniteUnitaryGroup.HasseNormPrinciple
theorem ex_place {F : Type} [Field F] [NumberField F] (ψ : F →+* ℝ) : ∃ p : RP F, AutomorphicRepresentationsGL.reE p = ψ := by
  have hr : ComplexEmbedding.IsReal (Complex.ofRealHom.comp ψ) := by ext x; simp
  refine ⟨⟨InfinitePlace.mk (Complex.ofRealHom.comp ψ), InfinitePlace.isReal_mk_iff.2 hr⟩, ?_⟩
  ext a
  apply Complex.ofReal_injective
  change ((InfinitePlace.embedding_of_isReal _ a : ℝ) : ℂ) = _
  rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hr]
  rfl
theorem scal_val {K : Type} [Field K] {n : ℕ} (g : GL (Fin n) K) (u : Kˣ) :
    (g * GeneralLinearGroup.scalar (Fin n) u).val = (u : K) • g.val := by
  ext i j
  simp [GeneralLinearGroup.scalar, Matrix.scalar_apply, mul_comm]
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L}
theorem pos_root (hm : m = 1) (hn : 0 < n) (γ : GL (Fin n) F) (hsep : γ.val.charpoly.Separable) (t : ℝ) (k : ℤ)
    (hδ : ∃ δ, Commute δ (jR n wI (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k).1) ∧
      nrm (θR L n) (m + 1) δ = jR n wI (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k).1)
    {K : Type} [Field K] [Algebra F K] (a : K) (ha0 : a ≠ 0) (ha : aeval a γ.val.charpoly = 0) (φ : K →+* ℝ) : 0 < φ a := by
  subst hm
  obtain ⟨δ, hc, hN⟩ := hδ
  let ψ : F →+* ℝ := φ.comp (algebraMap F K)
  obtain ⟨p, hp⟩ := ex_place ψ
  let s : ℝˣ := (Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) ^ k
  have hs : 0 < (s : ℝ) := by
    rw [Units.val_zpow_eq_zpow_val]; exact zpow_pos (Real.exp_pos t) k
  let R : GL (Fin n) ℝ := GeneralLinearGroup.map ψ γ * GeneralLinearGroup.scalar (Fin n) s
  let π : ArchimedeanGL₄ L n →* GL (Fin n) ℂ := (Pi.evalMonoidHom _ (wI p)).comp (MonoidHom.snd _ _)
  have hg : π (jR n wI (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k).1) = GeneralLinearGroup.map Complex.ofRealHom R := by
    change GeneralLinearGroup.map Complex.ofRealHom ((rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k).1.1 (wI.symm (wI p))) = _
    rw [Equiv.symm_apply_apply]
    change GeneralLinearGroup.map Complex.ofRealHom
      (GeneralLinearGroup.map (AutomorphicRepresentationsGL.reE p) γ * ((scA (aI t) : GA F (Fin n)) ^ k).1.1 p) = _
    rw [a_inf, hp]
  have hc' : Commute (π δ) (GeneralLinearGroup.map Complex.ofRealHom R) := hg ▸ hc.map π
  have hN' : nrm (GeneralLinearGroup.map (starRingEnd ℂ)) 2 (π δ) = GeneralLinearGroup.map Complex.ofRealHom R := by
    rw [← hg, ← hN]
    exact (nrm_map (θR L n) _ π (fun _ => rfl) _ _).symm
  have hr : (γ.val.map ψ).charpoly.eval (φ a) = 0 := by
    rw [Matrix.charpoly_map, eval_map]
    have := congrArg φ ha
    rw [aeval_def, hom_eval₂, map_zero] at this
    exact this
  rw [Matrix.eval_charpoly] at hr
  obtain ⟨v0, hv0, hv1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hr
  have hv2 : γ.val.map ψ *ᵥ v0 = φ a • v0 := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv1
    rw [← hv1]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hv3 : R.val *ᵥ v0 = ((s : ℝ) * φ a) • v0 := by
    rw [scal_val, Matrix.smul_mulVec, show (GeneralLinearGroup.map ψ γ).val = γ.val.map ψ from rfl, hv2, smul_smul]
  have hv : (GeneralLinearGroup.map Complex.ofRealHom R).val *ᵥ (Complex.ofRealHom ∘ v0) =
      (((s : ℝ) * φ a : ℝ) : ℂ) • (Complex.ofRealHom ∘ v0) := by
    ext i
    have := Complex.ofRealHom.map_mulVec R.val v0 i
    rw [hv3] at this
    rw [show (GeneralLinearGroup.map Complex.ofRealHom R).val = R.val.map Complex.ofRealHom from rfl]
    simpa using this.symm
  have hv4 : Complex.ofRealHom ∘ v0 ≠ 0 := fun e => hv0 (funext fun i => Complex.ofReal_injective (by
    simpa using congrFun e i))
  have hsR : (GeneralLinearGroup.map Complex.ofRealHom R).val.charpoly.Separable :=
    sep_map _ _ (sep_scal _ _ (sep_map _ γ hsep))
  obtain ⟨y, hy⟩ := eig_norm (Field.toIsField ℂ) hn (starRingEnd ℂ) 2 hsR hv hv4 (fun i => Complex.conj_ofReal _) hc' hN'
  have hφ0 : φ a ≠ 0 := fun e => ha0 (φ.injective (by rw [e, map_zero]))
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Function.iterate_zero, id, Function.iterate_one,
    Complex.mul_conj] at hy
  have hy' : Complex.normSq y = (s : ℝ) * φ a := Complex.ofReal_injective hy
  have h0 : 0 ≤ (s : ℝ) * φ a := hy' ▸ Complex.normSq_nonneg y
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h0 hs) hφ0.symm
theorem global_norm_of_local_norms [FiniteDimensional F L] [IsGalois F L] (hm : m = 1) (hd : Module.finrank F L = m + 1) (ho : orderOf σ = m + 1) (hn : 0 < n)
    (h1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (h2 : ∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u')
    (h3 : ∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι')
    (h6 : ∀ T N : Finset (Pl F), (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) → Nonempty (CMBaseChangeDatum σ m n T N wI))
    (b : CMBaseChangeDatum σ m n T N wI) (γ : GL (Fin n) F) (hirr : Irreducible γ.val.charpoly)
    (hNl : ∀ u : N, ∃ δ, Commute δ ((b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) ∧
      nrm ((b.le u).θ n) (m + 1) δ = (b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u))
    (hSl : ∃ δ, Commute δ (b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2.1) ∧ nrm b.θS (m + 1) δ = b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2.1)
    (t : ℝ) (k : ℤ) (hδ : ∃ δ, Commute δ (jR n wI (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k).1) ∧
      nrm (θR L n) (m + 1) δ = jR n wI (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k).1) :
    ∃ δ : GL (Fin n) L, Commute δ (GeneralLinearGroup.map (algebraMap F L) γ) ∧
      nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ := by
  have hσ := gen hd ho
  have hp' : (Module.finrank F L).Prime := by rw [hd, hm]; exact Nat.prime_two
  have hm0 : 0 < m := by omega
  set P := γ.val.charpoly with hP
  have : Fact (Irreducible P) := ⟨hirr⟩
  have : Module.Finite F (AdjoinRoot P) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : NumberField (AdjoinRoot P) := NumberField.of_module_finite F (AdjoinRoot P)
  have hr : aeval (AdjoinRoot.root P) P = 0 := by
    simp [aeval_def]
  have a0 : AdjoinRoot.root P ≠ 0 := fun e => by
    have h0 : P.coeff 0 ≠ 0 := fun c => (Matrix.isUnits_det_units γ).ne_zero (by
      rw [Matrix.det_eq_sign_charpoly_coeff, ← hP, c, mul_zero])
    rw [e, aeval_def, eval₂_at_zero] at hr
    exact h0 ((algebraMap F (AdjoinRoot P)).injective (by rw [hr, map_zero]))
  obtain ⟨y, hy⟩ : ∃ y : AdjoinRoot P ⊗[F] L, Algebra.norm (AdjoinRoot P) y = AdjoinRoot.root P := by
    rcases isField_tensor_or_norm_surjective (K := AdjoinRoot P) hp' with hF | hall
    · refine hasse' hp' (by rw [hd, hm]) hF _ a0 (fun w => ?_)
        (fun φ => pos_root hm hn γ hirr.separable t k hδ _ a0 hr φ)
      rcases isField_tensor_or_norm_surjective (E := F) (L := L) (K := Fv (AdjoinRoot P) w) hp' with hE | hall
      · obtain ⟨u, ⟨φ⟩⟩ := ex_phi F w
        exact local_all hd hm0 ho hn h1 h2 h3 h6 b hirr.separable hNl hSl hE u φ
          (by rw [aeval_algebraMap_apply, hr, map_zero])
      · exact hall _
    · exact hall _
  set g := GeneralLinearGroup.map (algebraMap F L) γ with hg
  have hA : aeval g.val P = 0 := by
    rw [← aeval_map_algebraMap L, hP, ← Matrix.charpoly_map]
    exact Matrix.aeval_self_charpoly _
  have hgs : sm σ n g.val = g.val := sm_mF_eq_mF _
  obtain ⟨kf, hkf⟩ := ex_kf hA
  refine glob hd hσ kf (fun k => ?_) (fun k => ?_) a0 ?_ y hy g rfl
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective k
    rw [hkf]; exact comm_ae _ _
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective k
    rw [hkf]; exact sm_aeval_eq_self_of_fixed hgs p
  · rw [AdjoinRoot.root, hkf, aeval_X]
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison SimpleTraceFormula.ConjugacyIndexComparison SimpleTraceFormula.TwistedClassCompleteness
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L}
set_option maxHeartbeats 1000000 in
theorem gcCompF [FiniteDimensional F L] [IsGalois F L] (hm : m = 1) (hf : Module.finrank F L = m + 1) (ho : orderOf σ = m + 1) (hn : 0 < n)
    (hS : AdelicGroupProperties) (hAP : AdelicToriProperties)
    (h1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (h2 : ∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u')
    (h3' : ∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι')
    (h6 : ∀ T N : Finset (Pl F), (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) → Nonempty (CMBaseChangeDatum σ m n T N wI))
    (b : CMBaseChangeDatum σ m n T N wI) (c : ℝ) (hc : 0 < c) (m₀ : Measure (CMLocalGLProduct n T)) (v : T)
    (φ₀ : Fin (m + 1) → CMLocalGLProduct n T → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (B : ArchimedeanGL₄ F n → ℂ)
    (hE : ∀ y : Fin (m + 1) → CMLocalGLProduct n T, (∀ k, φ₀ k (y k) ≠ 0) → Ell ((List.ofFn y).reverse.prod v))
    (hNl : ∀ (u : N) (γ : GLv (Fin n) u.1), Sep γ → (∃ g : GLv (Fin n) u.1, f u (g⁻¹ * γ * g) ≠ 0) →
      ∃ δ, Commute δ ((b.le u).j n γ) ∧ nrm ((b.le u).θ n) (m + 1) δ = (b.le u).j n γ)
    (hSl : ∀ γ : FiniteAdelicGLAwayFrom₂ n (T ∪ N), HasRegularRationalCharpoly _ γ → (∃ g : FiniteAdelicGLAwayFrom₂ n (T ∪ N), one (T ∪ N) (g⁻¹ * γ * g) ≠ 0) →
      ∃ δ, Commute δ (b.jS γ) ∧ nrm b.θS (m + 1) δ = b.jS γ)
    (hIl : ∀ γ : ArchimedeanGL₄ F n, IsRegularSemisimpleAtRealPlaces γ → (∃ g : ArchimedeanGL₄ F n, B (g⁻¹ * γ * g) ≠ 0) →
      ∃ δ, Commute δ (jR n wI γ) ∧ nrm (θR L n) (m + 1) δ = jR n wI γ)
    (γ'' : GA F (Fin n)) (hγ'' : γ'' ∈ Gam F n ((m + 1) * c)) (x : GA F (Fin n))
    (hx : Psi b m₀ φ₀ f B (x⁻¹ * γ'' * x) ≠ 0) :
    ∃ (γ' : GL (Fin n) F) (k : ℤ), γ'' = rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k ∧ Irreducible γ'.val.charpoly ∧
      ∃ δ : GL (Fin n) L, Commute δ (GeneralLinearGroup.map (algebraMap F L) γ') ∧
        nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ' := by
  obtain ⟨⟨γ', k⟩, rfl⟩ := Soft.mem_Gam.1 hγ''
  have hext := (hS F n).ext
  dsimp only at hx ⊢
  unfold Psi at hx
  have g1 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have g2 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have g3 := left_ne_zero_of_mul (right_ne_zero_of_mul hx)
  have g4 := right_ne_zero_of_mul (right_ne_zero_of_mul hx)
  have hcj : ∀ w : Pl F, cp w (x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k) * x).2 =
      (cp w x.2)⁻¹ * cp w (rationalToAdelicGL₄ F _ γ').2 * cp w x.2 := fun w => by
    rw [conj_fin, map_mul, map_mul, map_inv]
  have hirr : Irreducible γ'.val.charpoly := by
    obtain ⟨y, hy, e⟩ := chain m₀ m φ₀ _ g1
    have hell : Irreducible ((List.ofFn y).reverse.prod v).val.charpoly := hE y hy
    rw [e, b.F_T, hcj, GeometricComparison.component_rational_eq_map] at hell
    have e3 : ((cp v.1 x.2)⁻¹ * GeneralLinearGroup.map (algebraMap F (Fv F v.1)) γ' * cp v.1 x.2).val.charpoly =
        (GeneralLinearGroup.map (algebraMap F (Fv F v.1)) γ').val.charpoly := by
      simp
    rw [e3, GeometricComparison.charpoly_generalLinearGroup_map] at hell
    exact Polynomial.Monic.irreducible_of_irreducible_map _ _ (Matrix.charpoly_monic _) hell
  have hsep : γ'.val.charpoly.Separable := hirr.separable
  have hN : ∀ u : N, ∃ δ, Commute δ ((b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ')).1.2 u)) ∧
      nrm ((b.le u).θ n) (m + 1) δ = (b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ')).1.2 u) := fun u =>
    hNl u _ (B_sep b hAP hn hsep u) ⟨(b.eF x).1.2 u, by
      have := Finset.prod_ne_zero_iff.1 g2 u (Finset.mem_univ u)
      rwa [b.F_N, hcj, ← b.F_N, ← b.F_N] at this⟩
  obtain ⟨-, -, c2, -⟩ := baseSplitting_rational_mul_central_zpow b hext γ' ((m + 1) * c) k
  have e2 : (b.eF (x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k) * x)).2.1 =
      ((b.eF x).2.1)⁻¹ * (b.eF (rationalToAdelicGL₄ F _ γ')).2.1 * (b.eF x).2.1 := by
    rw [← c2]; simp only [map_mul, map_inv, Prod.snd_mul, Prod.fst_mul, Prod.snd_inv, Prod.fst_inv]
  have hO := hSl (b.eF (rationalToAdelicGL₄ F _ γ')).2.1 ⟨_, hsep, C_eval hAP hn hsep, away_component_hasCharpoly b hAP hn hsep⟩
    ⟨(b.eF x).2.1, by rw [← e2]; exact g3⟩
  have e4 : (b.eF (x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k) * x)).2.2 =
      x.1⁻¹ * (rationalToAdelicGL₄ F (Fin n) γ' * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k).1 * x.1 := by
    rw [b.F_inf]; simp only [Prod.fst_mul, Prod.fst_inv]
  have hI := hIl (rationalToAdelicGL₄ F (Fin n) γ' * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k).1 (reg γ' hsep ((m + 1) * c) k)
    ⟨x.1, e4 ▸ g4⟩
  exact ⟨γ', k, rfl, hirr, global_norm_of_local_norms hm hf ho hn h1 h2 h3' h6 b γ' hirr hN hO ((m + 1) * c) k hI⟩
open SimpleTraceFormula.TwistedClassCompleteness in
theorem charpoly_local_twistedNorm (b : CMBaseChangeDatum σ m n T N wI) (ho : orderOf σ = m + 1) (v : T) (x : GA L (Fin n)) (β : GL (Fin n) L) (c : ℝ) (j : ℤ) :
    (GeneralLinearGroup.map (b.ιT v 0).toRingHom ((List.ofFn (b.eL ((GeometricComparison.th σ n x)⁻¹ *
      (rationalToAdelicGL₄ L _ β * scA (aI c) ^ j) * x)).1.1).reverse.prod v)).val.charpoly =
    (GeneralLinearGroup.map (algebraMap L (Fv L (b.wT v 0)))
      (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β)).val.charpoly := by
  set y := (GeometricComparison.th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ β * scA (aI c) ^ j) * x with hy
  have hZ : nrm (GeometricComparison.th σ n) (m + 1) y = x⁻¹ * (rationalToAdelicGL₄ L _ (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β) *
      (scA (aI c) ^ j) ^ (m + 1)) * x := by
    rw [hy, GeometricComparison.nrm_conj' _ _ _ _ (GeometricComparison.th_iter ho x), GeometricComparison.nrm_mul_cen _ _ _ _ (by rw [map_zpow, GeometricComparison.th_a]) (GeometricComparison.a_cen c j),
      ← GeometricComparison.nrm_map (GeneralLinearGroup.map σ.toRingHom) (GeometricComparison.th σ n) (rationalToAdelicGL₄ L (Fin n)) (fun x => (GeometricComparison.th_rat x).symm)]
  have hL := b.L_T (nrm (GeometricComparison.th σ n) (m + 1) y) v 0
  have hE : (b.eL (nrm (GeometricComparison.th σ n) (m + 1) y)).1.1 0 = (List.ofFn (b.eL y).1.1).reverse.prod := by
    rw [extSplitting_twistedNorm]; exact GeometricComparison.nrm_shift m _
  rw [hE] at hL
  rw [← hL, hZ]
  have ha : (((scA (aI c) : GA L (Fin n)) ^ j) ^ (m + 1)).2 = 1 := by
    rw [Prod.pow_snd, GeometricComparison.snd_zpow', GeometricComparison.scalarIdele_archimedean_snd, _root_.one_zpow, one_pow]
  have e : (x⁻¹ * (rationalToAdelicGL₄ L _ (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β) * (scA (aI c) ^ j) ^ (m + 1)) * x).2 =
      x.2⁻¹ * (rationalToAdelicGL₄ L _ (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β)).2 * x.2 := by
    rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, ha, mul_one]
  rw [e, map_mul, map_mul, map_inv, GeometricComparison.component_rational_eq_map, charpoly_units_conj_inv]
theorem gcCompL [IsGalois F L] (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1) (ho : orderOf σ = m + 1) (hn : 0 < n)
    (hS : AdelicGroupProperties) (b : CMBaseChangeDatum σ m n T N wI) (c : ℝ) (hc : 0 < c) (v : T) (φ₀ : Fin (m + 1) → CMLocalGLProduct n T → ℂ)
    (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (A : ArchimedeanGL₄ L n → ℂ)
    (hE : ∀ y : Fin (m + 1) → CMLocalGLProduct n T, (∀ k, φ₀ k (y k) ≠ 0) → Ell ((List.ofFn y).reverse.prod v))
    (δ' : GA L (Fin n)) (hδ' : δ' ∈ Gam L n c) (x : GA L (Fin n)) (hx : Phi b φ₀ φ A ((GeometricComparison.th σ n x)⁻¹ * δ' * x) ≠ 0) :
    ∃ (γ : GL (Fin n) F) (δ : GL (Fin n) L) (j : ℤ) (g : GA L (Fin n)), g ∈ Gam L n c ∧
      Irreducible γ.val.charpoly ∧ Commute δ (GeneralLinearGroup.map (algebraMap F L) γ) ∧
      nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ ∧
      δ' = (GeometricComparison.th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ j) * g := by
  obtain ⟨⟨β, j⟩, rfl, -⟩ := ((hS L n).mem hn c hc δ').1 hδ'
  dsimp only at hx ⊢
  have hy : ∀ k, φ₀ k ((b.eL ((GeometricComparison.th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ β * scA (aI c) ^ j) * x)).1.1 k) ≠ 0 := by
    intro k h
    apply hx
    simp only [Phi]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) h]
    simp
  have hell := hE _ hy
  obtain ⟨hdesc, hrest⟩ := cyclicGlobalAlgebra_holds F L σ m n hp hd ho hn
  obtain ⟨Q, hQ⟩ := hdesc β
  set Nβ := nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β with hNβ
  have hext := b.ιT_ext v 0
  have hvcp : ((List.ofFn (b.eL ((GeometricComparison.th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ β * scA (aI c) ^ j) * x)).1.1).reverse.prod v).val.charpoly =
      Q.map (algebraMap F (Fv F v.1)) := by
    apply Polynomial.map_injective (b.ιT v 0).toRingHom (b.ιT v 0).toRingHom.injective
    rw [← GeometricComparison.charpoly_generalLinearGroup_map, charpoly_local_twistedNorm b ho, GeometricComparison.charpoly_generalLinearGroup_map, hQ, Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a => (hext.1.2 a).symm ▸ rfl
  have hQm : Q.Monic := Polynomial.monic_of_injective (algebraMap F L).injective (by rw [← hQ]; exact charpoly_monic _)
  have hdeg : Q.natDegree = n := by
    rw [← natDegree_map_eq_of_injective (algebraMap F L).injective, ← hQ, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hirr : Irreducible Q := hQm.irreducible_of_irreducible_map (algebraMap F (Fv F v.1)) Q (by rw [← hvcp]; exact hell)
  obtain ⟨M, hM⟩ := MonicCharpolyExistence.ex_charpoly hQm hdeg
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 : (M.map (algebraMap F L)).det = Nβ.val.det := by
      rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, Matrix.charpoly_map, hM, hQ]
    have h2 : (M.map (algebraMap F L)).det = algebraMap F L M.det := ((algebraMap F L).map_det M).symm
    rw [h2, h0, map_zero] at h1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 Nβ.isUnit).ne_zero h1.symm
  let γ : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero M hdet
  have hγ : γ.val.charpoly = Q := hM
  have hγi : Irreducible γ.val.charpoly := hγ ▸ hirr
  obtain ⟨h, hh⟩ := isConj_iff.1 (((hrest γ hγi).2.2) Nβ (by rw [hQ, GeometricComparison.charpoly_generalLinearGroup_map, hγ]))
  have hNδ : nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) ((GeneralLinearGroup.map σ.toRingHom h⁻¹)⁻¹ * β * h⁻¹) =
      GeneralLinearGroup.map (algebraMap F L) γ := by
    rw [GeometricComparison.nrm_conj' _ _ _ _ (CyclicCentraliserAlgebra.th_order ho _), inv_inv, ← hNβ, hh]
  have hfix : GeneralLinearGroup.map σ.toRingHom (GeneralLinearGroup.map (algebraMap F L) γ) =
      GeneralLinearGroup.map (algebraMap F L) γ := Units.ext (CyclicCentraliserAlgebra.sm_mF_eq_mF _)
  refine ⟨γ, (GeneralLinearGroup.map σ.toRingHom h⁻¹)⁻¹ * β * h⁻¹, j, rationalToAdelicGL₄ L _ h, Subgroup.mem_sup_left ⟨h, rfl⟩, hγi,
    comm_nrm _ m (CyclicCentraliserAlgebra.th_order ho) _ _ hNδ hfix, hNδ, ?_⟩
  have e : β = (GeneralLinearGroup.map σ.toRingHom h)⁻¹ *
      ((GeneralLinearGroup.map σ.toRingHom h⁻¹)⁻¹ * β * h⁻¹) * h := by
    rw [map_inv]; group
  rw [GeometricComparison.th_rat, cz' _ _ _ _ (GeometricComparison.a_cen c j (rationalToAdelicGL₄ L _ h)), ← map_inv, ← map_mul, ← map_mul, ← e]
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
