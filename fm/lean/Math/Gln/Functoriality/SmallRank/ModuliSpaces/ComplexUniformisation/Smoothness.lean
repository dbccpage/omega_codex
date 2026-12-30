import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudes.SimilitudeCharacter
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
section
open CategoryTheory AlgebraicGeometry NumberField Set Topology Metric Module Filter
noncomputable section
namespace MiddleDegreeVanishing
namespace UniformizationDimUpperBound
open MiddleDegreeVanishing.SG MiddleDegreeVanishing.LowRankChartMeagre MiddleDegreeVanishing.AffineSubvarietyMeagre MiddleDegreeVanishing.FrameBlockCoordinateContinuity
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem no_inj (hI : UniformisedCohomology.InvDom) {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : finrank ℝ E < 2 * d) {r : ℝ} (hr : 0 < r) (φ : (Fin d → ℂ) → E) (hc : ContinuousOn φ (ball 0 r))
    (hinj : InjOn φ (ball 0 r)) : False := by
  have hfin : finrank ℝ (Fin d → ℂ) = 2 * d := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
  let B : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨L, hL⟩ := (finrank_le_iff_exists_linearMap (R := ℝ) (M := Fin (finrank ℝ E) → ℝ)
    (M' := Fin d → ℂ)).1 (by rw [hfin]; simp; omega)
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  let U : Set (Fin (finrank ℝ E) → ℝ) := L ⁻¹' ball 0 r
  have hU : IsOpen U := isOpen_ball.preimage hLc
  let g : (Fin (finrank ℝ E) → ℝ) → (Fin (finrank ℝ E) → ℝ) := fun u => B (φ (L u))
  have hg : ContinuousOn g U := B.continuous.comp_continuousOn (hc.comp hLc.continuousOn fun u hu => hu)
  have hgi : InjOn g U := fun u hu u' hu' e => hL (hinj hu hu' (B.injective e))
  have hop := hI _ U g hU hg hgi
  have hne : LinearMap.range L ≠ ⊤ := fun h => by
    have h2 := LinearMap.finrank_range_le L
    rw [h, finrank_top, hfin] at h2
    simp at h2
    omega
  obtain ⟨a, ha⟩ := SetLike.exists_not_mem_of_ne_top _ hne rfl
  have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) r := mem_ball_self hr
  have hB0 : ContinuousAt (fun z => B (φ z)) 0 :=
    B.continuous.continuousAt.comp (hc.continuousAt (ball_mem_nhds 0 hr))
  have hmem : g '' U ∈ 𝓝 (B (φ 0)) := hop.mem_nhds ⟨0, by simpa [U] using h0, by simp [g]⟩
  have hev : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), z ∈ ball (0 : Fin d → ℂ) r ∧ B (φ z) ∈ g '' U :=
    Filter.Eventually.and (ball_mem_nhds 0 hr) (hB0.eventually hmem)
  have hT : Tendsto (fun t : ℝ => t • a) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • a) (𝓝 0) (𝓝 ((0 : ℝ) • a)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨hzb, u, hu, hgu⟩, ht⟩ := ((hT.eventually hev).and self_mem_nhdsWithin).exists
  have e : L u = t • a := hinj hu hzb (B.injective hgu)
  refine ha ⟨t⁻¹ • u, ?_⟩
  rw [map_smul, e, smul_smul, inv_mul_cancel₀ ht, one_smul]

omit [NumberField F] [IsCMField F] in
theorem act_one (Z : UniformisedCompactification.Frame₃ F) : UniformisedCompactification.actF (1 : GL UniformisedCompactification.RankFourIndex F).val Z = Z := by
  funext w
  show ((1 : GL UniformisedCompactification.RankFourIndex F).val).map w.embedding * Z w = Z w
  rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

variable (H : SmoothnessInputs) {c : UnitarySimilitudeSetting F} {i : Lev c.D} (S : Sh i c.sC)
include H in
theorem le_dim (hU' : UnitaryLift.Unr F) (hI : UniformisedCohomology.InvDom) [LocallyOfFiniteType S.f] (d : ℕ) {y : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (hy : y ≫ S.f = 𝟙 _)
    (hd : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y) : d ≤ 4 * Fintype.card (InfinitePlace F) := by
  by_contra hlt
  obtain ⟨U, hU1, hU2⟩ := hd
  have hp : UnitarySimilitudeShimura.UniformisationPurity.pt y ∈ U := (UnitarySimilitudeShimura.UniformisationPurity.le_iff y U).1 hU1
  obtain ⟨A, _, _, a, _, ⟨q, hq⟩, ha, hs⟩ := UnitarySimilitudeShimura.UniformisationPurity.std_rel (U.ι ≫ S.f) d ⟨_, hp⟩
  rw [← Category.assoc] at ha
  have := UnitarySimilitudeShimura.UniformisationPurity.finiteType_of_isOpenImmersion (a ≫ U.ι) ha
  have hr : UnitarySimilitudeShimura.UniformisationPurity.pt y ∈ range (a ≫ U.ι) := ⟨q, by
    change U.ι (a q) = _
    rw [hq]; rfl⟩
  obtain ⟨σ₀, -⟩ := UnitarySimilitudeShimura.UniformisationPurity.factor (a ≫ U.ι) ha y hy hr
  obtain ⟨ch, x, v, hv, hz⟩ := H.uh F c i S A d (a ≫ U.ι) σ₀ ha hU'
  have hvE : DifferentiableOn ℂ (fun z => toE (v z)) (ball 0 ch.r) := hv
  refine no_inj hI (E := FrameChangeNormedSpace₂ F) ?_ ch.pos (fun z => psi (v z))
    (psi_cont hvE.continuousOn fun z h => (hz z h).1) fun z hz1 z' hz2 e => ?_
  · simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    omega
  obtain ⟨g, hg, e'⟩ := psi_eq (hz z hz1).1 (hz z' hz2).1 e
  have h1 := (SmoothnessAlongAction.same_iff H S (hz z hz1).1 (hz z' hz2).1 (hz z hz1).2 (hz z' hz2).2).2
    ⟨1, one_mem _, 1, one_mem _, ⟨g, hg, by rw [act_one]; exact e'⟩, by simp⟩
  have h2 := (cancel_mono (a ≫ U.ι)).1 h1
  have h3 : (ch.σ z).toRingHom = (ch.σ z').toRingHom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
  exact ch.inj hz1 hz2 (AlgHom.coe_ringHom_injective h3)

end UniformizationDimUpperBound
end MiddleDegreeVanishing
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Set Topology
noncomputable section
namespace MiddleDegreeVanishing
namespace SmoothnessAtComplexPoints
open MiddleDegreeVanishing.SG MiddleDegreeVanishing.PositiveDefiniteOrbitOpen
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem glue {X Z : EtaleCohomologyTheory.SmallScheme₂} (f : X ⟶ Z) (n : ℕ)
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f)) :
    SmoothOfRelativeDimension n f := by
  choose V hV hs using h
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} n) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{0} n)
  refine IsZariskiLocalAtSource.of_iSup_eq_top V ?_ hs
  rw [eq_top_iff]
  exact fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hV y⟩

theorem open_univ {X : EtaleCohomologyTheory.SmallScheme₂} (f : X ⟶ EtaleCohomologyTheory.Sp ℂ) [LocallyOfFiniteType f] (O : Set X) (hO : IsOpen O)
    (h : ∀ x : EtaleCohomologyTheory.Sp ℂ ⟶ X, x ≫ f = 𝟙 _ → UnitarySimilitudeShimura.UniformisationPurity.pt x ∈ O) (p : X) : p ∈ O := by
  by_contra hp
  obtain ⟨A, _, _, a, _, ⟨q, rfl⟩, ha⟩ := UnitarySimilitudeShimura.UniformisationPurity.aff_ex f p
  have := UnitarySimilitudeShimura.UniformisationPurity.finiteType_of_isOpenImmersion a ha
  have hc : IsClosed (X := PrimeSpectrum A) (a ⁻¹' Oᶜ) := hO.isClosed_compl.preimage a.continuous
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hc
  have hq : (q : PrimeSpectrum A) ∈ PrimeSpectrum.zeroLocus (I : Set A) := hI ▸ hp
  have hne : I ≠ ⊤ := fun e => by
    rw [e] at hq
    exact q.2.ne_top (top_le_iff.1 hq)
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hne
  obtain ⟨σ⟩ := UnitarySimilitudeShimura.UniformisationPurity.pt_ex (A ⧸ I)
  let τ : A →ₐ[ℂ] ℂ := σ.comp (Ideal.Quotient.mkₐ ℂ I)
  have hτ : ∀ b ∈ I, τ b = 0 := fun b hb => by
    have : Ideal.Quotient.mk I b = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hb
    simp [τ, this]
  have hx : (EtaleCohomologyTheory.specMapOfRingHom₂ τ.toRingHom ≫ a) ≫ f = 𝟙 _ := by
    rw [Category.assoc, ha, UnitarySimilitudeShimura.UniformisationPurity.spm_algHom_comp_spm_algebraMap]
    simp
  have h1 := h _ hx
  have h2 : UnitarySimilitudeShimura.UniformisationPurity.pt (EtaleCohomologyTheory.specMapOfRingHom₂ τ.toRingHom) ∈ PrimeSpectrum.zeroLocus (I : Set A) := fun b hb => by
    change τ b ∈ IsLocalRing.maximalIdeal ℂ
    simp [hτ b hb]
  rw [← hI] at h2
  exact h2 h1

variable (H : SmoothnessInputs) {c : UnitarySimilitudeSetting F} {i : Lev c.D} (S : Sh i c.sC)
include H in
theorem to_slice {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) {x : GUa F} {y y₁ : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (h : PtOf c i S Z x y)
    (h₁ : PtOf c i S Z 1 y₁) (d : ℕ) : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y ↔ _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y₁ := by
  refine SmoothnessAlongAction.smoothAt_iff_of_rational_translate₂ H S hZ hZ h h₁ (c.eG.symm x⁻¹) 1 1 (by simp [UniformisedCompactification.detProd]) ?_ ?_ d
  · funext w
    show Z w = (UniformisedCompactification.actF (1 : GL UniformisedCompactification.RankFourIndex F).val Z) w * (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [UniformizationDimUpperBound.act_one, Matrix.mul_one]
  · rw [MulEquiv.apply_symm_apply]
    simp

theorem sh_qc : QuasiCompact S.f := by
  obtain ⟨m, M, h, j, hh, hj, hq, e⟩ := S.qp
  have : QuasiCompact S.π := by rw [← e]; infer_instance
  have := S.cl
  show QuasiCompact (S.c ≫ S.π)
  infer_instance

end SmoothnessAtComplexPoints

theorem shimura_smooth_of_orbitDense_of_invarianceOfDomain (H : SmoothnessInputs) (hO : OrbDense) (hI : UniformisedCohomology.InvDom) : SmU := by
  intro F _ _ _ c i S hU
  obtain ⟨hl, -⟩ := MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S
  have hq := SmoothnessAtComplexPoints.sh_qc S
  have := S.red
  have : CompactSpace S.X := QuasiCompact.compactSpace_of_compactSpace S.f
  have : IsNoetherian S.X := { __ := LocallyOfFiniteType.isLocallyNoetherian S.f }
  obtain ⟨Z₀, hZ₀⟩ := PositiveDefiniteOrbitOpen.neg_ex (F := F)
  obtain ⟨y₀, h₀⟩ := SmoothnessAlongAction.ex H S hZ₀ 1
  obtain ⟨d, x, hx, hsm, -⟩ := UnitarySimilitudeShimura.UniformisationPurity.start S.f _
    (irreducibleComponent_mem_irreducibleComponents (UnitarySimilitudeShimura.UniformisationPurity.pt y₀))
  obtain ⟨Z₁, x₁, hZ₁, h₁⟩ := SmoothnessAlongAction.surj H S hU x hx
  obtain ⟨y₁, hy₁⟩ := SmoothnessAlongAction.ex H S hZ₁ 1
  have hs₁ := (SmoothnessAtComplexPoints.to_slice H S hZ₁ h₁ hy₁ d).1 hsm
  have hall : ∀ Z y, UniformisedCompactification.IsNeg Z → PtOf c i S Z 1 y → _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y :=
    fun Z y hZ hy => UniformizationDimLowerBound.smoothAt_of_smoothAt_of_isNeg H hO S hU hZ₁ hy₁ d hs₁ hZ hy
  have hpt : ∀ x : EtaleCohomologyTheory.Sp ℂ ⟶ S.X, x ≫ S.f = 𝟙 _ → _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d x := fun x hx => by
    obtain ⟨Z, x', hZ, h⟩ := SmoothnessAlongAction.surj H S hU x hx
    obtain ⟨y, hy⟩ := SmoothnessAlongAction.ex H S hZ 1
    exact (SmoothnessAtComplexPoints.to_slice H S hZ h hy d).2 (hall Z y hZ hy)
  have hd : d = 4 * Fintype.card (InfinitePlace F) :=
    le_antisymm (UniformizationDimUpperBound.le_dim H S hU hI d hx (hpt x hx)) (UniformizationDimLowerBound.ge_dim H S hU d hall)
  rw [← hd]
  refine SmoothnessAtComplexPoints.glue S.f d fun p => ?_
  obtain ⟨V, hV, hs⟩ := SmoothnessAtComplexPoints.open_univ S.f (UnitarySimilitudeShimura.UniformisationPurity.SmoothLocusOfDim S.f d) (UnitarySimilitudeShimura.UniformisationPurity.isOpen_smoothLocus₂ d)
    (fun x hx => (UnitarySimilitudeShimura.UniformisationPurity.smAt_iff_pt_mem_Sm d x).1 (hpt x hx)) p
  exact ⟨V, hV, hs⟩

end MiddleDegreeVanishing
end
end
