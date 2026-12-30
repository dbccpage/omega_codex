import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathHypotheses
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace RealWhittakerModels
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (WhittakerFunctionalData₂ Cc opG op_l op_f AmbientHilbertSpace ambientHilbertEmbedding πB test_c test_l)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR matL pF jG)
open UnitaryWhittaker.FlathDecomposition (Hyp pC_eq_one_of_mem_finiteAdelic pV_eq_one_of_mem_Ginf semilocalCharacter_zero W_add W_smul W_left mem_unipotent_iff_radical piS compactApproximateIdentity₂)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
theorem exT [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {𝒩 : Set (Subgroup (AdelicOddUnitary E n))} {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)}
    (hC : ClosedInv (ΓG E n) 𝒩 m.μ m.D σ) : ∃ T' : HS hC →L[ℂ] AmbientHilbertSpace m.fd, (∀ (φ : σ) h, T' (jH hC φ) = ambientHilbertEmbedding m.fd ⟨φ.1, h⟩) ∧
      ∀ g x, T' ((PI hC m.fd).ρ g x) = (πB m.fd).ρ g (T' x) := by
  have le : σ ≤ LocalHarmonicAnalysis.C2S (ΓG E n) m.μ m.D ∅ := fun φ h => mem_squareIntegrable_of_closedInv hC ⟨φ, h⟩
  obtain ⟨U, -, t1, t2⟩ := LocalHarmonicAnalysis.RestrictedProductFlath.exists_inc hC m.fd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant m.fd) le
  exact ⟨U.toContinuousLinearMap, fun φ h => t1 φ, t2⟩
namespace Dat
variable (d : Dat E n)
theorem pp_one_mk (h : FiniteAdelicSubgroup E n) : d.pp (1, h) = h.1 := by
  rw [d.pp_eq_eG_mul]; simp
include d in
theorem fin_closed : IsClosed (FiniteAdelicSubgroup E n : Set (AdelicOddUnitary E n)) := by
  have : (FiniteAdelicSubgroup E n : Set (AdelicOddUnitary E n)) = {h | (d.eX h).1 = 1} := Set.ext fun h => by
    constructor
    · intro hh
      have e : h = d.pp (1, ⟨h, hh⟩) := (d.pp_one_mk ⟨h, hh⟩).symm
      show (d.eX h).1 = 1
      rw [e, d.projection_section_eq]
    · intro hh
      have hh' : (d.eX h).1 = 1 := hh
      have e := d.hp h
      rw [show d.eX h = (1, (d.eX h).2) from Prod.ext hh' rfl, d.pp_one_mk] at e
      exact e ▸ (d.eX h).2.2
  rw [this]
  exact isClosed_eq (continuous_fst.comp d.eX.continuous) continuous_const
open Classical in
theorem eG_mulSingle_eq_jC (H : Hyp ψ m) (w) (g : RealOddUnitary n) : (d.eG (MonoidHom.mulSingle (fun _ => RealOddUnitary n) w g)).1 = archimedeanInclusion₂ w g := by
  obtain ⟨-, h, -⟩ := H.pl
  obtain ⟨a, b, c⟩ := h w g
  refine H.ext (fun w' => ?_) fun v => by rw [pV_eq_one_of_mem_Ginf (d.eG _).2, c]
  rw [d.hG]
  by_cases e : w' = w
  · subst e; simp [a]
  · rw [b w' e]; simp [e]
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] [MeasurableSpace (ArchimedeanUnitaryGroup E n)] [BorelSpace (ArchimedeanUnitaryGroup E n)]
  [LocallyCompactSpace (FiniteAdelicSubgroup E n)]
open Classical in
theorem hom_c (H : Hyp ψ m) {τ : Submodule ℂ (AdelicOddUnitary E n → ℂ)} (hτ : IsCusp m τ) {w} {A : URep (RealOddUnitary n)} (hc : Contains m τ A (archimedeanInclusion₂ w))
    {E1 : URep (ArchimedeanUnitaryGroup E n)} (hE : JSp E1 (ur (piS H hτ)) (j1 d.pp) (j2 d.pp) ≠ ⊥) :
    BoundedIntertwiners A (ur E1) ((MonoidHom.id (ArchimedeanUnitaryGroup E n)).comp (MonoidHom.mulSingle (fun _ => RealOddUnitary n) w)) ≠ ⊥ := by
  refine LocalHarmonicAnalysis.GlobalFlathSymplectic.hom_down (d.fl H).toGen2 hE ?_
  obtain ⟨φ, hφ, u, u0, h⟩ := hc
  refine LocalHarmonicAnalysis.GlobalFlathSymplectic.hom_gns A _ _ (x := jH hτ.1 ⟨φ, hφ⟩) u0 fun g => ?_
  rw [← h]
  have e : (j1 d.pp).comp ((MonoidHom.id (ArchimedeanUnitaryGroup E n)).comp (MonoidHom.mulSingle (fun _ => RealOddUnitary n) w)) g = archimedeanInclusion₂ w g := by
    show d.pp (_, 1) = _
    rw [d.pp_eq_eG_mul]
    simpa using d.eG_mulSingle_eq_jC H w g
  rw [e]
  show ⟪jH hτ.1 ⟨φ, hφ⟩, π0 hτ.1 (archimedeanInclusion₂ w g) (jH hτ.1 ⟨φ, hφ⟩)⟫_ℂ = _
  rw [π0_j hτ.1 m.fd, inner_hilbertEmbedding]
  refine integral_congr_ae ?_
  filter_upwards [jH_ae_eq_restrict hτ.1 ⟨φ, hφ⟩] with y hy
  rw [hy]
  rfl
variable (ν : Measure (ArchimedeanUnitaryGroup E n)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {W : AmbientHilbertSpace m.fd →ₗ[ℂ] ℂ} (S : WhittakerFunctionalData₂ m.fd d.eS d.pp W (· ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (fun u => (ψ.χ (UnitaryLift.whittakerArgument u))⁻¹))
  (hW : ∀ g φ, W ((πB m.fd).ρ g (ambientHilbertEmbedding m.fd φ)) = UnitaryLift.Wφ ψ m φ.1 g)
include S hW ν in
theorem core (H : Hyp ψ m) {σ σ' : Submodule ℂ (AdelicOddUnitary E n → ℂ)} (h1 : IsCusp m σ) (h1' : IsCusp m σ') {E1 : URep (ArchimedeanUnitaryGroup E n)} {ip ip'}
    (P : FlathSmoothTensorDecomposition (d.fl H).toGen2 (PI h1.1 m.fd) E1 ip) (P' : FlathSmoothTensorDecomposition (d.fl H).toGen2 (PI h1'.1 m.fd) E1 ip')
    (g1 : Generic ψ m σ) {WR} (occ : ArchimedeanWhittakerOccurs ψ m σ' WR) : ArchimedeanWhittakerOccurs ψ m σ WR := by
  obtain ⟨T, t1, t2⟩ := exT h1.1
  obtain ⟨T', t1', t2'⟩ := exT h1'.1
  have sm := H.sm σ h1
  obtain ⟨WR0, ⟨φ0, s0, h0, hh0, e0⟩, n0⟩ := sm.2.2.2 g1
  have y0 := d.whittaker_mem_smoothedFunctionalSpan ν S hW h1.1 t1 t2 H P s0 ⟨h0, hh0⟩
  have v0 : UnitaryLift.Wφ ψ m φ0 (d.pp (1, ⟨h0, hh0⟩)) ≠ 0 := by
    have := e0 1 (one_mem _)
    rw [one_mul] at this
    rw [d.pp_one_mk]
    exact this ▸ n0
  obtain ⟨κ0, a0, t0, x0, n1⟩ : ∃ (κ0 : IntertwinerSpace h1.1 m.fd E1 d.pp) (a0 : _), (uL (AutomorphicRepresentationsGL.CP E) n).Test a0 ∧ ∃ x0,
      lam ν m.fd h1.1 W T d.pp κ0 (fun z => a0 ((uL _ n).r z)) x0 ≠ 0 := by
    by_contra! hz
    refine v0 (Submodule.span_induction (p := fun f _ => f (1 : ArchimedeanUnitaryGroup E n) = 0) ?_ rfl (fun _ _ _ _ a b => ?_)
      (fun c _ _ a => ?_) y0)
    · rintro _ ⟨κ, a, ta, y, rfl⟩
      simpa using hz κ a ta y
    · simp [a, b]
    · simp [a]
  obtain ⟨φ', s', h', hh', e⟩ := occ
  have y' := d.whittaker_mem_smoothedFunctionalSpan ν S hW h1'.1 t1' t2' H P' s' ⟨h', hh'⟩
  choose c c0 hc using H.pl.2.2.2.2.2.2.2.2.2.1
  have hα : ∀ w, -Real.pi * c w ≠ 0 := fun w => mul_ne_zero (neg_ne_zero.2 Real.pi_ne_zero) (c0 w)
  have key : ∀ f ∈ SmoothedFunctionalSpan ν d h1'.1 T' W E1, ∃ φ, SmV m σ φ ∧ ∀ g, f g = UnitaryLift.Wφ ψ m φ (d.pp (g, 1)) := fun f hf => by
    refine Submodule.span_induction (p := fun f _ => ∃ φ, SmV m σ φ ∧ ∀ g, f g = UnitaryLift.Wφ ψ m φ (d.pp (g, 1))) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨κ', a, ta, y, rfl⟩
      obtain ⟨b, hb⟩ := du hα ν (c1_eq H hc) E1 _ _ (d.lam_wf ν S h1.1 t2 κ0 H) (d.lam_wf ν S h1'.1 t2' κ' H) a0 x0 t0 n1
      obtain ⟨φ1, s1, e1⟩ := d.co ν S hW h1.1 t1 t2 H κ0 ta y
      refine ⟨b • φ1, (sm.1 φ1 φ1 b 1 s1 s1).2.1, fun g => ?_⟩
      have := hb (fun M => a ((uL _ n).r g⁻¹ * M)) (test_l ta g⁻¹) y
      simp only [← map_mul] at this
      exact this.trans (by rw [e1 g, W_smul])
    · exact ⟨(0 : ℂ) • φ0, (sm.1 φ0 φ0 0 1 s0 s0).2.1, fun g => by rw [W_smul]; simp⟩
    · rintro f1 f2 _ _ ⟨a, sa, ea⟩ ⟨b, sb, eb⟩
      refine ⟨a + b, (sm.1 a b 1 1 sa sb).1, fun g => ?_⟩
      rw [W_add (h1.1.1 sa.1).1 (h1.1.1 sb.1).1, Pi.add_apply, ea, eb]
    · rintro z f _ ⟨a, sa, ea⟩
      exact ⟨z • a, (sm.1 a a z 1 sa sa).2.1, fun g => by rw [W_smul, Pi.smul_apply, ea, smul_eq_mul]⟩
  obtain ⟨φ, s, hφ⟩ := key _ y'
  refine ⟨φ, s, 1, one_mem _, fun g hg => ?_⟩
  have := hφ (d.eG.symm ⟨g, hg⟩)
  rw [d.pp_eq_eG_mul, d.pp_eq_eG_mul] at this
  simp only [ContinuousMulEquiv.apply_symm_apply] at this
  rw [e g hg, this]
  rfl
end Dat
open Classical in
theorem commonArchimedeanWhittaker_of_hyp (H : Hyp ψ m) : CommonArchimedeanWhittaker ψ m := by
  intro σ0 σ σ' h1 h1' g1 g1' c c' WR occ
  obtain ⟨d⟩ := RealWhittakerModels.Hyp.dat H
  have := m.haar
  have := H.rinv
  have : LocallyCompactSpace (FiniteAdelicSubgroup E n) := locallyCompactSpace_closed_subgroup d.fin_closed
  borelize (ArchimedeanUnitaryGroup E n)
  have : (Measure.haar : Measure (ArchimedeanUnitaryGroup E n)).IsMulRightInvariant := LocalHarmonicAnalysis.StrongMultiplicityOne₂.rightG m.μ Measure.haar d.eS
  obtain ⟨W, S, hW⟩ := d.exS H
  have a1 := LocalHarmonicAnalysis.unitaryFlathProperty_holds _ _ _ _ (d.fl H) (piS H h1) m.μ (compactApproximateIdentity₂ H h1)
  have a2 := LocalHarmonicAnalysis.unitaryFlathProperty_holds _ _ _ _ (d.fl H) (piS H h1') m.μ (compactApproximateIdentity₂ H h1')
  obtain ⟨E1, hE⟩ := a1.1
  obtain ⟨E1', hE'⟩ := a2.1
  have ue : LocalHarmonicAnalysis.UEq E1 E1' := LocalHarmonicAnalysis.GlobalFlathSymplectic.unitaryEquiv_of_forall_factor_hom_ne_bot (MonoidHom.id (ArchimedeanUnitaryGroup E n)) Function.surjective_id σ0 E1 E1'
    (fun w => d.hom_c H h1 (c w) hE) fun w => d.hom_c H h1' (c' w) hE'
  have hE2 := LocalHarmonicAnalysis.GlobalFlathSymplectic.hom_ne_bot_of_unitaryEquiv ue (LocalHarmonicAnalysis.GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE')
  obtain ⟨ip, P⟩ := a1.2 E1 (LocalHarmonicAnalysis.GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  obtain ⟨ip', P'⟩ := a2.2 E1 hE2
  exact d.core Measure.haar S hW H h1 h1' P P' g1 occ
end RealWhittakerModels
theorem whittakerComponent_holds : AllCommonArchimedeanWhittaker := fun B E _ _ _ n ψ m hU hn pl sm lw =>
  RealWhittakerModels.commonArchimedeanWhittaker_of_hyp ⟨pl, sm, lw, B.2.2.2.1 E _ _ (unitaryDatumG E n) hU, B.2.2.2.2.2 E _ _ (unitaryDatumG E n) hU, hn⟩
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace FlathDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (Lam Good lam_ap multiplicityRep_apply)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
abbrev NN (v : V E) : Set (LocalOddUnitary n v) := (OddUnitaryBorelRadical n (SemilocalCompletion v) : Set (LocalOddUnitary n v))
abbrev χN (ψ : UnramifiedTraceCharacter E) (v : V E) (x : LocalOddUnitary n v) : ℂ := (semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument x))⁻¹
section rp
variable {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = pV v h.1)
  (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v)
include hK in
theorem sph_iff {v : V E} {W : LocalOddUnitary n v → ℂ} : LocalHarmonicAnalysis.Sph (R.Kc v 0) W ↔ UnitaryLift.IsNormalizedSphericalOddUnitary W := by rw [hK]; rfl
include hK in
theorem pure_iff {𝒲 : UnitaryLift.WMs E n} {W} : R.Pure 𝒲 W ↔ UnitaryLift.IsPureTensorOddUnitary 𝒲 W := by
  simp only [LocalHarmonicAnalysis.RestrictedProductData.Pure, UnitaryLift.IsPureTensorOddUnitary, sph_iff hK]
include hR hK in
theorem span_eq (𝒲 : UnitaryLift.WMs E n) : R.Span 𝒲 = Submodule.span ℂ
    {P | ∃ W, UnitaryLift.IsPureTensorOddUnitary 𝒲 W ∧ P = fun h : FiniteAdelicSubgroup E n => ∏ᶠ v, W v (pV v h.1)} := by
  simp only [LocalHarmonicAnalysis.RestrictedProductData.Span, pure_iff hK, hR]
end rp
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)} (H : Hyp ψ m) (hσ : IsCusp m σ)
theorem sectionWhittakerValue_of_good {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = pV v h.1)
    {E' : URep (ArchimedeanUnitarySubgroup E n)} {u : E'.E} (hu : Good j1 j2 (EmbeddedFormsRange H hσ) u) :
    R.IsWhittakerAtEveryPlace (NN (n := n)) (χN ψ) (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ))) (Lam j1 j2 (W0 (ψ := ψ) H hσ) u) :=
  fun v x hx j => by
    have := whittakerFunctional_unipotent (ψ := ψ) H hσ (hu j) (localEmb_mem_unipotent R hR hx)
    rw [H.chi_emb hR hx] at this
    change W0 (ψ := ψ) H hσ ((piS H hσ).ρ (R.emb v x).1 (j.1 u)) =
      (semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument x))⁻¹ * W0 (ψ := ψ) H hσ (j.1 u)
    exact this
theorem exU {E' : URep (ArchimedeanUnitarySubgroup E n)} {ip : JSp E' (ur (piS H hσ)) j1 j2 →ₗ⋆[ℂ] JSp E' (ur (piS H hσ)) j1 j2 →ₗ[ℂ] ℂ}
    (P : FlathSmoothTensorDecomposition H.fl.toGen2 (ur (piS H hσ)) E' ip) (hg : Generic ψ m σ) :
    ∃ u : E'.E, Good j1 j2 (EmbeddedFormsRange H hσ) u ∧ Lam j1 j2 (W0 (ψ := ψ) H hσ) u ≠ 0 :=
  ((H.sm σ hσ).2.2.2 hg).elim fun WR hWR => hWR.1.elim fun φ hφ => hφ.2.elim fun h0 hh0 => by
    have s := (H.sm σ hσ).1 φ φ 0 h0 hφ.1 hφ.1
    have s' := (H.sm σ hσ).1 (rt h0 φ) (rt h0 φ) 0 1 s.2.2.1 s.2.2.1
    have x0 : W0 (ψ := ψ) H hσ (iS H hσ ⟨rt h0 φ, s.2.2.1.1⟩) ≠ 0 := by
      have := W0_eq (ψ := ψ) H hσ ⟨rt h0 φ, s.2.2.1.1⟩ 1
      have e2 : (piS H hσ).ρ 1 (iS H hσ ⟨rt h0 φ, s.2.2.1.1⟩) = iS H hσ ⟨rt h0 φ, s.2.2.1.1⟩ := by rw [map_one]; rfl
      rw [e2] at this
      rw [this]
      have e1 := hh0.2 1 (one_mem _)
      rw [one_mul] at e1
      simp only [UnitaryLift.Wφ, rt, mul_one] at e1 ⊢
      rw [← e1]; exact hWR.2
    exact LocalHarmonicAnalysis.GlobalFlathSymplectic.exists_inducedFunctional_ne_zero H.fl.lg P (rtX H hσ) (⟨⟨rt h0 φ, s.2.2.1.1⟩, rfl⟩ : iS H hσ ⟨_, _⟩ ∈ EmbeddedFormsRange H hσ)
      ((mem_smoothedVectors_iff_isFiniteSmooth H hσ _).2 s'.2.2.2.1) x0
end FlathDecomposition
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace FlathDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (Lam Good lam_ap multiplicityRep_apply)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)} (H : Hyp ψ m) (hσ : IsCusp m σ)
section pk
variable {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = pV v h.1)
  (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v) {E' : URep (ArchimedeanUnitarySubgroup E n)}
  {ip : JSp E' (ur (piS H hσ)) j1 j2 →ₗ⋆[ℂ] JSp E' (ur (piS H hσ)) j1 j2 →ₗ[ℂ] ℂ}
  (P : FlathSmoothTensorDecomposition H.fl.toGen2 (ur (piS H hσ)) E' ip) {u : E'.E} (hu : Good j1 j2 (EmbeddedFormsRange H hσ) u)
  (h0 : Lam j1 j2 (W0 (ψ := ψ) H hσ) u ≠ 0)
include hR hK P hu h0
theorem st : (∀ Λ', R.IsWhittakerAtEveryPlace (NN (n := n)) (χN ψ) (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ))) Λ' →
      ∃ c : ℂ, Λ' = c • Lam j1 j2 (W0 (ψ := ψ) H hσ) u) ∧
    (∃ 𝒰, (∀ v, LocalHarmonicAnalysis.IsWhittakerModel (NN v) (χN ψ v) (𝒰 v)) ∧ (∀ᶠ v in cofinite, ∃ W ∈ 𝒰 v, LocalHarmonicAnalysis.Sph (R.Kc v 0) W) ∧
      ∀ y, (fun h => Lam j1 j2 (W0 (ψ := ψ) H hσ) u (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ)) h y)) ∈ R.Span 𝒰) ∧
    ∀ 𝒰, (∀ v, IrrAdmFn (𝒰 v)) → (∀ y, (fun h => Lam j1 j2 (W0 (ψ := ψ) H hσ) u
      (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ)) h y)) ∈ R.Span 𝒰) → ∀ W, R.Pure 𝒰 W →
      ∃ y, ∀ h, Lam j1 j2 (W0 (ψ := ψ) H hσ) u (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ)) h y) = ∏ᶠ v, W v (R.ev v h) :=
  LocalHarmonicAnalysis.RestrictedProductData.restrictedProductWhittakerUniqueness_holds R NN (χN ψ) H.lw.1 (by simp only [hK]; exact H.lw.2) _ _ P.adm P.irr
    ⟨ip, P.pd.1, P.pd.2, P.inv⟩ _ (sectionWhittakerValue_of_good H hσ hR hu) h0
end pk
end FlathDecomposition
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace FlathDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (Lam Good lam_ap multiplicityRep_apply)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)} (H : Hyp ψ m) (hσ : IsCusp m σ)
section pk
variable {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = pV v h.1)
  (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v) {E' : URep (ArchimedeanUnitarySubgroup E n)}
  {ip : JSp E' (ur (piS H hσ)) j1 j2 →ₗ⋆[ℂ] JSp E' (ur (piS H hσ)) j1 j2 →ₗ[ℂ] ℂ}
  (P : FlathSmoothTensorDecomposition H.fl.toGen2 (ur (piS H hσ)) E' ip) {u : E'.E} (hu : Good j1 j2 (EmbeddedFormsRange H hσ) u)
  (h0 : Lam j1 j2 (W0 (ψ := ψ) H hσ) u ≠ 0)
include hR hK P hu h0
omit hu h0 in
theorem lam_fn {u' : E'.E} (hu' : Good j1 j2 (EmbeddedFormsRange H hσ) u') (y : JSp E' (ur (piS H hσ)) j1 j2) :
    ∃ φ : σ, IsFiniteSmooth φ.1 ∧ ∀ h : FiniteAdelicSubgroup E n,
      Lam j1 j2 (W0 (ψ := ψ) H hσ) u' (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ)) h y) = UnitaryLift.Wφ ψ m φ.1 h.1 := by
  refine (LinearMap.mem_range.1 (hu' y)).elim fun φ e => ?_
  refine ⟨φ, (mem_smoothedVectors_iff_isFiniteSmooth H hσ φ).1 (by rw [e]; exact y.2.2.mono fun k hk => hk u'), fun h => ?_⟩
  rw [lam_ap, multiplicityRep_apply, ← e]
  exact W0_eq H hσ φ _
omit h0 in
theorem lam_span {𝒲 : UnitaryLift.WMs E n} (hc : UnitaryLift.IsComp ψ m σ 𝒲) (y : JSp E' (ur (piS H hσ)) j1 j2) :
    (fun h => Lam j1 j2 (W0 (ψ := ψ) H hσ) u (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ)) h y)) ∈ R.Span 𝒲 := by
  refine (lam_fn H hσ hR hK P hu y).elim fun φ hφ => ?_
  have e := hφ.2
  have := hc.2.2 _ φ.2 hφ.1 1 (one_mem _)
  rw [← span_eq hR hK] at this
  simp only [one_mul] at this
  rwa [← funext e] at this
end pk
end FlathDecomposition
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace FlathDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (Lam Good lam_ap multiplicityRep_apply)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)} (H : Hyp ψ m) (hσ : IsCusp m σ)
section pk
variable {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = pV v h.1)
  (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v) {E' : URep (ArchimedeanUnitarySubgroup E n)}
  {ip : JSp E' (ur (piS H hσ)) j1 j2 →ₗ⋆[ℂ] JSp E' (ur (piS H hσ)) j1 j2 →ₗ[ℂ] ℂ}
  (P : FlathSmoothTensorDecomposition H.fl.toGen2 (ur (piS H hσ)) E' ip) {u : E'.E} (hu : Good j1 j2 (EmbeddedFormsRange H hσ) u)
  (h0 : Lam j1 j2 (W0 (ψ := ψ) H hσ) u ≠ 0)
include hR hK P hu h0
theorem occ {𝒲 : UnitaryLift.WMs E n} (hc : UnitaryLift.IsComp ψ m σ 𝒲) {W} (hW : UnitaryLift.IsPureTensorOddUnitary 𝒲 W) :
    ∃ y, ∀ h, Lam j1 j2 (W0 (ψ := ψ) H hσ) u (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ)) h y) = ∏ᶠ v, W v (R.ev v h) :=
  (st H hσ hR hK P hu h0).2.2 𝒲 (fun v => (hc.1 v).1) (lam_span H hσ hR hK P hu hc) W ((pure_iff hK).2 hW)
omit hR P hu h0 in
theorem exists_pure_family_apply_one_ne_zero {𝒲 : UnitaryLift.WMs E n} (hc : UnitaryLift.IsComp ψ m σ 𝒲) :
    ∃ W0 : ∀ v, LocalOddUnitary n v → ℂ, R.Pure 𝒲 W0 ∧ ∀ v, W0 v 1 ≠ 0 :=
  AbstractRestrictedProduct.exists_pure_apply_one_ne_zero R (fun v => ⟨(hc.1 v).1.1, (hc.1 v).1.2.1⟩) (hc.2.1.mono fun v ⟨W, hW, s⟩ => ⟨W, hW, (sph_iff hK).2 s⟩)
end pk
end FlathDecomposition
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace FlathDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (Lam Good lam_ap multiplicityRep_apply)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)} (H : Hyp ψ m) (hσ : IsCusp m σ)
section pk
variable {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = pV v h.1)
  (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v) {E' : URep (ArchimedeanUnitarySubgroup E n)}
  {ip : JSp E' (ur (piS H hσ)) j1 j2 →ₗ⋆[ℂ] JSp E' (ur (piS H hσ)) j1 j2 →ₗ[ℂ] ℂ}
  (P : FlathSmoothTensorDecomposition H.fl.toGen2 (ur (piS H hσ)) E' ip) {u : E'.E} (hu : Good j1 j2 (EmbeddedFormsRange H hσ) u)
  (h0 : Lam j1 j2 (W0 (ψ := ψ) H hσ) u ≠ 0)
include hR hK P hu h0
theorem isComp : ∃ 𝒲, UnitaryLift.IsComp ψ m σ 𝒲 := by
  obtain ⟨l, ⟨𝒰, a, b, c⟩, o⟩ := st H hσ hR hK P hu h0
  obtain ⟨W0', hW0, hW1⟩ := AbstractRestrictedProduct.exists_pure_apply_one_ne_zero R (fun v => ⟨(a v).1.1, (a v).1.2.1⟩) b
  refine ⟨𝒰, fun v => ⟨(a v).1, fun W hW x hx g => (a v).2 W hW x hx g, fun lam hl => ?_⟩,
    b.mono fun v ⟨W, hW, s⟩ => ⟨W, hW, (sph_iff hK).1 s⟩, fun φ hφ fs g hg => ?_⟩
  · exact AbstractRestrictedProduct.wm3 c l (sectionWhittakerValue_of_good H hσ hR hu) (o 𝒰 (fun v => (a v).1) c) hW0 hW1 v lam hl
  · have := LocalHarmonicAnalysis.GlobalFlathSymplectic.functional_translate_mem_of_multiplicityRep H.fl.lg P (rtX H hσ) (⟨⟨φ, hφ⟩, rfl⟩ : iS H hσ ⟨φ, hφ⟩ ∈ EmbeddedFormsRange H hσ)
      ((mem_smoothedVectors_iff_isFiniteSmooth H hσ ⟨φ, hφ⟩).2 fs) (fun u hu => l _ (sectionWhittakerValue_of_good H hσ hR hu)) ⟨g, hg⟩ _ c
    rw [span_eq hR hK] at this
    convert this using 1
    funext h
    exact (W0_eq H hσ ⟨φ, hφ⟩ _).symm
theorem comp_uniq {𝒲 𝒲' : UnitaryLift.WMs E n} (hc : UnitaryLift.IsComp ψ m σ 𝒲) (hc' : UnitaryLift.IsComp ψ m σ 𝒲') : 𝒲' = 𝒲 := by
  obtain ⟨A, hA, hA1⟩ := exists_pure_family_apply_one_ne_zero hK hc
  obtain ⟨B, hB, hB1⟩ := exists_pure_family_apply_one_ne_zero hK hc'
  funext v
  exact le_antisymm
    (AbstractRestrictedProduct.uniq_le (lam_span H hσ hR hK P hu hc) (fun W hW => occ H hσ hR hK P hu h0 hc' ((pure_iff hK).1 hW)) hB hB1 v)
    (AbstractRestrictedProduct.uniq_le (lam_span H hσ hR hK P hu hc') (fun W hW => occ H hσ hR hK P hu h0 hc ((pure_iff hK).1 hW)) hA hA1 v)
end pk
end FlathDecomposition
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace IsLocalFunctionFamily
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (Lam Good lam_ap multiplicityRep_apply)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct)
open UnitaryWhittaker.FlathDecomposition (Hyp piS iS W0 W0_eq EmbeddedFormsRange rtX mem_smoothedVectors_iff_isFiniteSmooth W_smul W_le sectionWhittakerValue_of_good st occ lam_span exists_pure_family_apply_one_ne_zero NN χN pure_iff exU isComp
  comp_uniq exR iS_inj pV_eq_one_of_mem_Ginf)
open ContinuousLinearMap (adjoint)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)}
def Fac (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (f WR : AdelicOddUnitary E n → ℂ) (W : ∀ v : V E, LocalOddUnitary n v → ℂ) : Prop :=
  ∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ h ∈ FiniteAdelicSubgroup E n, UnitaryLift.Wφ ψ m f (g * h) = WR g * ∏ᶠ v, W v (pV v h)
def IsPureSmoothedVector (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)) (𝒲 : UnitaryLift.WMs E n) (f : AdelicOddUnitary E n → ℂ) : Prop :=
  SmV m σ f ∧ ∃ WR W, ArchimedeanWhittakerOccurs ψ m σ WR ∧ IsPureTensorOddUnitary 𝒲 W ∧ Fac ψ m f WR W
theorem isPureSmoothedVector_of_factorization {𝒲 : UnitaryLift.WMs E n} {W f} (s : SmV m σ f) (hW : IsPureTensorOddUnitary 𝒲 W)
    (hF : ∀ g ∈ ArchimedeanUnitarySubgroup E n, ∃ c : ℂ, ∀ h ∈ FiniteAdelicSubgroup E n, UnitaryLift.Wφ ψ m f (g * h) = c * ∏ᶠ v, W v (pV v h)) : IsPureSmoothedVector ψ m σ 𝒲 f := by
  refine ⟨s, ?_⟩
  by_cases z : ∃ h0 ∈ FiniteAdelicSubgroup E n, ∏ᶠ v, W v (pV v h0) ≠ 0
  · obtain ⟨h0, m0, p0⟩ := z
    refine ⟨fun g => (∏ᶠ v, W v (pV v h0))⁻¹ * UnitaryLift.Wφ ψ m f (g * h0), W,
      ⟨_, (SmoothedFunctionSubspace m σ).smul_mem (∏ᶠ v, W v (pV v h0))⁻¹ s, h0, m0, fun g hg => (W_smul _ _).symm⟩, hW, fun g hg h hh => ?_⟩
    obtain ⟨c, hc⟩ := hF g hg
    beta_reduce
    rw [hc h hh, hc h0 m0]
    field_simp
  · push Not at z
    refine ⟨0, W, ⟨_, (SmoothedFunctionSubspace m σ).smul_mem 0 s, 1, one_mem _, fun g hg => ?_⟩, hW, fun g hg h hh => ?_⟩
    · rw [W_smul, zero_mul]; rfl
    · obtain ⟨c, hc⟩ := hF g hg
      rw [hc h hh, z h hh]; simp
theorem isPureSmoothedVector_smul {𝒲 : UnitaryLift.WMs E n} {f} (c : ℂ) (h : IsPureSmoothedVector ψ m σ 𝒲 f) : IsPureSmoothedVector ψ m σ 𝒲 (c • f) := by
  obtain ⟨s, WR, W, ⟨φ, sφ, h0, m0, e⟩, hW, hF⟩ := h
  refine ⟨(SmoothedFunctionSubspace m σ).smul_mem c s, fun g => c * WR g, W, ⟨c • φ, (SmoothedFunctionSubspace m σ).smul_mem c sφ, h0, m0, fun g hg => ?_⟩, hW,
    fun g hg h hh => ?_⟩
  · rw [W_smul]
    beta_reduce
    rw [e g hg]
  · rw [W_smul, hF g hg h hh, mul_assoc]
theorem exists_sum_isPureSmoothedVector_of_mem_span {𝒲 : UnitaryLift.WMs E n} {φ} (h : φ ∈ Submodule.span ℂ {f | IsPureSmoothedVector ψ m σ 𝒲 f}) :
    ∃ (k : ℕ) (f : Fin k → AdelicOddUnitary E n → ℂ), φ = ∑ j, f j ∧ ∀ j, IsPureSmoothedVector ψ m σ 𝒲 (f j) := by
  refine Submodule.span_induction (p := fun φ _ => ∃ (k : ℕ) (f : Fin k → AdelicOddUnitary E n → ℂ), φ = ∑ j, f j ∧ ∀ j, IsPureSmoothedVector ψ m σ 𝒲 (f j))
    ?_ ⟨0, Fin.elim0, by simp, fun j => j.elim0⟩ ?_ ?_ h
  · intro x hx
    exact ⟨1, fun _ => x, by simp, fun _ => hx⟩
  · rintro a b _ _ ⟨k, f, rfl, hf⟩ ⟨l, g, rfl, hg⟩
    refine ⟨k + l, Fin.append f g, by simp [Fin.sum_univ_add], fun j => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact hf i
    · rw [Fin.append_right]; exact hg i
  · rintro c a _ ⟨k, f, rfl, hf⟩
    exact ⟨k, fun j => c • f j, by rw [Finset.smul_sum], fun j => isPureSmoothedVector_smul c (hf j)⟩
section gen
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} {E' : URep G1} {π : UnitaryContinuousRep H}
def evL (u : E'.E) : JSp E' π j1 j2 →ₗ[ℂ] π.E where
  toFun y := y.1 u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end gen
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] (H : Hyp ψ m) (hσ : IsCusp m σ)
def SVp : Submodule ℂ (ur (piS H hσ)).E := SmoothedVectorSubspace hσ.1
theorem mem_image_smoothVectors_iff {x} : x ∈ SVp H hσ ↔ ∃ t : σ, SmV m σ t.1 ∧ iS H hσ t = x := Iff.rfl
section pk
variable {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = pV v h.1)
  (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v) {E' : URep (ArchimedeanUnitarySubgroup E n)}
  {ip : JSp E' (ur (piS H hσ)) FlathDecomposition.j1 FlathDecomposition.j2 →ₗ⋆[ℂ] JSp E' (ur (piS H hσ)) FlathDecomposition.j1 FlathDecomposition.j2 →ₗ[ℂ] ℂ}
  (P : FlathSmoothTensorDecomposition H.fl.toGen2 (ur (piS H hσ)) E' ip) {u : E'.E} (hu : Good FlathDecomposition.j1 FlathDecomposition.j2 (EmbeddedFormsRange H hσ) u)
  (h0 : Lam FlathDecomposition.j1 FlathDecomposition.j2 (W0 (ψ := ψ) H hσ) u ≠ 0)
include hR hK P hu h0
theorem lam_l (u' : E'.E) (hu' : Good FlathDecomposition.j1 FlathDecomposition.j2 (EmbeddedFormsRange H hσ) u') : ∃ c : ℂ,
    Lam FlathDecomposition.j1 FlathDecomposition.j2 (W0 (ψ := ψ) H hσ) u' = c • Lam FlathDecomposition.j1 FlathDecomposition.j2 (W0 (ψ := ψ) H hσ) u :=
  (st H hσ hR hK P hu h0).1 _ (sectionWhittakerValue_of_good H hσ hR hu')
omit hR hK P hu h0 in
theorem W_fac {j : JSp E' (ur (piS H hσ)) FlathDecomposition.j1 FlathDecomposition.j2} {u' : E'.E} {t : σ} (e : iS H hσ t = j.1 u') {g} (hg : g ∈ ArchimedeanUnitarySubgroup E n)
    {h} (hh : h ∈ FiniteAdelicSubgroup E n) : UnitaryLift.Wφ ψ m t.1 (g * h) = Lam FlathDecomposition.j1 FlathDecomposition.j2 (W0 (ψ := ψ) H hσ) (E'.ρ ⟨g, hg⟩ u')
      (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ)) ⟨h, hh⟩ j) := by
  rw [LocalHarmonicAnalysis.GlobalFlathSymplectic.inducedFunctional_translate, ← e]
  exact (W0_eq H hσ t _).symm
set_option maxHeartbeats 2000000 in
theorem pureGenerated_pure {𝒲 : UnitaryLift.WMs E n} {y' : JSp E' (ur (piS H hσ)) FlathDecomposition.j1 FlathDecomposition.j2} {W} (hW : R.Pure 𝒲 W)
    (hy' : ∀ h, Lam FlathDecomposition.j1 FlathDecomposition.j2 (W0 (ψ := ψ) H hσ) u (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ)) h y') = ∏ᶠ v, W v (R.ev v h))
    {u' : E'.E} (gu : Good FlathDecomposition.j1 FlathDecomposition.j2 (EmbeddedFormsRange H hσ) u') {t : σ} (st' : SmV m σ t.1) (e' : iS H hσ t = y'.1 u') :
    IsPureSmoothedVector ψ m σ 𝒲 t.1 := by
  refine isPureSmoothedVector_of_factorization st' ((pure_iff hK).1 hW) fun g hg => ?_
  obtain ⟨c, hcc⟩ := lam_l H hσ hR hK P hu h0 _ (Good.rt (rtX H hσ) gu ⟨g, hg⟩)
  refine ⟨c, fun h hh => ?_⟩
  have a := W_fac H hσ e' hg hh
  have b : Lam FlathDecomposition.j1 FlathDecomposition.j2 (W0 (ψ := ψ) H hσ) (E'.ρ ⟨g, hg⟩ u') (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ)) ⟨h, hh⟩ y') =
      c * Lam FlathDecomposition.j1 FlathDecomposition.j2 (W0 (ψ := ψ) H hσ) u (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ)) ⟨h, hh⟩ y') := LinearMap.congr_fun hcc _
  refine a.trans (b.trans (congrArg _ ((hy' ⟨h, hh⟩).trans ?_)))
  simp only [hR]
end pk
end IsLocalFunctionFamily
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace IsLocalFunctionFamily
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (Lam Good lam_ap multiplicityRep_apply)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct)
open UnitaryWhittaker.FlathDecomposition (Hyp piS iS W0 W0_eq EmbeddedFormsRange rtX mem_smoothedVectors_iff_isFiniteSmooth W_smul W_le sectionWhittakerValue_of_good st occ lam_span exists_pure_family_apply_one_ne_zero NN χN pure_iff exU isComp
  comp_uniq exR iS_inj pV_eq_one_of_mem_Ginf)
open ContinuousLinearMap (adjoint)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)}
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] (H : Hyp ψ m) (hσ : IsCusp m σ)
section pk
variable {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = pV v h.1)
  (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v) {E' : URep (ArchimedeanUnitarySubgroup E n)}
  {ip : JSp E' (ur (piS H hσ)) FlathDecomposition.j1 FlathDecomposition.j2 →ₗ⋆[ℂ] JSp E' (ur (piS H hσ)) FlathDecomposition.j1 FlathDecomposition.j2 →ₗ[ℂ] ℂ}
  (P : FlathSmoothTensorDecomposition H.fl.toGen2 (ur (piS H hσ)) E' ip) {u : E'.E} (hu : Good FlathDecomposition.j1 FlathDecomposition.j2 (EmbeddedFormsRange H hσ) u)
  (h0 : Lam FlathDecomposition.j1 FlathDecomposition.j2 (W0 (ψ := ψ) H hσ) u ≠ 0)
include hR hK P hu h0
set_option maxHeartbeats 1000000 in
theorem decomp {𝒲 : UnitaryLift.WMs E n} (hc : UnitaryLift.IsComp ψ m σ 𝒲) {φ} (s : SmV m σ φ) :
    φ ∈ Submodule.span ℂ {f | IsPureSmoothedVector ψ m σ 𝒲 f} := by
  have fs := ((H.sm σ hσ).1 φ φ 0 1 s s).2.2.2.1
  obtain ⟨N, e, -, sum, k⟩ := LocalHarmonicAnalysis.GlobalFlathSymplectic.good H.fl.lg P (EmbeddedFormsRange H hσ) (fun h => rtX H hσ _) (x := iS H hσ ⟨φ, s.1⟩) ⟨⟨φ, s.1⟩, rfl⟩
    ((mem_smoothedVectors_iff_isFiniteSmooth H hσ ⟨φ, s.1⟩).2 fs)
  let Q : Submodule ℂ (ur (piS H hσ)).E := ((Submodule.span ℂ {f | IsPureSmoothedVector ψ m σ 𝒲 f}).comap σ.subtype).map (iS H hσ)
  have key : ∀ a, (e a).1 (adjoint (e a).1 (iS H hσ ⟨φ, s.1⟩)) ∈ Q := fun a => by
    have gu : Good FlathDecomposition.j1 FlathDecomposition.j2 (EmbeddedFormsRange H hσ) (adjoint (e a).1 (iS H hσ ⟨φ, s.1⟩)) := k a
    have pu := FlathDecomposition.AbstractRestrictedProduct.pure_span (R := R) (𝒰 := 𝒲) P.irr h0 (lam_span H hσ hR hK P hu hc)
      (fun W hW => occ H hσ hR hK P hu h0 hc ((pure_iff hK).1 hW)) (e a)
    have le : Submodule.span ℂ {y' | ∃ W, R.Pure 𝒲 W ∧ ∀ h, Lam FlathDecomposition.j1 FlathDecomposition.j2 (W0 (ψ := ψ) H hσ) u
        (UnitaryMultiplicityRepresentation H.fl.toGen2 E' (ur (piS H hσ)) h y') = ∏ᶠ v, W v (R.ev v h)} ≤
        Q.comap (evL (adjoint (e a).1 (iS H hσ ⟨φ, s.1⟩))) := Submodule.span_le.2 (by
      rintro y' ⟨W, hW, hy'⟩
      obtain ⟨t', st', e'⟩ := (mem_image_smoothVectors_iff H hσ).1 (intertwiner_adjoint_mem_smoothedVectorSubspace H hσ y' (e a) (t := ⟨φ, s.1⟩) s)
      have pg := pureGenerated_pure H hσ hR hK P hu h0 hW hy' gu st' e'
      exact ⟨t', Submodule.subset_span pg, e'⟩)
    exact le pu
  have xq : iS H hσ ⟨φ, s.1⟩ ∈ Q := sum ▸ sum_mem fun a _ => key a
  obtain ⟨t', h, e'⟩ := xq
  have := iS_inj H hσ e'
  rw [this] at h
  exact h
end pk
end IsLocalFunctionFamily
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace IsLocalFunctionFamily
open SymplecticTransfer UnitaryLift EisensteinContinuation.N
open LocalHarmonicAnalysis (UnitaryContinuousRep ur Fl Gen2 JSp UnitaryMultiplicityRepresentation FlathSmoothTensorDecomposition OpenFixedVectors BoundedIntertwiners)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (Lam Good lam_ap multiplicityRep_apply)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct)
open UnitaryWhittaker.FlathDecomposition (Hyp piS iS W0 W0_eq EmbeddedFormsRange rtX mem_smoothedVectors_iff_isFiniteSmooth W_smul W_le sectionWhittakerValue_of_good st occ lam_span exists_pure_family_apply_one_ne_zero NN χN pure_iff exU isComp
  comp_uniq exR iS_inj pV_eq_one_of_mem_Ginf)
open ContinuousLinearMap (adjoint)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ : Submodule ℂ (AdelicOddUnitary E n → ℂ)}
variable [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] (H : Hyp ψ m) (hσ : IsCusp m σ)
section pk
variable {R : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n)} (hR : ∀ v h, R.ev v h = pV v h.1)
  (hK : ∀ v, R.Kc v 0 = OddUnitaryIntegralPoints n v) {E' : URep (ArchimedeanUnitarySubgroup E n)}
  {ip : JSp E' (ur (piS H hσ)) FlathDecomposition.j1 FlathDecomposition.j2 →ₗ⋆[ℂ] JSp E' (ur (piS H hσ)) FlathDecomposition.j1 FlathDecomposition.j2 →ₗ[ℂ] ℂ}
  (P : FlathSmoothTensorDecomposition H.fl.toGen2 (ur (piS H hσ)) E' ip) {u : E'.E} (hu : Good FlathDecomposition.j1 FlathDecomposition.j2 (EmbeddedFormsRange H hσ) u)
  (h0 : Lam FlathDecomposition.j1 FlathDecomposition.j2 (W0 (ψ := ψ) H hσ) u ≠ 0)
include hR hK P hu h0
theorem change {𝒲 : UnitaryLift.WMs E n} (hc : UnitaryLift.IsComp ψ m σ 𝒲) {WR W} (hO : ArchimedeanWhittakerOccurs ψ m σ WR) (hW : IsPureTensorOddUnitary 𝒲 W) :
    ∃ φ, SmV m σ φ ∧ Fac ψ m φ WR W := by
  obtain ⟨φ, sφ, h1, m1, e1⟩ := hO
  obtain ⟨y, hy⟩ := occ H hσ hR hK P hu h0 hc hW
  have fs := ((H.sm σ hσ).1 φ φ 0 1 sφ sφ).2.2.2.1
  obtain ⟨z, hz, e⟩ := LocalHarmonicAnalysis.GlobalFlathSymplectic.abs2 H.fl.lg P (rtX H hσ) (x := iS H hσ ⟨φ, sφ.1⟩) ⟨⟨φ, sφ.1⟩, rfl⟩
    ((mem_smoothedVectors_iff_isFiniteSmooth H hσ ⟨φ, sφ.1⟩).2 fs) (lam_l H hσ hR hK P hu h0) y ⟨h1, m1⟩ (SVp H hσ)
    (fun e' => intertwiner_adjoint_mem_smoothedVectorSubspace H hσ y e' (t := ⟨φ, sφ.1⟩) sφ)
  obtain ⟨t', st', rfl⟩ := (mem_image_smoothVectors_iff H hσ).1 hz.2
  refine ⟨t'.1, st', fun g hg h hh => ?_⟩
  have a0 := e ⟨g, hg⟩ ⟨h, hh⟩
  have a1 := W0_eq (ψ := ψ) H hσ t' (g * h)
  have a2 := W0_eq (ψ := ψ) H hσ ⟨φ, sφ.1⟩ (g * h1)
  rw [e1 g hg, ← a2, ← a1]
  refine a0.trans ?_
  rw [hy ⟨h, hh⟩]
  simp only [hR]
  rfl
theorem bdP {𝒲 : UnitaryLift.WMs E n} (hc : UnitaryLift.IsComp ψ m σ 𝒲) (hg : Generic ψ m σ) {W} (hW : IsPureTensorOddUnitary 𝒲 W) :
    ∃ C, ∀ h : AdelicOddUnitary E n, ‖∏ᶠ v, W v (pV v h)‖ ≤ C := by
  obtain ⟨WR, hO, h1⟩ := (H.sm σ hσ).2.2.2 hg
  obtain ⟨φ, s, F⟩ := change H hσ hR hK P hu h0 hc hO hW
  obtain ⟨C, hC⟩ := ((H.sm σ hσ).1 φ φ 0 1 s s).2.2.2.2.1
  refine ⟨C / ‖WR 1‖, fun h => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := H.dec h
  have e : ∀ v, pV v (a * b) = pV v b := fun v => by rw [map_mul, pV_eq_one_of_mem_Ginf ha, one_mul]
  simp only [e]
  have l := W_le (ψ := ψ) (m := m) (g := b) hC
  have := F 1 (one_mem _) b hb
  rw [one_mul] at this
  rw [le_div_iff₀ (norm_pos_iff.2 h1), mul_comm, ← norm_mul, ← this]
  exact l
theorem bdV {𝒲 : UnitaryLift.WMs E n} (hc : UnitaryLift.IsComp ψ m σ 𝒲) (hg : Generic ψ m σ) {W} (hW : IsPureTensorOddUnitary 𝒲 W) (v : V E) :
    ∃ C, ∀ g, ‖W v g‖ ≤ C := by
  classical
  obtain ⟨A, hA, hA1⟩ := exists_pure_family_apply_one_ne_zero (R := R) hK hc
  have p : R.Pure 𝒲 (Function.update A v (W v)) := ⟨fun v' => by
      by_cases e : v' = v
      · subst e; rw [Function.update_self]; exact hW.1 v'
      · rw [Function.update_of_ne e]; exact hA.1 v',
    (hA.2.and (Filter.eventually_cofinite_ne v)).mono fun v' h => by rw [Function.update_of_ne h.2]; exact h.1⟩
  obtain ⟨C, hC⟩ := bdP H hσ hR hK P hu h0 hc hg ((pure_iff hK).1 p)
  have c0 := FlathDecomposition.AbstractRestrictedProduct.C_ne hA1 v
  refine ⟨C / ‖∏ᶠ (v') (_ : v' ≠ v), A v' 1‖, fun g => ?_⟩
  have := hC (R.emb v g).1
  simp only [← hR] at this
  rw [FlathDecomposition.AbstractRestrictedProduct.pure_emb p v g, Function.update_self,
    finprod_congr (fun v' => finprod_congr fun hv => by rw [Function.update_of_ne hv] :
      ∀ v', (∏ᶠ (_ : v' ≠ v), Function.update A v (W v) v' 1) = ∏ᶠ (_ : v' ≠ v), A v' 1), norm_mul] at this
  rwa [le_div_iff₀ (norm_pos_iff.2 c0)]
end pk
end IsLocalFunctionFamily
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace IsLocalFunctionFamily
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct)
open UnitaryWhittaker.FlathDecomposition (Hyp exR exU isComp comp_uniq)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
theorem flath (H : Hyp ψ m) : UnitaryFlathTheorem ψ m := fun σ hσ hg => by
  have := m.haar
  have := H.rinv
  obtain ⟨R, hR, hK⟩ := H.rp
  obtain ⟨⟨E', hE⟩, h'⟩ := exR H hσ
  obtain ⟨ip, P⟩ := h' E' (LocalHarmonicAnalysis.GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  obtain ⟨u, hu, h0⟩ := exU H hσ P hg
  refine ⟨isComp H hσ hR hK P hu h0, fun 𝒲 hc => ⟨fun WR W hO hW => change H hσ hR hK P hu h0 hc hO hW,
    fun φ s => ?_, fun W hW => ⟨fun v => bdV H hσ hR hK P hu h0 hc hg hW v, bdP H hσ hR hK P hu h0 hc hg hW⟩,
    fun 𝒲' hc' => comp_uniq H hσ hR hK P hu h0 hc hc'⟩⟩
  obtain ⟨k, f, e, hf⟩ := exists_sum_isPureSmoothedVector_of_mem_span (decomp H hσ hR hK P hu h0 hc s)
  exact ⟨k, f, e, fun j => ⟨(hf j).1, (hf j).2⟩⟩
end IsLocalFunctionFamily
theorem tFlath : AllFlathTheorem := fun B E _ _ _ n ψ m hu hn pl sm lw =>
  IsLocalFunctionFamily.flath ⟨pl, sm, lw, B.2.2.2.1 E (UnitaryLift.OddUnitaryIndex n) _ (unitaryDatumG E n) hu, B.2.2.2.2.2 E (UnitaryLift.OddUnitaryIndex n) _ (unitaryDatumG E n) hu, hn⟩
end UnitaryWhittaker
end
end
