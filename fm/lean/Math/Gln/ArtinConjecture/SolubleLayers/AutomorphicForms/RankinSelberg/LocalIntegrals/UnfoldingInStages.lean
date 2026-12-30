import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.QuotientMeasures
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.FixedPoints
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.ArchimedeanEmbedding
import Gln.Functoriality.SmallRank.LFunctions.Asai.GlobalIdentity
import Gln.ArtinConjecture.GaloisFields.Statements.Periods.ProductMeasureFubini
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.ThetaIntegrability
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeriodInvariance.CentralInvariance
import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.FundamentalDomainUnion
import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.OrbitRepresentatives
import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.BoundedVectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanRegularity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSeriesBound.RightTranslateDerivatives
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.HeckeAdjoint
open NumberField MeasureTheory Filter Topology Set
open scoped ComplexConjugate NNReal Pointwise
noncomputable section
namespace ArtinSoluble.X.A12.Weil
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation ArtinGaloisProofs.PeriodTestFunction ArtinGaloisProofs.MeanTestUnfolding
open Matrix.GeneralLinearGroup (scalar center_eq_range_scalar)

theorem Haar.exists_cut (W : ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} {ν} (h : Haar H ν) (cl : IsClosed (H : Set G))
    (μ : Measure G) [μ.IsHaarMeasure] : ν.IsInvInvariant ∧ ∃ β, Cut ν β ∧ LocFin (H : Set G) (μ.withDensity fun y => β y) := by
  obtain ⟨l, hl, il, rfl⟩ := h.exists_eq cl
  obtain ⟨β, c, -, one, cpt, -⟩ := W G H μ l cl ‹_› hl il
  obtain ⟨K, hK, n⟩ := exists_compact_mem_nhds (1 : G)
  have o : IsOpen ((H : Set G) * interior K) := isOpen_interior.mul_left
  have sat : ∀ k ∈ H, ∀ x ∈ (H : Set G) * interior K, k * x ∈ (H : Set G) * interior K := by
    rintro k hk _ ⟨a, ha, b, hb, rfl⟩; exact ⟨k * a, H.mul_mem hk ha, b, hb, mul_assoc ..⟩
  refine ⟨⟨?_⟩, fun y => (β y).toNNReal, ⟨by fun_prop, fun y => (lintegral_map (by fun_prop) measurable_subtype_coe).trans (one y)⟩, _, o,
    ⟨_, mul_mem_mul H.one_mem (mem_interior_iff_mem_nhds.2 n)⟩, fun k hk x => ⟨fun h => by simpa using sat _ (H.inv_mem hk) _ h, sat k hk x⟩, ?_⟩
  · refine Eq.trans ?_ (congrArg (Measure.map Subtype.val) (Measure.map_inv_eq_self l))
    rw [Measure.inv, Measure.map_map measurable_inv measurable_subtype_coe, Measure.map_map measurable_subtype_coe measurable_inv]; rfl
  · refine lt_of_le_of_lt ?_ (c.continuousOn.integrableOn_compact (μ := μ) (cpt K hK)).lintegral_lt_top
    rw [withDensity_apply _ o.measurableSet, ← lintegral_indicator isClosed_closure.measurableSet]
    refine (setLIntegral_mono' o.measurableSet ?_).trans (setLIntegral_le_lintegral _ _)
    rintro y ⟨a, ha, b, hb, e⟩
    by_cases z : β y = 0
    · simp [z]
    · rw [indicator_of_mem]; exacts [le_rfl, subset_closure ⟨z, ⟨a, ha⟩, b, interior_subset hb, e.symm⟩]

theorem mem_sup_center {R : Type} [CommRing R] (c : R →+* R) (cc : ∀ a, c (c a) = a) {n : ℕ} (x : GL (Fin (2 * n + 1)) R) :
    x ∈ (Matrix.GeneralLinearGroup.map c).eqLocus (MonoidHom.id _) ⊔ Subgroup.center _ ↔
      x⁻¹ * Matrix.GeneralLinearGroup.map c x ∈ Subgroup.center (GL (Fin (2 * n + 1)) R) := by
  rw [Subgroup.mem_sup_of_normal_right, center_eq_range_scalar]
  constructor
  · rintro ⟨a, ha : _ = a, _, ⟨z, rfl⟩, rfl⟩
    exact ⟨z⁻¹ * Units.map c z, by simp only [map_mul, ha, Matrix.GeneralLinearGroup.map_scalar, map_inv]; group⟩
  · rintro ⟨z, hz⟩
    have e : Matrix.GeneralLinearGroup.map c x = x * scalar _ z := by rw [hz, mul_inv_cancel_left]
    have zz : Units.map (c : R →* R) z = z⁻¹ := by
      have : Matrix.GeneralLinearGroup.map c (Matrix.GeneralLinearGroup.map c x) = x := Units.ext (Matrix.ext fun _ _ => cc _)
      rw [e, map_mul, e, Matrix.GeneralLinearGroup.map_scalar, mul_assoc, mul_eq_left] at this
      exact eq_inv_of_mul_eq_one_right (Units.ext (by simpa using congrArg (fun y : GL (Fin (2 * n + 1)) R => y.val 0 0) this))
    have d : Units.map (c : R →* R) x.det = x.det * z ^ (2 * n + 1) := by
      rw [← Matrix.GeneralLinearGroup.map_det, e, map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    obtain ⟨w, hw⟩ : ∃ w, Units.map (c : R →* R) w = w * z := ⟨x.det * z ^ n, by rw [map_mul, map_pow, d, zz]; group⟩
    refine ⟨x * (scalar _ w)⁻¹, ?_, _, ⟨w, rfl⟩, inv_mul_cancel_right ..⟩
    change Matrix.GeneralLinearGroup.map c _ = x * _
    simp only [map_mul, map_inv, e, Matrix.GeneralLinearGroup.map_scalar, hw]; group

variable {k : Fld} [NumberField k] [IsCMField k] {N n : ℕ} {g : GlobalChoices k}
local instance instLocallyCompactSpaceGSubtypeQbMemFld : LocallyCompactSpace (RamanujanSelberg.G k N) := ArtinGaloisProofs.a12_unimod.lcG
local instance instSecondCountableTopologyGSubtypeQbMemFld : SecondCountableTopology (RamanujanSelberg.G k N) := ArtinGaloisProofs.a12_unimod.scG
local instance instT2SpaceGSubtypeQbMemFld : T2Space (RamanujanSelberg.G k N) := (RamanujanSelberg.AdelicModelIsomorphism.e (K := k) (n := N)).toHomeomorph.isEmbedding.t2Space

theorem continuous_bar (g : GlobalChoices k) : Continuous (g.bar : RamanujanSelberg.G k N → _) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_map g.hc.1, Units.continuous_coe_inv.matrix_map g.hc.1⟩

theorem isClosed_HF (C : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) : IsClosed (FixedTimesCentreSubgroup g (2 * n + 1) : Set (RamanujanSelberg.G k (2 * n + 1))) := by
  have c := continuous_inv.mul (continuous_bar (N := 2 * n + 1) g)
  have e : (FixedTimesCentreSubgroup g (2 * n + 1) : Set (RamanujanSelberg.G k (2 * n + 1))) = ⋂ y, {x | y * (x⁻¹ * g.bar x) = x⁻¹ * g.bar x * y} := Set.ext fun x => by
    rw [mem_iInter]; exact (mem_sup_center g.c.toRingHom (C k g.c g.hc).1 x).trans Subgroup.mem_center_iff
  rw [e]; exact isClosed_iInter fun y => isClosed_eq (continuous_const.mul c) (c.mul continuous_const)

theorem mem_center {x : RamanujanSelberg.G k N} : x ∈ Subgroup.center (RamanujanSelberg.G k N) ↔ ∃ z, RamanujanSelberg.blockScalarDiagonal N z = x := by
  have e {R : Type} [CommRing R] (z : Rˣ) : RamanujanSelberg.blockScalarDiagonal N z = scalar (Fin N) z := Units.ext (by simp [RamanujanSelberg.blockScalarDiagonal])
  simp only [center_eq_range_scalar, e, MonoidHom.mem_range]

def Lam (g : GlobalChoices k) (N : ℕ) : Subgroup (RamanujanSelberg.G k N) := (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ .center _

theorem le_Lam : (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ RationalScalarSubgroup N ≤ Lam g N :=
  have h : RationalScalarSubgroup N ≤ Subgroup.center (RamanujanSelberg.G k N) := by
    rw [RationalScalarSubgroup, Subgroup.closure_le]; rintro _ ⟨_, e⟩; exact mem_center.2 ⟨_, e.symm⟩
  sup_le_sup_left h _

theorem countable_of_le {Γ} (h : Γ ≤ RationalGeneralLinear k N) : Countable Γ := (Subgroup.inclusion_injective h).countable

theorem sat_slab_of_le {Γ : Subgroup (RamanujanSelberg.G k N)} (h : Γ ≤ RationalGeneralLinear k N) : Weil.Sat (Γ : Set (RamanujanSelberg.G k N)) determinantSlab₂ := fun γ hγ x => by
  simp only [determinantSlab₂, mem_setOf_eq, absDet_rational_mul k N γ (h hγ)]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_stages (U : Unimod) (W : ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut) (C : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) {d : UnfoldingMeasureData g (2 * n + 1)} (hd : d.IsAdmissibleMeasureData) :
    ∃ ν : Measure (RamanujanSelberg.G k (2 * n + 1)), IsHaarOnFixedTimesCentre g ν ∧ ∃ c : ℝ, ∀ (β : RamanujanSelberg.G k (2 * n + 1) → ℝ≥0) (f : RamanujanSelberg.G k (2 * n + 1) → ℂ), Measurable β →
      Continuous f → (∀ l ∈ Lam g _, ∀ x, f (l * x) = f x) → IntegrableOn f (d.DK ∩ determinantSlab₂) (g.Z _).μ →
      (∀ y, globalPeriod d (fun x => f (x * y)) ≠ 0 → ∫⁻ h, β (h * y) ∂ν = 1) →
      ∫ x in d.DK ∩ determinantSlab₂, f x ∂(g.Z _).μ = c • ∫ y, β y • globalPeriod d (fun x => f (x * y)) ∂(g.Z _).μ := by
  have := (g.Z (2 * n + 1)).h
  have := (U k _ (g.Z (2 * n + 1))).1
  have vol : (d.μF (d.DF ∩ determinantSlab₂)).toReal ≠ 0 := by
    obtain ⟨E⟩ := CyclicBaseChange.embAll (maximalRealSubfield k) k (Algebra.IsQuadraticExtension.finrank_eq_two _ _)
    have ex (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (E : CMBaseChange.Emb K L) (m : ℕ) :
        ∃ (μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin (m + 1)))) (D : Set _), μ.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin (m + 1))) D μ ∧ μ.real D ≠ 0 := by
      obtain ⟨μ, h⟩ : ∃ μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin (m + 1))), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
      obtain ⟨D, fd⟩ := (CMBaseChange.intZ_of_cmp_of_conj CMBaseChange.cmp CMBaseChange.conj K L E (m + 1) μ h).1 (m + 1)
      have fd : SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin (m + 1))) D μ := RankinSelbergTheory.AdelicCharacters.Γtop (K := K) (n := m + 1) ▸ fd
      exact ⟨μ, D, h, fd, ENNReal.toReal_ne_zero.2 ⟨IsFundamentalDomain.measure_ne_zero (NeZero.ne μ) fd, (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K _ μ D h fd).1.ne⟩⟩
    obtain ⟨μ, D, _, fd, ne⟩ := ex _ _ E (2 * n)
    obtain ⟨c, c0, e⟩ := ArtinSoluble.X.A12.Per.ConjugationFixedPoints.slabPeriod_eq_const_mul_integral g E hd μ fd
    have e := e (fun _ => 1) (fun _ _ => rfl) fun _ _ => rfl
    simp only [globalPeriod, setIntegral_const, Complex.real_smul, mul_one, ← Complex.ofReal_mul, Complex.ofReal_inj] at e
    exact e.trans_ne (mul_ne_zero c0.ne' ne)
  rw [ENNReal.toReal_ne_zero] at vol
  have := isFiniteMeasure_restrict.2 vol.2
  obtain ⟨h1, h2, h3, h4, fF, fK⟩ := hd
  have hF : Haar (ConjugationFixedSubgroup g _) d.μF := ⟨h1, h2, h3, h4⟩
  obtain ⟨-, _, c, -⟩ := hF.exists_cut W (isClosed_eq (continuous_bar g) continuous_id) (g.Z _).μ
  obtain ⟨ν, hν⟩ := hF.sup_center c (isClosed_HF C g)
  obtain ⟨_, β₀, c₀, lf⟩ := hν.exists_cut W (isClosed_HF C g) (g.Z _).μ
  have := hν.2.1
  have back (y : RamanujanSelberg.G k (2 * n + 1)) : ∃ z ∈ Subgroup.center _, z ∈ ConjugationFixedSubgroup g _ ∧ ∀ x, x * (y * z) ∈ determinantSlab₂ ↔ x ∈ determinantSlab₂ := by
    obtain ⟨z, hz, e⟩ := exists_z (N := 2 * n + 1) C g (Nat.succ_pos _) _ (inv_pos.2 (ab_pos y))
    exact ⟨_, mem_center.2 ⟨z, rfl⟩, dia_mem_GF_of_fixed g z hz, fun x => by simp only [determinantSlab₂, mem_setOf_eq, ab_mul, e, mul_inv_cancel₀ (ab_pos y).ne', mul_one]⟩
  refine ⟨ν, hν, stages (Λ := SetLike.coe (Lam g (2 * n + 1))) (H := FixedTimesCentreSubgroup g (2 * n + 1)) (g.Z _).μ ν ((g.Z _).μ.restrict (d.DK ∩ determinantSlab₂)) (d.μF.restrict (d.DF ∩ determinantSlab₂)) hν.2.2.1
    (fun h hh => (hν.2.2.2 h hh).2) (show Lam g (2 * n + 1) ≤ FixedTimesCentreSubgroup g _ from sup_le_sup_right inf_le_right _) (fun y => ?_) (mt Measure.restrict_eq_zero.1 vol.1)
    (ae_restrict_of_ae (Eventually.mono (p := (· ∈ ConjugationFixedSubgroup g _)) h3 fun _ => Subgroup.mem_sup_left)) (fun y hy => ?_) c₀ lf⟩
  · obtain ⟨z, hz, -, e⟩ := back y
    have le : (RationalGeneralLinear k (2 * n + 1) ⊓ ConjugationFixedSubgroup g _) ⊔ RationalScalarSubgroup _ ≤ RationalGeneralLinear k _ := sup_le inf_le_left rationalCentre_le_rationalPoints
    have := countable_of_le le
    exact rInv_restrict_slab fK le_Lam (fun _ _ => map_mul_left_eq_self _ _) ArtinGaloisProofs.PeterssonAdjoint.measurableSet_slab₄ (sat_slab_of_le le) (Subgroup.mem_sup_right hz)
      (fun x => (Subgroup.mem_center_iff.1 hz x).symm) (map_mul_right_eq_self _ _) e
  · obtain ⟨a, ha, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hy
    obtain ⟨z, hz, zF, e⟩ := back a
    have hz := mul_mem (inv_mem hw) hz
    have := countable_of_le (inf_le_left (a := RationalGeneralLinear k (2 * n + 1)) (b := ConjugationFixedSubgroup g _))
    have q : a * w * (w⁻¹ * z) = a * z := by rw [mul_assoc, mul_inv_cancel_left]
    exact rInv_restrict_slab fF (fun _ h => Subgroup.mem_sup_left h) (fun γ hγ => (h4 γ hγ.2).1) ArtinGaloisProofs.PeterssonAdjoint.measurableSet_slab₄ (sat_slab_of_le inf_le_left)
      (Subgroup.mem_sup_right hz) (fun x => (Subgroup.mem_center_iff.1 hz x).symm) (by rw [q]; exact (h4 _ (mul_mem ha zF)).2) (by rwa [q])

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem integrableOn_of_theta {d : UnfoldingMeasureData g N} (hd : d.IsAdmissibleMeasureData) (cc : ∀ a, g.c (g.c a) = a) {Φ f : RamanujanSelberg.G k N → ℂ} (cf : Continuous f)
    (inv : ∀ l ∈ Lam g N, ∀ x, f (l * x) = f x) {B : ℝ≥0} (bd : ∀ x, ‖f x‖ₑ ≤ ‖Φ (g.act 1 x)‖ₑ * B)
    (hZ : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s)
    (fin : ∫⁻ x in (g.Z N).D ∩ determinantSlab₂, ∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 x)‖ₑ ∂(g.Z N).μ < ⊤) : IntegrableOn f (d.DK ∩ determinantSlab₂) (g.Z N).μ := by
  have := (g.Z N).h
  have le : (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g _) ⊔ RationalScalarSubgroup _ ≤ RationalGeneralLinear k _ := sup_le inf_le_left rationalCentre_le_rationalPoints
  have := countable_of_le le
  have ms : MeasurableSet (determinantSlab₂ : Set (RamanujanSelberg.G k N)) := ArtinGaloisProofs.PeterssonAdjoint.measurableSet_slab₄
  obtain ⟨R, sub, dec, e, he⟩ := exists_orbit_representative k g N
  have : Countable R := Set.Countable.mono sub (countable_of_le (le_refl (RationalGeneralLinear k N)))
  have fd := fd_union (g.Z N).μ _ _ le R sub dec _ (g.Z N).fd
  refine ⟨cf.aestronglyMeasurable, lt_of_le_of_lt ?_ (ENNReal.mul_lt_top fin (ENNReal.coe_lt_top (r := B)))⟩
  rw [inter_comm, ← setLIntegral_indicator ms, hd.2.2.2.2.2.setLIntegral_eq fd _ fun γ x => by
    change indicator _ _ (γ.1 * x) = _
    classical exact if_congr (sat_slab_of_le le γ γ.2 x) (congrArg enorm (inv _ (le_Lam γ.2) x)) rfl]
  have one (ρ : R) : ∫⁻ x in ρ.1 • (g.Z N).D, determinantSlab₂.indicator (‖f ·‖ₑ) x ∂(g.Z N).μ = ∫⁻ x in (g.Z N).D ∩ determinantSlab₂, ‖f (ρ.1 * x)‖ₑ ∂(g.Z N).μ := by
    rw [inter_comm, ← setLIntegral_indicator ms]
    refine ((measurePreserving_mul_left _ ρ.1).setLIntegral_comp_emb (measurableEmbedding_mulLeft _) _ _).symm.trans (lintegral_congr fun x => ?_)
    classical exact if_congr (sat_slab_of_le le_rfl _ (sub ρ.2) x) rfl rfl
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [tsum_congr one, ← lintegral_tsum (f := fun (ρ : R) x => ‖f (ρ.1 * x)‖ₑ) fun ρ => (cf.comp (continuous_const_mul _)).enorm.aemeasurable,
    ← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← e.tsum_eq, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun s => ?_
  obtain ⟨z, hz, q⟩ := he s
  rw [q, act_scalar_mul, act_act_one, hZ _ z (inS_act_one g cc _) hz]; exact bd _

theorem W2_of (H : ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.Hyps) (I : ArtinGalois.AutomorphicHeckeAnalysis.ThetaSlabIntegrability.PhiInt) : ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.W2 := by
  intro U W _ _ SC C k _ _ k' L K _ _ hS T gc bf g n O hn
  obtain ⟨κ₁, h₁⟩ := I H k k' L K hS T gc bf g n O hn
  obtain ⟨κ₂, h₂⟩ := SC k k' L K hS T gc bf g n O hn
  obtain ⟨κ₃, h₃⟩ := ArtinGalois.AutomorphicHeckeAnalysis.Th.xArchReg_holds C k g (2 * n + 1)
  refine ⟨κ₁ + κ₂ + κ₃, fun κ hκ Tw hN S _ d hd => ?_⟩
  obtain ⟨ν, hν, c, hc⟩ := exists_stages U W C hd
  refine ⟨ν, hν, c, ?_⟩
  rintro β ⟨β0, mβ, -, cut⟩ i τ φ ⟨f, ⟨cu, mem⟩, sp⟩ -
  have cc := (C k g.c g.hc).1
  have off : IsSupportedOffS T Tw n gc 0 := fun p hp => (Finset.notMem_empty p hp).elim
  obtain ⟨⟨ω, hω, cen⟩, hZ⟩ := h₂ κ (by omega) Tw hN S i
  have one : g.InAdelicSymmetricSpace (1 : RamanujanSelberg.G k (2 * n + 1)) := by simp only [GlobalChoices.InAdelicSymmetricSpace, GlobalChoices.bar, map_one, one_mul]
  obtain ⟨_, ar⟩ := h₃ κ (by omega) _ _ S.arch []
  obtain ⟨cφ, iφ, B, hB⟩ := rational_invariant_and_bounded_of_mem_space f φ sp
  let F (x) := S.Φ i 0 (g.act 1 x) * conj (φ x)
  have cF : Continuous F := ((ar 1 one).1.mul (ArtinGaloisProofs.ThetaCentralInvariance.fin_cont C S i 1 one)).mul (Complex.continuous_conj.comp cφ)
  have fix {h} (hh : h ∈ ConjugationFixedSubgroup g (2 * n + 1)) (y) : g.act 1 (h * y) = g.act 1 y := by
    rw [← act_act_one, show g.act 1 h = 1 by rw [GlobalChoices.act, show g.bar h = h from hh, mul_one, inv_mul_cancel]]
  have iF : ∀ l ∈ Lam g _, ∀ x, F (l * x) = F x := fun l hl x => by
    obtain ⟨_, ⟨⟨γ, rfl⟩, ha⟩, _, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hl
    obtain ⟨z, rfl⟩ := mem_center.1 hz
    obtain ⟨y, hy⟩ := Function.ne_iff.1 cu.ne
    have e : ArtinGaloisProofs.F8B_cen.cc f y z = ω z := mul_right_cancel₀ hy ((ArtinGaloisProofs.F8B_cen.cc_spec cu hy z y).symm.trans (hω _ τ.2.1 _ mem z y))
    simp only [F, mul_assoc, fix ha, iφ]
    rw [(ArtinGaloisProofs.F8B_cen.good_of_mem cu mem.1.2.2.1 hy sp).cen z x, adelicScalar_comm_centre, ← act_act_one, cen 0 _ z off (inS_act_one g cc x), ← e, map_mul,
      mul_mul_mul_comm, Complex.mul_conj', ArtinGaloisProofs.CuspFormCentralCharacter.cc_norm cu hy, Complex.ofReal_one, one_pow, one_mul]
  have per (y) : globalPeriod d (fun x => F (x * y)) = PeriodIntegrand S d i φ y := by
    rw [PeriodIntegrand, globalPeriod, globalPeriod, ← integral_conj, ← integral_const_mul]
    exact integral_congr_ae (ae_restrict_of_ae (Eventually.mono (p := (· ∈ ConjugationFixedSubgroup g _)) hd.2.2.1 fun x hx => by simp only [F, fix hx]; rfl))
  refine (hc (fun y => (β y).toNNReal) F mβ.real_toNNReal cF iF (integrableOn_of_theta hd cc cF iF (B := B.toNNReal) (fun x => ?_)
    (fun s z => hZ 0 s z off) (h₁ κ (by omega) Tw hN S i)) fun y ne => ?_).trans ?_
  · rw [enorm_mul, RCLike.enorm_conj, ← ofReal_norm (φ x)]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hB x))
  · rw [per] at ne
    have e := cut i y (left_ne_zero_of_mul ne)
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one e) (.of_forall fun _ => β0 _)).symm.trans (by rw [e, ENNReal.ofReal_one])
  · simp only [per, NNReal.smul_def, Real.coe_toNNReal _ (β0 _), Complex.real_smul]

end ArtinSoluble.X.A12.Weil
