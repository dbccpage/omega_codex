import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.MaximalCompactSubgroups
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SmoothedCuspidalDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.PeterWeyl
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ZetaIntegralNonvanishing₂
open SymplecticTransfer
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] {P K : Subgroup H} [CompactSpace K]
  [CompactSpace (K.subgroupOf P)] [LocallyCompactSpace P] (Θ : P → ℂ)
def kq : K.subgroupOf P →* K := MonoidHom.mk' (fun q => ⟨q.1.1, q.2⟩) fun _ _ => rfl
theorem continuous_subgroupOf_inclusion : Continuous (kq : K.subgroupOf P → K) := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
def AveragedSectionIntegral (c : K → ℂ) (p : P) (k : K) : ℂ := ∫ q : K.subgroupOf P, c ((kq q)⁻¹ * k) * Θ (p * q.1) ∂normalizedHaar _ univ
theorem averagedSectionIntegral_mul_right (c : K → ℂ) (p : P) (k : K) (r : K.subgroupOf P) : AveragedSectionIntegral Θ c (p * r.1) k = AveragedSectionIntegral Θ c p (kq r * k) := by
  rw [AveragedSectionIntegral, AveragedSectionIntegral, ← integral_mul_left_eq_self (fun q => c ((kq q)⁻¹ * (kq r * k)) * Θ (p * q.1)) r]
  simp [mul_assoc]
variable {Θ}
theorem continuous_section_integrand (hΘ : Continuous Θ) {c : K → ℂ} (hc : Continuous c) :
    Continuous fun z : (P × K) × K.subgroupOf P => c ((kq z.2)⁻¹ * z.1.2) * Θ (z.1.1 * z.2.1) :=
  (hc.comp ((continuous_subgroupOf_inclusion.comp continuous_snd).inv.mul continuous_fst.snd)).mul
    (hΘ.comp (continuous_fst.fst.mul (continuous_subtype_val.comp continuous_snd)))
theorem integrable_averagedSection_integrand (hΘ : Continuous Θ) {c : K → ℂ} (hc : Continuous c) (p : P) (k : K) :
    Integrable (fun q : K.subgroupOf P => c ((kq q)⁻¹ * k) * Θ (p * q.1)) (normalizedHaar _ univ) :=
  ((continuous_section_integrand hΘ hc).comp (Continuous.prodMk_right (p, k))).integrable_of_hasCompactSupport (.of_compactSpace _)
theorem continuous_averagedSectionIntegral (hΘ : Continuous Θ) {c : K → ℂ} (hc : Continuous c) : Continuous fun z : P × K => AveragedSectionIntegral Θ c z.1 z.2 := by
  simpa [AveragedSectionIntegral] using continuous_parametric_integral_of_continuous (μ := normalizedHaar (K.subgroupOf P) univ)
    (f := fun (z : P × K) q => c ((kq q)⁻¹ * z.2) * Θ (z.1 * q.1)) (continuous_section_integrand hΘ hc) isCompact_univ
variable (hd : ∀ x : H, ∃ z : P × K, z.1.1 * z.2.1 = x)
variable (Θ) in
def AveragedSection (c : K → ℂ) (x : H) : ℂ := AveragedSectionIntegral Θ c (hd x).choose.1 (hd x).choose.2
theorem averagedSection_mul (c : K → ℂ) (p : P) (k : K) : AveragedSection Θ hd c (p.1 * k.1) = AveragedSectionIntegral Θ c p k := by
  rw [AveragedSection]
  have e := (hd (p.1 * k.1)).choose_spec
  generalize (hd (p.1 * k.1)).choose = z at e
  have m : (p⁻¹ * z.1).1 ∈ K := by
    have : (p⁻¹ * z.1).1 = (k * z.2⁻¹).1 := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rw [eq_mul_inv_iff_mul_eq, mul_assoc, e]; group
    rw [this]; exact (k * z.2⁻¹).2
  have := averagedSectionIntegral_mul_right Θ c p z.2 ⟨p⁻¹ * z.1, m⟩
  rw [mul_inv_cancel_left] at this
  rw [this]; congr 1
  refine Subtype.ext ?_
  show (p.1⁻¹ * z.1.1) * z.2.1 = k.1
  rw [mul_assoc, e]; group
theorem continuous_averagedSection (hP : IsClosed (P : Set H)) (hΘ : Continuous Θ) {c : K → ℂ} (hc : Continuous c) :
    Continuous (AveragedSection Θ hd c) := by
  let s : H × K ≃ₜ H × K :=
    { toFun := fun z => (z.1 * z.2.1, z.2), invFun := fun z => (z.1 * z.2.1⁻¹, z.2)
      left_inv := fun z => by simp, right_inv := fun z => by simp }
  have cl : IsClosedMap fun z : P × K => z.1.1 * z.2.1 :=
    (isClosedMap_fst_of_compactSpace.comp s.isClosedMap).comp
      (hP.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id).isClosedMap
  rw [(cl.isQuotientMap (by fun_prop) hd).continuous_iff]
  exact (continuous_averagedSectionIntegral hΘ hc).congr fun z => (averagedSection_mul hd c z.1 z.2).symm
theorem finU_FF (hΘ : Continuous Θ) {c : K → ℂ} (hc : Continuous c)
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (range fun p : K × K => fun k => c (p.1 * k * p.2)))) :
    AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) (AveragedSection Θ hd c) := by
  set V := Submodule.span ℂ (range fun p : K × K => fun k => c (p.1 * k * p.2))
  have cV : ∀ v ∈ V, Continuous v := fun v hv => by
    refine Submodule.span_induction (p := fun v _ => Continuous v) ?_ continuous_const (fun _ _ _ _ a b => a.add b)
      (fun r _ _ a => a.const_smul r) hv
    rintro _ ⟨p, rfl⟩; fun_prop
  let L : V →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun v => AveragedSection Θ hd v.1
      map_add' := fun v w => funext fun x => by
        simp only [AveragedSection, AveragedSectionIntegral, Submodule.coe_add, Pi.add_apply, add_mul]
        exact integral_add (integrable_averagedSection_integrand hΘ (cV _ v.2) _ _) (integrable_averagedSection_integrand hΘ (cV _ w.2) _ _)
      map_smul' := fun r v => funext fun x => by
        simp only [AveragedSection, AveragedSectionIntegral, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply] }
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range L) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨⟨_, Submodule.subset_span ⟨(1, ⟨k, hk⟩), rfl⟩⟩, funext fun x => ?_⟩
  obtain ⟨z, rfl⟩ := hd x
  show AveragedSection Θ hd _ _ = AveragedSection Θ hd c (z.1.1 * z.2.1 * k)
  rw [mul_assoc, averagedSection_mul, show z.2.1 * k = (z.2 * ⟨k, hk⟩).1 from rfl, averagedSection_mul]
  simp [AveragedSectionIntegral, mul_assoc]
theorem exists_finite_II_ne_zero (hΘ : Continuous Θ) (h1 : Θ 1 ≠ 0) : ∃ c : K → ℂ, Continuous c ∧
    FiniteDimensional ℂ (Submodule.span ℂ (range fun p : K × K => fun k => c (p.1 * k * p.2))) ∧ AveragedSectionIntegral Θ c 1 1 ≠ 0 := by
  have he : IsClosedEmbedding (kq : K.subgroupOf P → K) := continuous_subgroupOf_inclusion.isClosedEmbedding fun a b e =>
    Subtype.ext (Subtype.ext (congrArg (fun k : K => k.1) e))
  have c1 : Continuous fun q : K.subgroupOf P => Θ q.1 := hΘ.comp continuous_subtype_val
  obtain ⟨c0, h0⟩ := ContinuousMap.exists_extension he
    (⟨fun q => star (Θ q⁻¹.1), (c1.comp continuous_inv).star⟩ : C(K.subgroupOf P, ℂ))
  have h0' : ∀ q : K.subgroupOf P, c0 (kq q)⁻¹ = star (Θ q.1) := fun q => by
    have := DFunLike.congr_fun h0 q⁻¹
    simpa using this
  have ci : ∀ {f : K.subgroupOf P → ℝ}, Continuous f → Integrable f (normalizedHaar _ univ) := fun h =>
    h.integrable_of_hasCompactSupport (.of_compactSpace _)
  set δ := ∫ q : K.subgroupOf P, ‖Θ q.1‖ ^ 2 ∂normalizedHaar _ univ
  set M := ∫ q : K.subgroupOf P, ‖Θ q.1‖ ∂normalizedHaar _ univ
  have δ0 : 0 < δ := (c1.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (.of_compactSpace _)
    (fun _ => by positivity) (by simpa using h1)
  have M0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨c, cc, hc, fd⟩ := WhittakerFunctionals.peterWeylDensity_holds K c0 c0.continuous (δ / (M + 1)) (by positivity)
  refine ⟨c, cc, fd, fun z => ?_⟩
  have e : AveragedSectionIntegral Θ c0 1 1 = δ := by
    simp only [AveragedSectionIntegral, mul_one, one_mul, h0', δ, ← integral_complex_ofReal]
    congr 1; funext q; rw [RCLike.star_def, Complex.conj_mul']; push_cast; rfl
  have : ‖AveragedSectionIntegral Θ c0 1 1 - AveragedSectionIntegral Θ c 1 1‖ ≤ δ / (M + 1) * M := by
    rw [AveragedSectionIntegral, AveragedSectionIntegral, ← integral_sub (integrable_averagedSection_integrand hΘ c0.continuous _ _) (integrable_averagedSection_integrand hΘ cc _ _), ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((ci c1.norm).const_mul _) (.of_forall fun q => ?_)
    rw [← sub_mul, norm_mul, one_mul]; gcongr; exact (hc _).le
  rw [z, e, sub_zero, Complex.norm_real, Real.norm_of_nonneg δ0.le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith
end abs
open UnitaryLift Hh CuspidalAdmissibility
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG tG_jG_eq_self)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def lev (q : AdelicSiegelParabolic E n) : LA E n := tG (lQ q)
theorem lev_cont : Continuous (lev : AdelicSiegelParabolic E n → _) := Hh.continuous_toLevi₂.comp continuous_siegelLeviProjection
theorem lev_mul (p q : AdelicSiegelParabolic E n) : lev (p * q) = lev p * lev q := by
  rw [lev, lev, lev, ← CuspidalAdmissibility.toLevi_mul]; congr 1
  refine Units.ext ?_
  show (mat (p.1 * q.1)).toBlocks₁₁ = (mat p.1).toBlocks₁₁ * (mat q.1).toBlocks₁₁
  rw [Hh.mat_mul, block_eq p.2, block_eq q.2, fromBlocks_multiply]; simp
theorem lev_eq (a : LA E n) {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : lev ⟨mA a * u, P_mem a hu⟩ = a := by
  obtain ⟨B, hB⟩ := mat_mA_mul_eq_fromBlocks a hu
  have : lQ ⟨mA a * u, P_mem a hu⟩ = jG a := Units.ext (by
    show (mat (mA a * u)).toBlocks₁₁ = _
    rw [hB]; rfl)
  rw [lev, this, tG_jG_eq_self]
set_option synthInstance.maxHeartbeats 200000 in
theorem ex_sec (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) (hs : SiegelHeightProperties E n) (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (du : Bool) :
    ∃ f, Sec π du f ∧ f ≠ 0 := by
  have : CompactSpace (AdelicMaximalCompactH E n) := isCompact_iff_compactSpace.1 hK
  have : CompactSpace ((AdelicMaximalCompactH E n).subgroupOf (AdelicSiegelParabolic E n)) :=
    isCompact_iff_compactSpace.1 (isClosed_adelicSiegelParabolic.isClosedEmbedding_subtypeVal.isCompact_preimage hK)
  have : LocallyCompactSpace (AdelicSiegelParabolic E n) := locallyCompactSpace_closed_subgroup isClosed_adelicSiegelParabolic
  have : IsProbabilityMeasure (normalizedHaar ((AdelicMaximalCompactH E n).subgroupOf (AdelicSiegelParabolic E n)) univ) := haarN_univ_prob
  have : IsFiniteMeasure (normalizedHaar ((AdelicMaximalCompactH E n).subgroupOf (AdelicSiegelParabolic E n)) univ) := ⟨by simp⟩
  have hd : ∀ x : AdelicUnitaryNN E n, ∃ z : AdelicSiegelParabolic E n × AdelicMaximalCompactH E n, z.1.1 * z.2.1 = x := fun x => by
    obtain ⟨a, u, hu, k, hk, rfl⟩ := hs.2.2.1 x
    exact ⟨(⟨_, P_mem a hu⟩, ⟨k, hk⟩), rfl⟩
  obtain ⟨φ0, hφ0, ne⟩ := (Submodule.ne_bot_iff _).1 π.ne
  obtain ⟨g, hg⟩ := Function.ne_iff.1 ne
  obtain ⟨φ, hφ, φ1⟩ : ∃ φ ∈ π.1, φ 1 ≠ 0 := ⟨_, π.rinv g _ hφ0, by simpa [rt] using hg⟩
  have sc : Continuous (sg (E := E) (n := n) du) := UnitaryHeckeSmoothing.τd_cont du
  have s1 : sg (E := E) (n := n) du 1 = 1 := left_eq_mul.1 (by rw [← leviAuxMap_mul, one_mul])
  have l1 : lev (1 : AdelicSiegelParabolic E n) = 1 := left_eq_mul.1 (by rw [← lev_mul, one_mul])
  let A : LA E n → ℂ := fun a => (adL a ^ ((n : ℝ) / 2) : ℝ)
  have Ac : Continuous A := Complex.continuous_ofReal.comp (UnitaryHeckeSmoothing.continuous_absDet₂.rpow_const fun _ => .inr (by positivity))
  have Am : ∀ a b, A (a * b) = A a * A b := fun a b => by
    simp only [A, leviAbsDet_mul, Real.mul_rpow (leviAbsDet_pos a).le (leviAbsDet_pos b).le, Complex.ofReal_mul]
  let Θ : AdelicSiegelParabolic E n → ℂ := fun p => A (lev p) * φ (sg du (lev p))
  have Θc : Continuous Θ := (Ac.comp lev_cont).mul ((π.cont hφ).comp (sc.comp lev_cont))
  obtain ⟨c, cc, fd, ne⟩ := exists_finite_II_ne_zero (K := AdelicMaximalCompactH E n) Θc (by simp [Θ, A, l1, s1, φ1, Hh.leviAbsDet_one])
  refine ⟨AveragedSection Θ hd c, ⟨continuous_averagedSection hd isClosed_adelicSiegelParabolic Θc cc, finU_FF hd Θc cc fd, fun u hu x => ?_, fun x => ?_⟩, fun z => ne ?_⟩
  · obtain ⟨⟨p, k⟩, rfl⟩ := hd x
    have e : u * (p.1 * k.1) = ((⟨_, P_mem 1 hu⟩ : AdelicSiegelParabolic E n) * p).1 * k.1 := by simp [mul_assoc]
    rw [e, averagedSection_mul, averagedSection_mul]
    simp only [AveragedSectionIntegral, Θ, lev_mul, lev_eq 1 hu, one_mul]
  · obtain ⟨⟨p, k⟩, rfl⟩ := hd x
    obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
    have lc : Continuous fun q : (AdelicMaximalCompactH E n).subgroupOf (AdelicSiegelParabolic E n) => lev (p * q.1) :=
      lev_cont.comp (continuous_const.mul continuous_subtype_val)
    obtain ⟨φ', e', -⟩ := D.conv ((AdelicMaximalCompactH E n).subgroupOf (AdelicSiegelParabolic E n)) (normalizedHaar _ univ) (fun q => sg du (lev (p * q.1))) (sc.comp lc)
      (fun q => c ((kq q)⁻¹ * k) * A (lev (p * q.1))) ((cc.comp (continuous_subgroupOf_inclusion.inv.mul continuous_const)).mul (Ac.comp lc)) ⟨φ, hφ⟩
    refine ⟨φ'.1, φ'.2, fun a => ?_⟩
    have e : mA a * (p.1 * k.1) = ((⟨_, P_mem a (one_mem _)⟩ : AdelicSiegelParabolic E n) * p).1 * k.1 := by simp [mul_assoc]
    rw [e, averagedSection_mul, e']
    show _ = A a * ∫ q, _ * φ (sg du a * _) ∂_
    rw [← integral_const_mul, AveragedSectionIntegral]
    congr 1; funext q
    simp only [Θ, mul_assoc _ p, lev_mul _ (p * q.1), lev_eq a (one_mem _), Am a, leviAuxMap_mul]; ring
  · have := averagedSection_mul (Θ := Θ) hd c 1 1
    rw [← this, z]; rfl
end UnitaryWhittaker.ZetaIntegralNonvanishing₂
