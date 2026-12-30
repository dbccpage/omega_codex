import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalHypotheses
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticModels.CompactOpenIndices
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticModels.MirabolicDescent
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.CoverTopology
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.Topology
import Gln.Functoriality.SmallRank.Assembly.SymplecticTransfer.ReducedHypotheses02
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Main
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.SymplecticFiniteVolume
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.GeneralLinear
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.AbstractFlath
import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.Main
import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.IntegrableIdempotents
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.HarmonicAnalysis.HarishChandraXi.HaarMeasures
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FourierExpansion.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.WhittakerFunctional
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.Main
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.InducedSubquotients
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.Main
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ) (𝔣 : Fam n v)
def SunGenericFourierJacobiUniqueness : Prop := ∀ 𝒲, IsWhittakerModel₂ ψ 𝒲 → ∀ z₀ : 𝔣.Z, ∃ S : Set ℝ, S.Countable ∧ ∀ s : ℝ, s ∉ S →
  ∀ T : Fin 2 → (𝒲 →ₗ[ℂ] SchwartzBruhatSpace n v →ₗ[ℂ] SectionSpace M 𝔣 false (fun i => z₀ i + s) →ₗ[ℂ] ℂ),
    (∀ j (x : M.G) W W' Φ f f', W'.1 = rt (M.pr x) W.1 → f'.1 = rt x f.1 →
      T j W' (M.ω x Φ) f' = T j W Φ f) → ∃ c : Fin 2 → ℂ, c ≠ 0 ∧ ∑ j, c j • T j = 0
end LocalHarmonicAnalysis
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FourierJacobiUniqueness
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle} (M : Mp n v ψ)
  {𝔣 : Fam n v}
def PS : Subgroup M.G where
  carrier := {x | ∃ a b, M.pr x = mS a * nS b}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := by
    rintro x y ⟨a, b, e⟩ ⟨a', b', e'⟩
    exact ⟨_, by rw [map_mul, e, e']; exact (P_mul a a' b b').imp fun _ h => h⟩
  inv_mem' := by rintro x ⟨a, b, e⟩; exact ⟨_, by rw [map_inv, e]; exact P_inv a b⟩
theorem eq_of_mS_mul_nS_eq {a a' : GL (Fin n) (Fv F v)} {b b'} (e : mS a * nS b = mS a' * nS b') : a = a' := by
  have := congrArg (fun g : Sp n (Fv F v) => g.val.toBlocks₁₁) e
  simp only [siegelLevi_mul_siegelUnipotent_val, toBlocks_fromBlocks₁₁] at this
  exact Units.ext this
variable {M}
theorem siegelLeviComponent_eq_of_projection (x : PS M) {a b} (e : M.pr x = mS a * nS b) : x.2.choose = a := eq_of_mS_mul_nS_eq (x.2.choose_spec.choose_spec.symm.trans e)
def al : PS M →* GL (Fin n) (Fv F v) := MonoidHom.mk' (fun x => x.2.choose) fun x y => by
  obtain ⟨c, e⟩ := P_mul x.2.choose y.2.choose x.2.choose_spec.choose y.2.choose_spec.choose
  exact siegelLeviComponent_eq_of_projection _ (by rw [← e, ← x.2.choose_spec.choose_spec, ← y.2.choose_spec.choose_spec, Subgroup.coe_mul, map_mul])
theorem siegelLeviComponent_spec (x : PS M) : ∃ b, x.1 = M.mt (al x) * M.nt b ∨ x.1 = M.zz * (M.mt (al x) * M.nt b) :=
  x.2.choose_spec.imp fun b e => M.eq_or_eq_central_mul_of_proj_eq (by rw [map_mul, M.proj_auxMap_eq, M.proj_unipotentLift]; exact e)
def mn (a : GL (Fin n) (Fv F v)) (b : Sym n (Fv F v)) : PS M := ⟨M.mt a * M.nt b, a, b, by simp [M.proj_auxMap_eq, M.proj_unipotentLift]⟩
def centralParabolicElement : PS M := ⟨M.zz, 1, 0, by simp [M.metaplectic_pr_zz_eq_one]⟩
def mP (a : GL (Fin n) (Fv F v)) : PS M := ⟨M.mt a, a, 0, by simp [M.proj_auxMap_eq]⟩
def nP (b : Sym n (Fv F v)) : PS M := ⟨M.nt b, 1, b, by simp [M.proj_unipotentLift]⟩
theorem al_apply_mn (a b) : al (mn (M := M) a b) = a := siegelLeviComponent_eq_of_projection _ (b := b) (by simp [mn, M.proj_auxMap_eq, M.proj_unipotentLift])
theorem al_apply_zP : al (centralParabolicElement (M := M)) = 1 := siegelLeviComponent_eq_of_projection _ (b := 0) (by simp [centralParabolicElement, M.metaplectic_pr_zz_eq_one])
theorem al_apply_mP (a) : al (mP (M := M) a) = a := siegelLeviComponent_eq_of_projection _ (b := 0) (by simp [mP, M.proj_auxMap_eq])
theorem al_apply_nP (b) : al (nP (M := M) b) = 1 := siegelLeviComponent_eq_of_projection _ (b := b) (by simp [nP, M.proj_unipotentLift])
theorem ω_zero (x : PS M) (Φ : SchwartzBruhatSpace n v) : (M.ω x Φ).1 0 = (M.ω x (oS n v)).1 0 * Φ.1 0 := by
  obtain ⟨b, e | e⟩ := siegelLeviComponent_spec x <;> rw [e] <;> simp [ω_mul M M.zz, M.weilRep_central_eq_neg, weilRepresentation_levi_unipotent_apply, oS_apply_zero, -map_mul]
def parabolicWeilCharacter : PS M →* ℂ where
  toFun x := (M.ω x (oS n v)).1 0
  map_one' := by simp [oS_apply_zero]
  map_mul' x y := by rw [Subgroup.coe_mul, ω_mul, ω_zero]
def nd (s : ℂ) : GL (Fin n) (Fv F v) →* ℂ where
  toFun a := ((‖a.val.det‖ : ℝ) : ℂ) ^ s
  map_one' := by simp
  map_mul' := cpow_det_mul s
theorem normDetPow_add₂ (s t : ℂ) (a : GL (Fin n) (Fv F v)) : nd (s + t) a = nd s a * nd t a := Complex.cpow_add _ _ (ofReal_norm_det_ne_zero a)
theorem normDetPow_zero₂ (a : GL (Fin n) (Fv F v)) : nd 0 a = 1 := Complex.cpow_zero _
theorem nd_ne_zero (s : ℂ) (a : GL (Fin n) (Fv F v)) : nd s a ≠ 0 := ((Group.isUnit a).map (nd s)).ne_zero
theorem normDetPow_eq_one_of_mem_integralGL (s : ℂ) {a : GL (Fin n) (Fv F v)} (h : a ∈ IntegralGLSubgroup v (Fin n)) : nd s a = 1 := by
  show ((‖a.val.det‖ : ℝ) : ℂ) ^ s = 1
  simp [norm_det_integralGLSubgroup h]
theorem cP_apply_mn (a b) : parabolicWeilCharacter (mn (M := M) a b) = (M.γψ a.val.det)⁻¹ * nd (1 / 2) a := by
  show (M.ω (M.mt a * M.nt b) _).1 0 = _
  simp [weilRepresentation_levi_unipotent_apply, oS_apply_zero, -map_mul, nd]
theorem cP_apply_zP : parabolicWeilCharacter (centralParabolicElement (M := M)) = -1 := by
  show (M.ω M.zz _).1 0 = _
  simp [M.weilRep_central_eq_neg, oS_apply_zero]
theorem parabolicWeilCharacter_ne_zero (x : PS M) : parabolicWeilCharacter x ≠ 0 := ((Group.isUnit x).map parabolicWeilCharacter).ne_zero
theorem nd_smul_mem_Pi {z z' : 𝔣.Z} {s : ℂ} (hz : ∀ i, z' i = z i + s) {ξ} (h : ξ ∈ 𝔣.InducedFamilySpace z) :
    (fun g => nd s g • ξ g) ∈ 𝔣.InducedFamilySpace z' :=
  smul_mem_Pi (w := fun _ => s) h (smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, fun j hj => funext fun g => by
    simp [rt, normDetPow_eq_one_of_mem_integralGL s hj]⟩) (fun l p g hp => by
    rw [map_mul]; congr 1
    show ((‖p.val.det‖ : ℝ) : ℂ) ^ s = _
    rw [hp.det, norm_prod]
    induction (Finset.univ : Finset (Fin 𝔣.β.r)) using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)]) (funext hz)
variable (M) in
def SiegelInducingRepresentation (z : 𝔣.Z) (s : ℂ) : Representation ℂ (PS M) (𝔣.InducedFamilySpace z) where
  toFun x := ((parabolicWeilCharacter x)⁻¹ * nd (n / 2 + 1 + s) (al x)) • (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep (al x)
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, smul_mul_smul_comm, mul_inv]; congr 1; ring
variable (M) in
def ιP (z : 𝔣.Z) (s : ℂ) : SectionSpace M 𝔣 false (fun i => z i + s) →ₗ[ℂ] M.G → 𝔣.InducedFamilySpace z where
  toFun f x := ⟨fun g => nd (-s) g • f.1 x g, nd_smul_mem_Pi (by simp) ((mem_sectionSpace.1 f.2).1 x)⟩
  map_add' _ _ := funext fun _ => Subtype.ext (funext fun _ => smul_add _ _ _)
  map_smul' c f := funext fun x => Subtype.ext (funext fun g => smul_comm (nd (-s) g) c (f.1 x g))
theorem ιP_val {z : 𝔣.Z} {s : ℂ} (f x g) : (ιP M z s f x).1 g = nd (-s) g • f.1 x g := by simp [ιP]
theorem EP_val_apply {z : 𝔣.Z} {s : ℂ} (p y g) :
    (SiegelInducingRepresentation M z s p y).1 g = ((parabolicWeilCharacter p)⁻¹ * nd (n / 2 + 1 + s) (al p)) • y.1 (g * al p) := rfl
theorem rightInvariant_sectionSpace (z : 𝔣.Z) : IsRightInvariantSpace (SectionSpace M 𝔣 false z) := fun x f hf => mem_sectionSpace.2 (vSec_rt_of_vSec M (mem_sectionSpace.1 hf) x)
theorem cP_mn_identity (a b) : (parabolicWeilCharacter (mn (M := M) a b))⁻¹ * nd (n / 2 + 1) a =
    M.γψ a.val.det * ((‖a.val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) + 1) / 2) := by
  rw [cP_apply_mn, show (n : ℂ) / 2 + 1 = 1 / 2 + (n + 1) / 2 by ring, normDetPow_add₂, mul_inv, inv_inv, mul_assoc,
    inv_mul_cancel_left₀ (nd_ne_zero _ _)]; rfl
theorem vectorSection_siegel_equivariant {z f} (h : IsInducedSection M 𝔣 false z f) (p : PS M) (x) :
    f (p * x) = ((parabolicWeilCharacter p)⁻¹ * nd (n / 2 + 1) (al p)) • rt (al p) (f x) := by
  obtain ⟨b, e | e⟩ := siegelLeviComponent_spec p
  · rw [e, h.2.2.1, ← cP_mn_identity (al p) b, show mn (al p) b = p from Subtype.ext e.symm]; rfl
  · rw [e, mul_assoc, h.2.1, h.2.2.1, ← cP_mn_identity (al p) b, show parabolicWeilCharacter p = parabolicWeilCharacter (centralParabolicElement * mn (al p) b) from congrArg _ (Subtype.ext e),
      map_mul, cP_apply_zP]
    simp [tw]
variable [TopologicalSpace M.G] [IsTopologicalGroup M.G] [T2Space M.G] (T : G4.Tp M)
include T
theorem eventually_nhds_one_metaplecticProjection {p : Sp n (Fv F v) → Prop} (h : ∀ᶠ g in 𝓝 1, p g) : ∀ᶠ x in 𝓝 1, p (M.pr x) :=
  (T.2.tendsto' 1 1 (map_one _)).eventually h
theorem eventually_weilRepresentation_fixes (Φ : SchwartzBruhatSpace n v) : ∀ᶠ x in 𝓝 1, M.ω x Φ = Φ := by rw [T.nhds, eventually_map]; exact ev_ω M Φ
theorem co_K : IsCompactOpenSubgroup₂ ((Kv n v).comap M.pr) := ⟨isOpen_Kv.preimage T.2, T.cpt isCompact_integralSp⟩
theorem isCompactInduction_EP (z : 𝔣.Z) (s : ℂ) : IsCompactInduction (SiegelInducingRepresentation M z s) (rightInvariant_sectionSpace fun i => z i + s).rep (ιP M z s) where
  sml := fun _ h => T.basis h
  smE y := by
    obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL ((Fam.smooth_of_mem_inducedFamilySpace y.2).mem_nhds (rightTranslate_one₃ y.1))
    filter_upwards [eventually_weilRepresentation_fixes T (oS n v), eventually_nhds_one_metaplecticProjection T ((Kvc_open m).mem_nhds (one_mem _))] with x a b h
    have k : al ⟨x, h⟩ ∈ PrincipalCongruenceSubgroupGL v _ m := levi_c (h.choose_spec.choose_spec ▸ b)
    refine Subtype.ext (funext fun g => ?_)
    rw [EP_val_apply, show parabolicWeilCharacter ⟨x, h⟩ = 1 by show (M.ω x _).1 0 = 1; rw [a, oS_apply_zero], normDetPow_eq_one_of_mem_integralGL _ (principalCongruenceSubgroupGL_le₄ _ k)]
    simpa using congrFun (hm _ k) g
  inj f g e := Subtype.ext (funext fun x => funext fun a =>
    smul_right_injective _ (nd_ne_zero (-s) a) (by
      simpa only [ιP_val] using congrFun (congrArg Subtype.val (congrFun e x)) a))
  eqv g f x := Subtype.ext (funext fun a => by rw [ιP_val, ιP_val]; rfl)
  sm f := Eventually.mono ((T.smooth.2 (mem_sectionSpace.1 f.2).2.2.2).mem_nhds (rightTranslate_one₃ f.1))
    fun g e => Subtype.ext e
  lev f p x := Subtype.ext (funext fun g => by
    rw [EP_val_apply, ιP_val, ιP_val, vectorSection_siegel_equivariant (mem_sectionSpace.1 f.2), Pi.smul_apply, rightTranslate_apply₂, smul_smul, smul_smul, normDetPow_add₂ _ s, map_mul]
    congr 1
    have := normDetPow_add₂ s (-s) (al p)
    rw [add_neg_cancel, normDetPow_zero₂] at this
    linear_combination (nd (-s) g * ((parabolicWeilCharacter p)⁻¹ * nd (n / 2 + 1) (al p))) * this)
  cs f := ⟨_, (co_K T).2, fun x _ => let ⟨a, b, y, h, e⟩ := metaplectic_iwasawa_decomposition iwasawa_Siegel M x
    ⟨mn a b, by rw [e]; exact (inv_mul_cancel_left _ y).symm ▸ h⟩⟩
  ex J y a b := by
    obtain ⟨f, h1, h2, h3⟩ := exists_isStandardSection b
    have k : ∀ (p : PS M) x g, nd s g • (f (p * x)).1 g =
        ((parabolicWeilCharacter p)⁻¹ * nd (n / 2 + 1) (al p)) • nd s (g * al p) • (f x).1 (g * al p) := fun p x g => by
      rw [h2, EP_val_apply, smul_smul, smul_smul, normDetPow_add₂ _ s, map_mul]; congr 1; ring
    refine ⟨⟨fun x g => nd s g • (f x).1 g, mem_sectionSpace.2 ⟨fun x => nd_smul_mem_Pi (fun _ => rfl) (f x).2,
      fun x => funext fun g => ?_, fun a b x => funext fun g => ?_, T.smooth.1 ((smooth_iff_exists_open_subgroup (f := fun x g => nd s g • (f x).1 g)).2 ⟨J, a.1, fun j hj =>
        funext fun x => by simp only [rt, h3 x j hj]⟩)⟩⟩, ?_⟩
    · simpa [al_apply_zP, cP_apply_zP, show (centralParabolicElement (M := M)).1 = M.zz from rfl] using k centralParabolicElement x g
    · have := k (mn a b) x g
      rw [al_apply_mn, cP_mn_identity] at this; exact this
    · convert h1 using 1
      refine funext fun x => Subtype.ext (funext fun g => ?_)
      rw [ιP_val, smul_smul, ← normDetPow_add₂, neg_add_cancel, normDetPow_zero₂, one_smul]
theorem siegelModulus_eq_of_projection_eq {x y : PS M} (e : M.pr x = M.pr y) : dP _ (co_K T) x = dP _ (co_K T) y := by
  rw [← mul_inv_cancel_right x y⁻¹, inv_inv, map_mul, dP_K _ (x * y⁻¹) (by simp [Subgroup.mem_comap, e]), one_mul]
theorem dP_n (b) : dP _ (co_K T) (nP b) = 1 := by
  obtain ⟨c, h⟩ := exists_conj_siegelUnipotent_mem_integral b
  have := dP_K (co_K T) (mP _ * nP b * (mP _)⁻¹) (by simpa [Subgroup.mem_comap, mP, nP, M.proj_auxMap_eq, M.proj_unipotentLift] using h)
  rwa [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul] at this
omit T in
theorem dP_m {k : ℕ} {M : Mp (k + 1) v ψ} [TopologicalSpace M.G] [IsTopologicalGroup M.G] [T2Space M.G] (T : G4.Tp M) :
    ∃ θ : (Fv F v)ˣ →* ℝ, (∀ t, 0 < θ t) ∧ (∀ t, ‖t.val‖ = 1 → θ t = 1) ∧
      ∀ a, dP _ (co_K T) (mP a) = θ (GeneralLinearGroup.det a) := by
  let δ : GL (Fin (k + 1)) (Fv F v) →* ℝ :=
    { toFun := fun a => dP _ (co_K T) (mP a)
      map_one' := dP_K _ _ (by simp [Subgroup.mem_comap, mP, M.proj_auxMap_eq])
      map_mul' := fun a b => by rw [← map_mul]; exact siegelModulus_eq_of_projection_eq T (by simp [mP, M.proj_auxMap_eq, siegelLevi_mul]) }
  have h : ∀ g, ‖g.val.det‖ = 1 → δ g = 1 := fun g e => congrArg Units.val (char_K δ.toHomUnits
    (fun k hk => Units.ext (dP_K (co_K T) (mP k) (by simpa [Subgroup.mem_comap, mP, M.proj_auxMap_eq] using siegelLevi_mem_Kv_iff.2 hk))) e)
  let d : (Fv F v)ˣ →* GL (Fin (k + 1)) (Fv F v) :=
    MonoidHom.mk' (fun t => dg (Pi.mulSingle 0 t)) fun a b => by rw [Pi.mulSingle_mul, diagonalGL_mul₂]
  have dd : ∀ t, (d t).val.det = t := fun t => by
    show (dg _).val.det = _
    rw [det_diagonalGL₂, Finset.prod_eq_single 0 (fun b _ e => by simp [e]) (by simp)]; simp
  refine ⟨δ.comp d, fun t => dP_pos (co_K T) _, fun t e => h _ (by rw [dd, e]), fun a => ?_⟩
  show δ a = δ _
  conv_lhs => rw [← inv_mul_cancel_right a (d (GeneralLinearGroup.det a))]
  rw [map_mul, h (a * _), one_mul]
  rw [← map_inv, Units.val_mul, det_mul, dd]; simp [a.det_ne_zero]
end LocalHarmonicAnalysis.FourierJacobiUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LA FourierJacobiUniqueness MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem FourierJacobiUniqueness.whittakerFunctional_unique_family {𝔣 : Fam n v} (h : InJac 𝔣 ψ) (z) : ∃ Λ : 𝔣.InducedFamilySpace z →ₗ[ℂ] ℂ,
    ∀ l, IsWhittakerFunctionalGL (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep ψ l → ∃ c : ℂ, l = c • Λ := by
  obtain ⟨Λ, hΛ⟩ := h
  refine ⟨Λ z ∘ₗ (𝔣.InducedFamilySpace z).subtype, fun l hl => ?_⟩
  obtain ⟨L, rfl⟩ := LinearMap.exists_extend l
  exact ((hΛ.1 z).2.2 L fun u hu ξ hξ => hl u hu ⟨ξ, hξ⟩).imp fun c e => LinearMap.ext fun x => e _ x.2
section
variable {Y W X I : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup I] [Module ℂ I] (ev : (I →ₗ[ℂ] ℂ) →ₗ[ℂ] Y →ₗ[ℂ] ℂ) (B : Fin 2 → W →ₗ[ℂ] X →ₗ[ℂ] I →ₗ[ℂ] ℂ)
theorem FourierJacobiUniqueness.ex_D : ∃ D : Y →ₗ[ℂ] W →ₗ[ℂ] X →ₗ[ℂ] E2, ∀ y w x j, D y w x j = ev (B j w x) y :=
  ⟨{ toFun := fun y => LinearMap.mk₂ ℂ (fun W Φ j => ev (B j W Φ) y) (by intros; ext; simp) (by intros; ext; simp)
        (by intros; ext; simp) (by intros; ext; simp)
     map_add' := by intros; ext; simp
     map_smul' := by intros; ext; simp }, fun _ _ _ _ => rfl⟩
theorem FourierJacobiUniqueness.fin2 {G : Type} [Group G] [TopologicalSpace G] {ρ : Representation ℂ G I}
    (e2 : ∀ l, IsSmoothFunctional ρ l → (∀ g, ev (l ∘ₗ ρ g) = 0) → l = 0) (sm : ∀ j w x, IsSmoothFunctional ρ (B j w x))
    (tr : ∀ g w x, ∃ w' x', ∀ j, B j w x ∘ₗ ρ g = B j w' x') {l : E2 →ₗ[ℂ] ℂ} (l0 : l ≠ 0)
    (hl : ∀ y w x, l (fun j => ev (B j w x) y) = 0) : ∃ c : Fin 2 → ℂ, c ≠ 0 ∧ ∑ j, c j • B j = 0 := by
  have le : ∀ x : E2, l x = ∑ j, l (Pi.single j 1) * x j := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  refine ⟨fun j => l (Pi.single j 1), fun e => l0 (LinearMap.ext fun x => by
      rw [le x]; exact Finset.sum_eq_zero fun j _ => by rw [show l _ = 0 from congrFun e j, zero_mul]),
    LinearMap.ext fun W => LinearMap.ext fun Φ => e2 _ ?_ fun g => LinearMap.ext fun y => ?_⟩
  · filter_upwards [sm 0 W Φ, sm 1 W Φ] with g a b f
    simp [a, b]
  · obtain ⟨w, x, e⟩ := tr g W Φ
    simpa [LinearMap.add_comp, LinearMap.smul_comp, e] using (le _).symm.trans (hl y w x)
end
set_option maxHeartbeats 1000000 in
theorem inSunG (hn : 1 ≤ n) (hc : Continuous ψ) (h1 : ψ ≠ 1) (M : Mp n v ψ) (𝔣 : Fam n v) : SunGenericFourierJacobiUniqueness M 𝔣 := by
  intro 𝒲 hW z
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, h⟩ : ∃ c, Cond ψ c := exists_conductor ψ hc h1
  obtain ⟨Λ, hΛ⟩ := whittakerFunctional_unique_family (WhittakerFunctionals.inJac hc h1 (GelfandKazhdan.genericWithUniqueness_of_casselmanCriterion (inIrrAdm v) (casselmanCriterionGL_holds v) 𝔣 hc h1)) z
  have sW : Smooth hW.1.1.rep := Jac.rep_smooth hW.1.1 hW.1.2.2.1
  have iW : Irred hW.1.1.rep := Jac.rep_irr hW.1.1 hW.1.2.1 hW.1.2.2.2.1
  have aW := admissible_of_irreducible_symplectic v _ sW iW
  have R := res2_top (ρ := (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep) (π := hW.1.1.rep) h hc h1 (Pi_admis 𝔣 z) aW iW hΛ
  refine R.elim fun S R => ?_
  have cS := R.1
  have hS := R.2
  obtain ⟨τ, _, _, _, t1, t2⟩ := G1.stTop M
  have T : G4.Tp M := ⟨t1, t2.continuous⟩
  obtain ⟨θ, θ0, θ1, θe⟩ := dP_m T
  let κ : ℝ := ((k + 1 : ℕ) : ℝ) / 2 + 1
  let th : ℝ → (Fv F v)ˣ →* ℂ := fun s =>
    { toFun := fun t => (θ t * ‖t.val‖ ^ (-(κ + s)) : ℝ)
      map_one' := by simp
      map_mul' := fun a b => by
        rw [map_mul, Units.val_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; push_cast; ring }
  refine ⟨(fun s => th s (unif v)) ⁻¹' S, cS.preimage fun s s' e => ?_, fun s hs B hB => ?_⟩
  · have := mul_left_cancel₀ (θ0 _).ne' (Complex.ofReal_injective e)
    rw [norm_unif, Real.rpow_right_inj (inv_residueCard_pos₂ v) (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)).ne] at this
    linarith
  have C := isCompactInduction_EP T z s
  obtain ⟨ev, e1, e2, -⟩ := C.frob (co_K T)
  have inv : ∀ j x W Φ f, B j (hW.1.1.rep (M.pr x) W) (M.ω x Φ) ((rightInvariant_sectionSpace _).rep x f) = B j W Φ f :=
    fun j x W Φ f => hB j x W _ Φ f _ rfl rfl
  have sm : ∀ j W Φ, IsSmoothFunctional (rightInvariant_sectionSpace _).rep (B j W Φ) := fun j W Φ =>
    ((eventually_nhds_one_metaplecticProjection T (Jac.smooth_iff.1 sW W)).and (eventually_weilRepresentation_fixes T Φ)).mono fun x a f => by rw [← inv j x W Φ f, a.1, a.2]
  obtain ⟨D, hD⟩ := ex_D ev B
  have key : ∀ (p : PS M) y W Φ j, ((parabolicWeilCharacter p)⁻¹ * nd (((k + 1 : ℕ) : ℂ) / 2 + 1 + s) (al p)) *
      D ((𝔣.isRightInvariantSpace_inducedFamilySpace z).rep (al p) y) (hW.1.1.rep (M.pr p) W) (M.ω p Φ) j = dP _ (co_K T) p * D y W Φ j :=
    fun p y W Φ j => by
      rw [hD, hD, ← e1 _ _ p (sm j W Φ) (inv j p W Φ) y, ← smul_eq_mul, ← map_smul]; rfl
  obtain ⟨l, l0, hl⟩ := hS (th s) hs D ⟨(Pi_admis 𝔣 z).1, Jac.smooth_comp sW _ continuous_siegelLevi₂,
    fun t e => by simp [sca, th, e, θ1 t e], fun a y W Φ => funext fun j => by
      have := key (mP a) y W Φ j
      have e : M.ω (mP (M := M) a).1 Φ = parabolicWeilCharacter (mP (M := M) a) • opM a Φ := Subtype.ext (funext fun x => by
        show _ = (M.ω (M.mt a) _).1 0 * _
        rw [M.ω_m, zero_vecMul, oS_apply_zero, mul_one]; exact M.ω_m a Φ x)
      rw [al_apply_mP, e, map_smul, Pi.smul_apply, smul_eq_mul, mul_right_comm, inv_mul_cancel_left₀ (parabolicWeilCharacter_ne_zero _), θe,
        show M.pr (mP a).1 = mS a from M.proj_auxMap_eq a] at this
      have n0 := nd_ne_zero (((k + 1 : ℕ) : ℂ) / 2 + 1 + s) a
      refine (eq_div_of_mul_eq n0 this).trans ?_
      rw [sca_apply, Pi.smul_apply, smul_eq_mul, mul_div_right_comm]
      congr 1
      show _ = ((θ _ * _ : ℝ) : ℂ)
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (norm_nonneg _), div_eq_mul_inv, Complex.ofReal_neg,
        Complex.cpow_neg]
      simp [nd, κ]⟩ fun b y W Φ => funext fun j => by
      have := key (nP b) y W Φ j
      rwa [al_apply_nP, dP_n T, show parabolicWeilCharacter (nP (M := M) b) = 1 by
        show (M.ω (M.nt b) _).1 0 = _
        simp [M.ω_n, oS_apply_zero], show M.ω (nP (M := M) b).1 Φ = h.N b Φ from Subtype.ext (funext (M.ω_n b Φ)),
        show M.pr (nP b).1 = nS b from M.proj_unipotentLift b, map_one, map_one, inv_one, one_mul, one_mul, Complex.ofReal_one,
        one_mul] at this
  exact fin2 ev B e2 sm (fun g W Φ => ⟨hW.1.1.rep (M.pr g⁻¹) W, M.ω g⁻¹ Φ, fun j => LinearMap.ext fun f => by
    rw [LinearMap.comp_apply, ← inv j g⁻¹, Jac.pi_inv]⟩) l0 fun y W Φ => (congrArg l (funext (hD y W Φ))).symm.trans (hl y W Φ)
end LocalHarmonicAnalysis
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n) (C : SemilocalMetaplecticCovers ψ n)
  (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ)
structure FunctorialLiftHypotheses : Prop where
  ck : GenericExponentBound ψ m σ0
  auxiliaryFact : CasselmanShalikaSp ψ m σ0 ℒ
  lbasic : LBasic ψ m σ0 ℒ
  gam : InGamMul ψ m σ0 ℒ
  rs : RankinSelbergFunctionalEquation ψ m σ0 ℒ l
variable {ψ m σ0 ℒ M C l ε}
theorem specL (hn : 1 ≤ n) (l : LeviMeasureData F S0 n) : InSpecL' l := inSpecL' l hn (smL (e2Siegel F S0)) (generalLinearFiniteVolume₂ F S0)
theorem bundles (hn : 1 ≤ n) (whR : InputsAB ψ m → WhittakerUniquenessSemilocal ψ m σ0) (A : FunctorialLiftHypotheses ψ m σ0 ℒ l) (hε : IsEps C M ε) :
    InputsAB ψ m ∧ InputsExt F S0 n ∧ InputsLoc5 ψ m σ0 ℒ M ∧ LBasic ψ m σ0 ℒ ∧ InputsEis ψ m σ0 ℒ M C l ε := by
  have vol := inVol hn m
  have wh := GelfandKazhdan.inWhAll F n inIrrAdm casselmanCriterionGL_holds
  have ab : InputsAB ψ m := ⟨inKostant n, inXi_of (inXi' hn), inKFin n, harishChandraDiscreteSeriesCusp' n (inKFin n), inSchurOrth, inMeas_of m vol,
    inCuspBdd m hn (inS0 F S0 n), inSpec m (smG m hn (inS0 F S0 n)) vol, inFlath hn ψ m, inSph ψ n, inSchur F,
    inBruhat, inIwaF, inHeis ψ n⟩
  refine ⟨ab, ⟨e1Quot, e2Siegel F S0, e4Spec F S0 n, flathLocalFactorGL_holds F S0 n, Sph.e6Satake F n, fun v χ 𝔣 z a b =>
    ⟨exists_mem_whittakerModel_one_ne_zero (inJac a b (wh v χ 𝔣 a b)) z, Sph.e7Sph F n v χ 𝔣 z a b⟩⟩,
    ⟨inHowe n, inSchurBd n, inSchurDual n, A.ck, A.auxiliaryFact, fun v =>
      ⟨inIwa n v.1, ⟨tGeo, inBru v.1 n, casselmanCriterionGL_holds v.1, inCassL v.1 n, gindikinKarpelevichConvergence_holds v.1 n, invariantIntegralParabolic_holds v.1 n⟩, fun 𝔣 =>
        have ad := (sepAdm F n v.1 (inIrrAdm v.1)).2 𝔣
        ⟨inJac (ψ.loc_cont v) (ψ.ne v) (wh _ _ 𝔣 (ψ.loc_cont v) (ψ.ne v)), ad,
          inKir (inKirS n (ψ.loc_cont v) (ψ.ne v)) 𝔣, Sph.casselmanShalikaGL_holds 𝔣 (ψ.loc_cont v), inSunG hn (ψ.loc_cont v) (ψ.ne v) (M v) 𝔣⟩⟩⟩,
    A.lbasic, ?_⟩
  exact inputsEis_of hn hε (fun v =>
    let b := LocalHarmonicAnalysis.inBern0 v.1 n
    let ⟨s, h⟩ := sepAdm F n v.1 (inIrrAdm v.1)
    ⟨bernUni F n v.1 s h (casselmanCriterionGL_holds v.1) b, s, inGen n (ψ.loc_cont v),
      inSupp hn wh _ (ψ.loc_cont v) (ψ.ne v), inKirS n (ψ.loc_cont v) (ψ.ne v)⟩)
    A.gam (inSpecL_of l (specL hn l)) (inFourier' hn ψ l) (inFlathL' hn ψ l) (inBddL hn l) peterWeylDensity_holds (whR ab)
    (EisensteinContinuation.inEis m l hn hε (inMeas_of m vol) (e2Siegel F S0) (inSpecL_of l (specL hn l)) (inBddL hn l)) A.rs inProdHaar qU
end LocalHarmonicAnalysis
end
end
