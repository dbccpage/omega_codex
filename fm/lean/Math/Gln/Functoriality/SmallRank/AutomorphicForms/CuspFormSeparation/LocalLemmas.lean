import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.SphericalProperties
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E2
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
def nd (s : ℂ) (g : GL (Fin n) (Fv F v)) : ℂ := (‖g.val.det‖ : ℂ) ^ s
theorem norm_det_ne_zero_complex (g : GL (Fin n) (Fv F v)) : (‖g.val.det‖ : ℂ) ≠ 0 := by
  exact_mod_cast (norm_pos_iff.2 g.det_ne_zero).ne'
theorem normDetPow_mul (s) (g h : GL (Fin n) (Fv F v)) : nd s (g * h) = nd s g * nd s h := by
  rw [nd, Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]; rfl
theorem normDetPow_add (s t) (g : GL (Fin n) (Fv F v)) : nd (s + t) g = nd s g * nd t g :=
  Complex.cpow_add _ _ (norm_det_ne_zero_complex g)
theorem normDetPow_zero (g : GL (Fin n) (Fv F v)) : nd 0 g = 1 := Complex.cpow_zero _
theorem normDetPow_of_mem_integralGL (s) {g} (h : g ∈ IntegralGLSubgroup v (Fin n)) : nd s g = 1 := by simp [nd, norm_det_integralGLSubgroup h]
theorem normDetPow_ne_zero (s) (g : GL (Fin n) (Fv F v)) : nd s g ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← normDetPow_add s (-s), add_neg_cancel, normDetPow_zero])
theorem fSmooth_nd (s) : FSmooth (nd s : FnL n v) :=
  smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, fun k hk => funext fun g => by simp [normDetPow_mul, normDetPow_of_mem_integralGL s hk]⟩
section tw
variable {X : Type} [AddCommGroup X] [Module ℂ X]
def twL (s : ℂ) : (GL (Fin n) (Fv F v) → X) →ₗ[ℂ] (GL (Fin n) (Fv F v) → X) where
  toFun f g := nd s g • f g
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' _ _ := funext fun _ => smul_comm _ _ _
theorem normDetTwist_apply (s) (f : GL (Fin n) (Fv F v) → X) (g) : twL s f g = nd s g • f g := rfl
theorem normDetTwist_normDetTwist (s t) (f : GL (Fin n) (Fv F v) → X) : twL s (twL t f) = twL (s + t) f :=
  funext fun g => by simp only [normDetTwist_apply, normDetPow_add, mul_smul]
theorem normDetTwist_zero (f : GL (Fin n) (Fv F v) → X) : twL 0 f = f := funext fun g => by simp [normDetTwist_apply, normDetPow_zero]
theorem normDetTwist_neg_normDetTwist (s) (f : GL (Fin n) (Fv F v) → X) : twL (-s) (twL s f) = f := by
  rw [normDetTwist_normDetTwist, neg_add_cancel, normDetTwist_zero]
theorem normDetTwist_normDetTwist_neg (s) (f : GL (Fin n) (Fv F v) → X) : twL s (twL (-s) f) = f := by
  rw [normDetTwist_normDetTwist, add_neg_cancel, normDetTwist_zero]
theorem translate_twL_eq_smul (s h) (f : GL (Fin n) (Fv F v) → X) : rt h (twL s f) = nd s h • twL s (rt h f) :=
  funext fun g => by simp only [rightTranslate_apply₂, normDetTwist_apply, normDetPow_mul, Pi.smul_apply, smul_smul, mul_comm]
theorem normDetTwist_rightTranslate (s h) (f : GL (Fin n) (Fv F v) → X) : twL s (rt h f) = nd (-s) h • rt h (twL s f) := by
  rw [translate_twL_eq_smul, smul_smul, ← normDetPow_add, neg_add_cancel, normDetPow_zero, one_smul]
theorem rInv_map_twL {A : Submodule ℂ (GL (Fin n) (Fv F v) → X)} (h : IsRightInvariantSpace A) (s) : IsRightInvariantSpace (A.map (twL s)) := by
  rintro g _ ⟨f, hf, rfl⟩
  rw [translate_twL_eq_smul]; exact Submodule.smul_mem _ _ ⟨_, h g f hf, rfl⟩
theorem map_tw_neg (A : Submodule ℂ (GL (Fin n) (Fv F v) → X)) (s) : (A.map (twL s)).map (twL (-s)) = A := by
  rw [← Submodule.map_comp, show (twL (-s)).comp (twL s) = LinearMap.id from LinearMap.ext (normDetTwist_neg_normDetTwist s),
    Submodule.map_id]
theorem map_tw_neg' (A : Submodule ℂ (GL (Fin n) (Fv F v) → X)) (s) : (A.map (twL (-s))).map (twL s) = A := by
  simpa using map_tw_neg A (-s)
end tw
theorem irr_tw {𝒱 : Submodule ℂ (FnL n v)} (h : IrrAdmFn 𝒱) (s) : IrrAdmFn (𝒱.map (twL s)) := by
  refine ⟨rInv_map_twL h.1 s, fun e => h.2.1 (by rw [← map_tw_neg 𝒱 s, e, Submodule.map_bot]), ?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; exact LA.smooth_function_smul (fSmooth_nd s) (h.2.2.1 f hf)
  · intro A hA hA'
    rcases h.2.2.2.1 (A.map (twL (-s))) (by rw [← map_tw_neg 𝒱 s]; exact Submodule.map_mono hA)
      (rInv_map_twL hA' _) with e | e
    · left; rw [← map_tw_neg' A s, e, Submodule.map_bot]
    · right; rw [← map_tw_neg' A s, e]
  · intro J hJ
    obtain ⟨W, hW, h'⟩ := h.2.2.2.2 (J ⊓ IntegralGLSubgroup v _) (hJ.inter integralGLSubgroup_open)
    refine ⟨W.map (twL s), inferInstance, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ hj
    refine ⟨f, h' f hf fun j hj' => ?_, rfl⟩
    have := hj j hj'.1
    rw [translate_twL_eq_smul, normDetPow_of_mem_integralGL s hj'.2, one_smul] at this
    rw [← normDetTwist_neg_normDetTwist s (rt j f), this, normDetTwist_neg_normDetTwist]
theorem subquotient_map_normDetTwist {𝔤 : Fam n v} {z} {𝒱 : Submodule ℂ (FnL n v)} (h : 𝔤.SubQ z 𝒱) (s) :
    𝔤.SubQ (fun i => z i + s) (𝒱.map (twL s)) := by
  obtain ⟨A, hA, hr, T, hT, he⟩ := h
  refine ⟨A.map (twL s), ?_, rInv_map_twL hr s, (twL s).comp (T.comp (twL (-s))), ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    refine LA.smul_mem_Pi (w := fun _ => s) (hA hf) (fSmooth_nd s) (fun l p g hp => ?_) rfl
    have := LA.monomial_blockExponent_parabolic_mul hp g fun _ => s
    rwa [LA.monomial_blockExponent_const, LA.monomial_blockExponent_const] at this
  · rw [Submodule.map_comp, Submodule.map_comp, map_tw_neg, hT]
  · rintro g _ ⟨f, hf, rfl⟩
    simp only [LinearMap.comp_apply, translate_twL_eq_smul, map_smul, normDetTwist_neg_normDetTwist, he g f hf]
instance volL_haar : (localHaarGL n v).IsHaarMeasure := haarGL_haar
theorem lc_int {h f : FnL n v} (hl : IsLocallyConstant h) (hc : HasCompactSupport h) (hf : FSmooth f) (g) :
    Integrable (fun x => h x * f (g * x)) (localHaarGL n v) :=
  (hl.continuous.mul (hf.lt g).isLocallyConstant.continuous).integrable_of_hasCompactSupport hc.mul_right
theorem supp_det (hS : InSep n v) {𝔤 : Fam n v} {J} (hJ : J ≤ IntegralGLSubgroup v (Fin n)) {a : 𝔤.Z → ℂ} {c : ℂ}
    (ha : ∀ z, a (fun i => z i + 1) = c * a z) {h : FnL n v} (hl : IsLocallyConstant h)
    (hc : HasCompactSupport h)
    (hh : ∀ 𝒱, IrrAdmFn 𝒱 → (∀ z, 𝔤.SubQ z 𝒱 → ∀ f ∈ 𝒱, rightConvolution₂ h f = a z • eJ J f) ∧
      ((∀ z, ¬ 𝔤.SubQ z 𝒱) → ∀ f ∈ 𝒱, rightConvolution₂ h f = 0)) (x) (hx : h x ≠ 0) : (‖x.val.det‖ : ℂ) = c := by
  have hl1 : IsLocallyConstant (twL 1 h) := (fSmooth_nd 1).isLocallyConstant.mul hl
  have hc1 : HasCompactSupport (twL 1 h) := hc.mul_left
  have := hS (twL 1 h - c • h) (hl1.comp₂ hl fun a b => a - c * b)
    (by rw [sub_eq_add_neg]; exact hc1.add hc.smul_left.neg) fun 𝒱 hV f hf => ?_
  · have := congrFun this x
    simp only [Pi.sub_apply, normDetTwist_apply, nd, Complex.cpow_one, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact mul_right_cancel₀ hx (sub_eq_zero.1 this)
  funext g
  have e1 : rightConvolution₂ (twL 1 h - c • h) f g = nd (-1) g * rightConvolution₂ h (twL 1 f) g - c * rightConvolution₂ h f g := by
    simp only [rightConvolution₂, Pi.sub_apply, sub_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_sub (lc_int hl1 hc1 (hV.2.2.1 f hf) g) ((lc_int hl hc (hV.2.2.1 f hf) g).const_mul c),
      ← integral_const_mul, integral_const_mul c]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have : nd (-1) g * nd 1 g = 1 := by rw [← normDetPow_add, neg_add_cancel, normDetPow_zero]
    simp only [normDetTwist_apply, normDetPow_mul, smul_eq_mul]
    linear_combination (-(h y * nd 1 y * f (g * y))) * this
  rw [e1]
  by_cases e : ∃ z, 𝔤.SubQ z 𝒱
  · obtain ⟨z, hz⟩ := e
    rw [(hh _ hV).1 z hz f hf, (hh _ (irr_tw hV 1)).1 _ (subquotient_map_normDetTwist hz 1) _ ⟨f, hf, rfl⟩, ha]
    have : eJ J (twL 1 f) g = nd 1 g * eJ J f g := by
      simp only [eJ, normDetTwist_apply, normDetPow_mul, ← integral_const_mul, smul_eq_mul]
      exact integral_congr_ae (ae_of_all _ fun j => by simp only [normDetPow_of_mem_integralGL 1 (hJ j.2), mul_one])
    have e : nd (-1) g * nd 1 g = 1 := by rw [← normDetPow_add, neg_add_cancel, normDetPow_zero]
    simp only [Pi.smul_apply, smul_eq_mul, this, Pi.zero_apply]
    linear_combination (c * a z * eJ J f g) * e
  · rw [(hh _ hV).2 (not_exists.1 e) f hf, (hh _ (irr_tw hV 1)).2 (fun z hz => e ⟨_, by
      simpa only [map_tw_neg] using subquotient_map_normDetTwist hz (-1)⟩) _ ⟨f, hf, rfl⟩]
    simp
theorem subquotient_of_le_whittakerModel {𝔤 : Fam n v} (hJ : InJac 𝔤 χ) {z} {𝒱 : Submodule ℂ (FnL n v)} (h : IsRightInvariantSpace 𝒱)
    (hle : 𝒱 ≤ 𝔤.FamilyWhittakerModel χ z) : 𝔤.SubQ z 𝒱 := by
  obtain ⟨Λ, hΛ⟩ := hJ
  let T : 𝔤.Fn →ₗ[ℂ] FnL n v := LinearMap.pi fun a => (Λ z).comp (rtL a)
  have hT : ∀ g ξ, T (rt g ξ) = rt g (T ξ) := fun g ξ => funext fun a => by
    show Λ z (rt a (rt g ξ)) = Λ z (rt (a * g) ξ); rw [rightTranslate_mul₂]
  refine ⟨𝔤.InducedFamilySpace z ⊓ 𝒱.comap T, inf_le_left, fun g ξ hξ => ⟨𝔤.isRightInvariantSpace_inducedFamilySpace z g ξ hξ.1, ?_⟩, T,
    le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_right) fun W hW => ?_, fun g ξ _ => hT g ξ⟩
  · show T (rt g ξ) ∈ 𝒱; rw [hT]; exact h g _ hξ.2
  · obtain ⟨η, hη, rfl⟩ := (LF.mem_whittakerModel_iff hΛ).1 (hle hW)
    exact ⟨η, ⟨hη, hW⟩, rfl⟩
theorem sph_of_fixed (ho : OddUnram v χ) (hG : InGen n χ) (hS : InSupp n χ)
    (hI : ∀ 𝔣 : Fam n v, InJac 𝔣 χ ∧ InAdm 𝔣 ∧ CasselmanShalikaGL 𝔣 χ) {𝒱 : Submodule ℂ (FnL n v)} (h : IrrAdmFn 𝒱)
    (hw : IsWhittakerSpace χ 𝒱) {W} (hW : W ∈ 𝒱) (h0 : W ≠ 0) (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W) :
    ∃ W ∈ 𝒱, IsNormalizedSphericalGL W := by
  suffices h1 : W 1 ≠ 0 from ⟨(W 1)⁻¹ • W, Submodule.smul_mem _ _ hW, by simp [h1],
    fun k hk => by rw [rightTranslate_smul, hK k hk]⟩
  obtain ⟨𝔤, hU, z, hz⟩ := hS.2.1 𝒱 h ⟨W, hW, h0, hK⟩
  obtain ⟨⟨Λ, hΛ⟩, hA, hC⟩ := hI 𝔤
  obtain ⟨η, hη, rfl⟩ := (LF.mem_whittakerModel_iff hΛ).1 (hG 𝔤 z 𝒱 h hw hz hW)
  obtain ⟨m, t, ht⟩ := LF.avg (IntegralGLSubgroup v (Fin n)) (Fam.smooth_of_mem_inducedFamilySpace hη)
  set ξ := ∑ i, rt (t i).1 η with hξ
  have hξm : ξ ∈ 𝔤.InducedFamilySpace z := Submodule.sum_mem _ fun i _ => 𝔤.isRightInvariantSpace_inducedFamilySpace z _ η hη
  have e : ∀ a, Λ z (rt a ξ) = (m + 1) * Λ z (rt a η) := fun a => by
    have h3 : ∀ i, Λ z (rt (a * (t i).1) η) = Λ z (rt a η) := fun i => congrFun (hK _ (t i).2) a
    simp [hξ, rightTranslate_sum, map_sum, rightTranslate_rightTranslate, h3]
  have hm : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have hs : ∃ c, 𝔤.IsSat c := by
    have : ∀ i, Unique (𝔤.β.B i) := fun i =>
      ⟨⟨⟨(𝔤.β.surj i).choose, (𝔤.β.surj i).choose_spec⟩⟩, fun a => Subtype.ext (hU.1 (a.2.trans (𝔤.β.surj i).choose_spec.symm))⟩
    choose c x₀ h1 h2 h3 h4 using fun i => LA.squareIntegrable_gl_one_character (𝔤.δ i) (hA i) (hU.2 i)
    exact ⟨c, h3⟩
  obtain ⟨c, hc⟩ := hs
  have fl := LA.flat_ext hξm (one_mem _)
  have ez : (fun g => LA.mono v (LA.ee 𝔤.β (g * 1)) (z - z) • ξ g) = ξ := by simp
  obtain ⟨⟨c', e', -, H⟩, -⟩ := hC ⟨ho, hU⟩ c hc Λ hΛ _ fl (fun z' k hk => funext fun g => by
      simp only [rightTranslate_apply₂, mul_one, LA.ee_mul_of_mem_integralGL g hk]; rw [← rightTranslate_apply₂ k ξ, ht k hk]) fun h' => h0 (by
    have : ξ = 0 := by
      rw [← ez]; funext g; rw [LA.flat_eq fl 0 z g, congrFun h' g]; simp
    funext a
    have e := e a
    rw [this, rightTranslate_zero, map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left hm)
  obtain ⟨W', hW', H⟩ := H z
  simp only [ez, e] at H
  intro h1
  have w1 : W' 1 = 1 := by
    have := LC.IsCasselmanShalika.t hW' 0
    rw [tμ_zero, LC.schur_zero, if_pos (by exact antitone_const)] at this
    simpa [δnh] using this
  have := H 1
  rw [show Λ z (rt 1 η) = 0 from h1, w1, mul_one, mul_zero] at this
  refine h0 (funext fun a => ?_)
  have e := H a
  rw [← this, zero_mul] at e
  exact (mul_eq_zero.1 e).resolve_left hm
end SymplecticTransfer.E2
