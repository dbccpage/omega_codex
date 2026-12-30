import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.LocalHeights
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.UnipotentAutomorphism
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ParabolicDoubleCosets
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FixedTensors
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.PlacesAndProducts
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerTensorProducts.Uniqueness
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ExtensionByZero
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.DualWhittakerFunction₃
open SymplecticTransfer UnitaryLift UnitaryWhittaker.GlobalInducedSections
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical ColumnRadicalFundamentalDomain νV sA qV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem Wc_comp_stA (ψ : UnramifiedTraceCharacter E) {φ : LA E n → ℂ} (hr : ∀ γ g, φ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ * g) = φ g) (g : LA E n) :
    LeviWhittakerFunction₂ ψ (fun a => φ (stA a)) g = LeviWhittakerFunction₂ ψ φ (UnfoldingPlaceByPlace.dA⁻¹ * stA g) := by
  set J : AdelicColumnRadical n E 1 → ℂ := fun u => φ (u.1.1 * (UnfoldingPlaceByPlace.dA⁻¹ * stA g)) * conj (ψ.χ (sA u.1)) with hJd
  have hJ : ∀ γ : AdelicColumnRadical n E 1, γ.1 ∈ AutomorphicRepresentationsGL.Γ1 E (Fin n) → ∀ u, J (γ * u) = J u := fun γ h u => by
    obtain ⟨γ', e⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.1 h
    have e1 : (γ.1.1 : LA E n) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ' := (congrArg Subtype.val e).symm
    have e2 : sA (γ * u).1 = φK E (supA γ'.val) + sA u.1 := by
      rw [show (γ * u).1 = γ.1 * u.1 from rfl, LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_mul γ.2 u.2, ← e, LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_rat]
    simp only [hJd]
    rw [e2, AddChar.map_add_eq_mul, ψ.ps.rat, one_mul,
      show (γ * u).1.1 * (UnfoldingPlaceByPlace.dA⁻¹ * stA g) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ' * (u.1.1 * (UnfoldingPlaceByPlace.dA⁻¹ * stA g)) by
        rw [← e1]; exact mul_assoc _ _ _, hr]
  have key : ∀ u : AdelicColumnRadical n E 1, φ (stA (u.1.1 * g)) * conj (ψ.χ (sA u.1)) = J (UnfoldingPlaceByPlace.αN u) := fun u => by
    simp only [hJd]
    have e1 : stA (u.1.1 * g) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) (dSign n E) * ((UnfoldingPlaceByPlace.αN u).1.1 * (UnfoldingPlaceByPlace.dA⁻¹ * stA g)) := by
      rw [CuspidalAdmissibility.leviInvolution_mul, UnfoldingPlaceByPlace.αN_val, UnfoldingPlaceByPlace.αA, show AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) (dSign n E) = UnfoldingPlaceByPlace.dA from rfl]
      group
    have e2 : sA (UnfoldingPlaceByPlace.αN u).1 = star (sA u.1) := UnfoldingPlaceByPlace.sup_α (UnfoldingPlaceByPlace.mem_V1.1 u.2)
    rw [e1, hr, e2, ψ.cj]
  rw [LeviWhittakerFunction₂, LeviWhittakerFunction₂, RankinSelbergTheory.PartialWhittakerCoefficient, RankinSelbergTheory.PartialWhittakerCoefficient]
  rw [← UnfoldingPlaceByPlace.int_α hJ] 
  exact integral_congr_ae (.of_forall key)
theorem leviInvolution_snd (a : LA E n) : (stA a).2 = stU a.2 := Units.ext (Matrix.ext fun i j => rfl)
theorem leviInvolution_fst (g : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n) (h h' : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    (stA ((g, h) : LA E n)).1 = (stA ((g, h') : LA E n)).1 :=
  Prod.ext (funext fun w => (UnitaryWhittaker.SiegelBruhatDecomposition.empty_case w).elim) (funext fun w => Units.ext (Matrix.ext fun i j => rfl))
end UnitaryWhittaker.DualWhittakerFunction₃
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.DualWhittakerFunction₃
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂ UnitaryLift UnitaryWhittaker.GlobalInducedSections
open UnitaryWhittaker.GlobalInducedSections.F (LocalWhittakerSpan UV_false_eq_PV_Uw rinv_Uw_place NN ch)
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
theorem ρd_false : ρd π false = π.1 := rfl
theorem sph_false (hS : ∀ᶠ v in cofinite, SphOne (NN (E := E) n v) (ch ψ v) ((rpK E n).Kc v 0))
    (hM : ∀ v, IsWhittakerModel (NN n v) (ch ψ v) (LocalWhittakerSpan ψ π v)) (hE : ∀ᶠ v in cofinite, ∃ W ∈ LocalWhittakerSpan ψ π v, Sph ((rpK E n).Kc v 0) W) :
    ∀ᶠ v in cofinite, ∃ W0 ∈ UV ψ π false v, IsNormalizedSphericalFunction W0 ∧
      ∀ W ∈ UV ψ π false v, (∀ k ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v, rt k W = W) → W = W 1 • W0 := by
  classical
  let Z0 : F.Zs E n := fun w => if h : ∃ X ∈ LocalWhittakerSpan ψ π w, Sph ((rpK E n).Kc w 0) X then h.choose else 0
  have z1 : ∀ w, Z0 w ∈ LocalWhittakerSpan ψ π w := fun w => by
    by_cases h : ∃ X ∈ LocalWhittakerSpan ψ π w, Sph ((rpK E n).Kc w 0) X
    · simp only [Z0, dif_pos h]; exact h.choose_spec.1
    · simp only [Z0, dif_neg h]; exact zero_mem _
  have z2 : ∀ᶠ w in cofinite, Sph ((rpK E n).Kc w 0) (Z0 w) ∧ SphOne (NN (E := E) n w) (ch ψ w) ((rpK E n).Kc w 0) :=
    (hE.and hS).mono fun w e => ⟨by simp only [Z0, dif_pos e.1]; exact e.1.choose_spec.2, e.2⟩
  refine (F.ev_V z2).mono fun v hv => ?_
  refine ⟨UnitaryLift.tensorOverPlaces (F.resT Z0 v), ?_, F.sphL_tensorOverPlaces fun w => (hv w).1, fun W hW hK => funext fun a => ?_⟩
  · rw [UV_false_eq_PV_Uw]; exact UnitaryLift.Fl.tensorOverPlaces_mem fun w => z1 w.1
  · have := UnitaryLift.Fl.fixed_line (P := fun w : Ov v => LocalWhittakerSpan ψ π w.1) (fun w => rinv_Uw_place w.1) (fun w => (hM w.1).1.2.2.1) (F.resT Z0 v)
      (fun w X hX hf g => LocalHarmonicAnalysis.RestrictedProductData.line (hv w).2 (hM w.1) (z1 w.1) (hv w).1 hX hf g)
      (by simpa only [UV_false_eq_PV_Uw] using hW) (fun j hj => hK j (UnitaryLift.mem_semilocalIntegralGL_iff.2 fun w => by
        have := UnitaryLift.Fl.mem_productCongruenceSubgroup.1 hj w
        rwa [principalCongruenceSubgroupGL_zero] at this)) a
    rw [this, Pi.smul_apply, smul_eq_mul, mul_comm]
theorem adm_false (hM : ∀ v, IsWhittakerModel (NN n v) (ch ψ v) (LocalWhittakerSpan ψ π v)) (v) (J : Subgroup (LocalSiegelLevi n v)) (hJ : IsOpen (J : Set (LocalSiegelLevi n v))) :
    ∃ X : Submodule ℂ (FnL n v), FiniteDimensional ℂ X ∧ ∀ W ∈ UV ψ π false v, (∀ j ∈ J, rt j W = W) → W ∈ X := by
  rw [UV_false_eq_PV_Uw]
  exact UnitaryLift.Fl.admissible_placeTensorSpan (P := fun w : Ov v => LocalWhittakerSpan ψ π w.1) (fun w => rinv_Uw_place w.1) (fun w => (hM w.1).1.2.2.1)
    (fun w m _ => (hM w.1).1.2.2.2.2 (PrincipalCongruenceSubgroupGL w.1 (Fin n) m) (principalCongruenceSubgroupGL_open m)) J hJ
theorem rightTranslate_mem_false (v) : ∀ W ∈ UV ψ π false v, ∀ a, rt a W ∈ UV ψ π false v := fun W hW a => by
  rw [UV_false_eq_PV_Uw] at hW ⊢
  exact UnitaryLift.Fl.rightInvariant_placeTensorSpan (fun w : Ov v => rinv_Uw_place w.1) a W hW
theorem generalLinearWhittakerData_false (ψ : UnramifiedTraceCharacter E) (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (hn : 1 ≤ n) (hu : Unr E) (hc : AutomorphicRepresentationsGL.Cen π.1 0) : GeneralLinearWhittakerData ψ π false := by
  have hOK := UnitaryLift.tOK E ψ hu
  have hcw : ∀ w, Continuous (ψ.loc w) := fun w => (hOK (orb w)).cont ⟨w, Pl.mem_orb w⟩
  have h1 : ∀ w, ψ.loc w ≠ 1 := fun w => (hOK (orb w)).ne ⟨w, Pl.mem_orb w⟩
  obtain ⟨Y, _, _, τ, l, p1, p2, p3, p4, p5, p6, p7⟩ := F.pack hcw h1 hn ⟨0, rfl, hc⟩
  obtain ⟨-, fs, fc⟩ := flathE E n ψ π hn hc hOK
  exact { cont := fun φ h => π.cont h
          rinv := fun φ h g => π.rinv g φ h
          inj := fun φ h z => RankinSelbergTheory.WhittakerModels.eq_zero_of_WK_eq_zero hn ψ.ps h z
          span := fs
          change := fc
          sph := sph_false p2 p3 p4
          adm := adm_false p3
          rightTranslate_mem := rightTranslate_mem_false }
end UnitaryWhittaker.DualWhittakerFunction₃
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.DualWhittakerFunction₃
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂ UnitaryLift UnitaryWhittaker.GlobalInducedSections
open UnitaryLift.Fl (dualWhittakerFunction_injective dualWhittakerFunction_rightTranslate WhittakerDualMap)
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
abbrev FiniteAdelicGeneralLinear₃ (E : Type) [Field E] [NumberField E] (n : ℕ) := GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
abbrev dS (E : Type) [Field E] [NumberField E] (n : ℕ) : FiniteAdelicGeneralLinear₃ E n := dSign n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
theorem mem_ρd_true {φ : LA E n → ℂ} : φ ∈ ρd π true ↔ ∃ φ0 ∈ π.1, φ = fun a => φ0 (stA a) := by
  show φ ∈ π.1.map (LinearMap.funLeft ℂ ℂ stA) ↔ _
  rw [Submodule.mem_map]
  exact exists_congr fun φ0 => and_congr_right fun _ => eq_comm
theorem leviInvolution_one_mk (h : FiniteAdelicGeneralLinear₃ E n) : stA ((1, h) : LA E n) = (1, stU h) :=
  Prod.ext ((leviInvolution_fst 1 h 1).trans (by rw [show ((1, 1) : LA E n) = 1 from rfl, UnfoldingPlaceByPlace.stA_one]; rfl)) (leviInvolution_snd ((1, h) : LA E n))
theorem dA_inv_snd_eq_dS : ((UnfoldingPlaceByPlace.dA⁻¹ : LA E n)).2 = dS E n := by
  rw [Prod.snd_inv, show (UnfoldingPlaceByPlace.dA : LA E n).2 = GeneralLinearGroup.map _ (dSign n E) from rfl, map_dSign, dSign_inv]
def ArchimedeanDualElement (g : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n) : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n := (UnfoldingPlaceByPlace.dA⁻¹ * stA ((g, 1) : LA E n)).1
theorem x_eq (g : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n) (h : FiniteAdelicGeneralLinear₃ E n) : UnfoldingPlaceByPlace.dA⁻¹ * stA ((g, h) : LA E n) = (ArchimedeanDualElement g, dS E n * stU h) :=
  Prod.ext (by simp only [ArchimedeanDualElement, Prod.fst_mul]; rw [leviInvolution_fst g h 1])
    (by rw [Prod.snd_mul, dA_inv_snd_eq_dS, leviInvolution_snd])
theorem Wc_comp_stA_pair (ψ : UnramifiedTraceCharacter E) {φ : LA E n → ℂ} (hr : ∀ γ g, φ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ * g) = φ g) (g : LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanGeneralLinear E n) (h : FiniteAdelicGeneralLinear₃ E n) :
    LeviWhittakerFunction₂ ψ (fun a => φ (stA a)) ((g, h) : LA E n) = LeviWhittakerFunction₂ ψ φ ((ArchimedeanDualElement g, dS E n * stU h) : LA E n) := by
  rw [Wc_comp_stA ψ hr, x_eq]
theorem semilocalComponent_starInvolution (v : V E) (h : FiniteAdelicGeneralLinear₃ E n) : pLv v (stU h) = stU (pLv v h) :=
  Units.ext (Matrix.ext fun i j => finiteAdeleProjection_star v _)
theorem pLv_d (v : V E) (h : FiniteAdelicGeneralLinear₃ E n) : pLv v (dS E n * stU h) = dSign n (SemilocalCompletion v) * stU (pLv v h) := by
  rw [map_mul, semilocalComponent_starInvolution, pLv, map_dSign]
theorem PP_dualU_eq (W : ∀ v : V E, FnL n v) (h : FiniteAdelicGeneralLinear₃ E n) : PP (fun v => dualWhittakerFunction₂ (W v)) h = PP W (dS E n * stU h) :=
  finprod_congr fun v => by rw [pLv_d]; rfl
theorem continuous_starInvolution_finite : Continuous (stU : FiniteAdelicGeneralLinear₃ E n → FiniteAdelicGeneralLinear₃ E n) := by
  have : (stU : FiniteAdelicGeneralLinear₃ E n → FiniteAdelicGeneralLinear₃ E n) = fun h => (stA ((1, h) : LA E n)).2 := funext fun h => (leviInvolution_snd ((1, h) : LA E n)).symm
  rw [this]
  exact continuous_snd.comp (UnitaryHeckeSmoothing.continuous_leviInvolution.comp (continuous_const.prodMk continuous_id))
theorem rt_comp_stA (φ : LA E n → ℂ) (h : FiniteAdelicGeneralLinear₃ E n) :
    rt ((1, h) : LA E n) (fun a => φ (stA a)) = fun a => rt ((1, stU h) : LA E n) φ (stA a) := funext fun a => by
  rw [rightTranslate_apply₂, rightTranslate_apply₂, CuspidalAdmissibility.leviInvolution_mul, leviInvolution_one_mk]
theorem isFiniteSmooth_of {φ : LA E n → ℂ} (s : IsFixedByOpenFiniteSubgroup fun a => φ (stA a)) : IsFixedByOpenFiniteSubgroup φ := by
  have t : Tendsto (stU : FiniteAdelicGeneralLinear₃ E n → FiniteAdelicGeneralLinear₃ E n) (𝓝 1) (𝓝 1) := by
    have := continuous_starInvolution_finite (E := E) (n := n) |>.tendsto 1
    rwa [outerInvolution_one] at this
  filter_upwards [t.eventually s] with h hh
  rw [rt_comp_stA, outerInvolution_outerInvolution] at hh
  funext a
  have := congrFun hh (stA a)
  simpa only [CuspidalAdmissibility.leviInvolution_involutive] using this
theorem isFixedByOpenFiniteSubgroup_rt {φ : LA E n → ℂ} (s : IsFixedByOpenFiniteSubgroup φ) (x : FiniteAdelicGeneralLinear₃ E n) : IsFixedByOpenFiniteSubgroup (rt ((1, x) : LA E n) φ) := by
  have t : Tendsto (fun h : FiniteAdelicGeneralLinear₃ E n => x⁻¹ * h * x) (𝓝 1) (𝓝 1) := by
    have : Continuous fun h : FiniteAdelicGeneralLinear₃ E n => x⁻¹ * h * x := by fun_prop
    simpa using this.tendsto 1
  filter_upwards [t.eventually s] with h hh
  rw [rightTranslate_rightTranslate, show ((1, h) : LA E n) * (1, x) = (1, x) * (1, x⁻¹ * h * x) from Prod.ext (by simp) (by simp [mul_assoc]),
    ← rightTranslate_rightTranslate, hh]
section loc
variable {v : V E} {W : FnL n v}
theorem one_dual (h : ∀ k ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v, rt k W = W) : dualWhittakerFunction₂ W 1 = W 1 := by
  have := congrFun (h _ signDiagonal_mem_integralGL) 1
  simpa [dualWhittakerFunction₂] using this
theorem fix_of (h : ∀ k ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v, rt k (dualWhittakerFunction₂ W) = dualWhittakerFunction₂ W) : ∀ k ∈ UnitaryLift.SemilocalIntegralGL (Fin n) v, rt k W = W := fun k hk =>
  dualWhittakerFunction_injective (by rw [dualWhittakerFunction_rightTranslate, h _ (outerInvolution_mem_integralGL_iff.2 hk)])
theorem sph_dual (h : IsNormalizedSphericalFunction W) : IsNormalizedSphericalFunction (dualWhittakerFunction₂ W) := ⟨by rw [one_dual h.2, h.1], fun k hk => SphericalIntertwiner.rt_dualU_of_mem_KA h.2 k hk⟩
theorem spherical_of_spherical_dual (h : IsNormalizedSphericalFunction (dualWhittakerFunction₂ W)) : IsNormalizedSphericalFunction W := ⟨by rw [← one_dual (fix_of h.2), h.1], fix_of h.2⟩
end loc
theorem UV_true_eq_dualS (v : V E) : UV ψ π true v = dualWhittakerSpace (UV ψ π false v) := rfl
theorem pure_dual {W : ∀ v : V E, FnL n v} (h : IsRestrictedWhittakerFamily ψ π false W) : IsRestrictedWhittakerFamily ψ π true fun v => dualWhittakerFunction₂ (W v) :=
  ⟨fun v => mem_dualFunctionSpace_iff.2 ⟨W v, h.1 v, rfl⟩, h.2.mono fun v => sph_dual⟩
theorem generalLinearWhittakerData_true (G : GeneralLinearWhittakerData ψ π false) : GeneralLinearWhittakerData ψ π true where
  cont φ hφ := by
    obtain ⟨φ0, h0, rfl⟩ := mem_ρd_true.1 hφ
    exact (π.cont h0).comp UnitaryHeckeSmoothing.continuous_leviInvolution
  rinv φ hφ g := by
    obtain ⟨φ0, h0, rfl⟩ := mem_ρd_true.1 hφ
    exact mem_ρd_true.2 ⟨rt (stA g) φ0, π.rinv _ _ h0, funext fun a => by simp only [rightTranslate_apply₂, CuspidalAdmissibility.leviInvolution_mul]⟩
  inj φ hφ z := by
    obtain ⟨φ0, h0, rfl⟩ := mem_ρd_true.1 hφ
    have : φ0 = 0 := G.inj φ0 h0 fun x => by
      have := z (stA (UnfoldingPlaceByPlace.dA * x))
      rw [Wc_comp_stA ψ (π.rat h0), CuspidalAdmissibility.leviInvolution_involutive, inv_mul_cancel_left] at this
      exact this
    subst this; rfl
  span φ hφ s g := by
    obtain ⟨φ0, h0, rfl⟩ := mem_ρd_true.1 hφ
    have m := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun h : FiniteAdelicGeneralLinear₃ E n => dS E n * stU h)
      (G.span φ0 h0 (isFiniteSmooth_of s) ((ArchimedeanDualElement g.1, 1) : LA E n))
    rw [Submodule.map_span] at m
    have e : (fun h => LeviWhittakerFunction₂ ψ (fun a => φ0 (stA a)) ((g.1, h) : LA E n)) =
        LinearMap.funLeft ℂ ℂ (fun h : FiniteAdelicGeneralLinear₃ E n => dS E n * stU h) fun h => LeviWhittakerFunction₂ ψ φ0 ((ArchimedeanDualElement g.1, h) : LA E n) :=
      funext fun h => Wc_comp_stA_pair ψ (π.rat h0) _ _
    rw [e]
    refine Submodule.span_mono ?_ m
    rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    exact ⟨fun v => dualWhittakerFunction₂ (W v), pure_dual hW, funext fun h => (PP_dualU_eq W h).symm⟩
  change φ hφ s W hW := by
    obtain ⟨φ0, h0, rfl⟩ := mem_ρd_true.1 hφ
    choose W' hW' eW using fun v => mem_dualFunctionSpace_iff.1 (hW.1 v)
    have p' : IsRestrictedWhittakerFamily ψ π false W' := ⟨hW', hW.2.mono fun v hv => spherical_of_spherical_dual (by rw [eW v]; exact hv)⟩
    obtain ⟨φ', m1, m2, m3⟩ := G.change _ (π.rinv ((1, dS E n) : LA E n) _ h0) (isFixedByOpenFiniteSubgroup_rt (isFiniteSmooth_of s) _) W' p'
    refine ⟨fun a => φ' (stA a), mem_ρd_true.2 ⟨φ', m1, rfl⟩, ?_, fun g h => ?_⟩
    · have m := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ stA) m2
      rw [Submodule.map_span] at m
      refine Submodule.span_mono ?_ m
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      refine ⟨stU (h * dS E n), ?_⟩
      beta_reduce
      rw [rt_comp_stA, outerInvolution_outerInvolution, rightTranslate_rightTranslate, show ((1, h) : LA E n) * (1, dS E n) = (1, h * dS E n) from Prod.ext (mul_one _) rfl]
      rfl
    · have e : W = fun v => dualWhittakerFunction₂ (W' v) := funext fun v => (eW v).symm
      rw [Wc_comp_stA_pair ψ (π.rat m1), Wc_comp_stA_pair ψ (π.rat h0), outerInvolution_one, mul_one, e, PP_dualU_eq]
      have := m3 ((ArchimedeanDualElement g.1, 1) : LA E n) (dS E n * stU h)
      rw [this, whittakerCoeff_rightTranslate, show ((ArchimedeanDualElement g.1, 1) : LA E n).1 = ArchimedeanDualElement g.1 from rfl]
      congr 2
      exact Prod.ext (mul_one _) (one_mul _)
  sph := G.sph.mono fun v ⟨W0, m, s, u⟩ => ⟨dualWhittakerFunction₂ W0, mem_dualFunctionSpace_iff.2 ⟨W0, m, rfl⟩, sph_dual s, fun W hW hK => by
    obtain ⟨W', hW', rfl⟩ := mem_dualFunctionSpace_iff.1 hW
    have f := fix_of hK
    rw [one_dual f]
    conv_lhs => rw [u W' hW' f]
    rfl⟩
  adm v J hJ := by
    obtain ⟨X, hX, hXW⟩ := G.adm v (J.comap starInverseHom) (hJ.preimage continuous_outerInvolution)
    refine ⟨X.map (WhittakerDualMap n v), inferInstance, fun W hW hJW => ?_⟩
    obtain ⟨W', hW', rfl⟩ := mem_dualFunctionSpace_iff.1 hW
    refine ⟨W', hXW W' hW' fun j hj => dualWhittakerFunction_injective ?_, rfl⟩
    rw [dualWhittakerFunction_rightTranslate]
    exact hJW (stU j) hj
  rightTranslate_mem v W hW a := by
    obtain ⟨W', hW', rfl⟩ := mem_dualFunctionSpace_iff.1 hW
    rw [rightTranslate_dualU]
    exact mem_dualFunctionSpace_iff.2 ⟨_, G.rightTranslate_mem v W' hW' _, rfl⟩
end UnitaryWhittaker.DualWhittakerFunction₃
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace UnitaryWhittaker.GlobalInducedSections
open SymplecticTransfer UnitaryLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem generalLinearData (ψ : UnramifiedTraceCharacter E) (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (hn : 1 ≤ n) (hu : Unr E) (hc : AutomorphicRepresentationsGL.Cen π.1 0) (du : Bool) : GeneralLinearWhittakerData ψ π du := by
  cases du
  · exact DualWhittakerFunction₃.generalLinearWhittakerData_false ψ π hn hu hc
  · exact DualWhittakerFunction₃.generalLinearWhittakerData_true (DualWhittakerFunction₃.generalLinearWhittakerData_false ψ π hn hu hc)
end UnitaryWhittaker.GlobalInducedSections
end
section
open NumberField Filter
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
theorem globalSection_holds : GlobalSectionObligation := by
  intro hB E _ _ _ n ψ m hU hn hP hs
  have hOK : ∀ v, UnitaryLift.IsUnramifiedAdditiveDatum (ψ.at v) := UnitaryLift.tOK E ψ hU
  have hI : ∀ v : V E, UnitaryLift.IwasawaProperties n v := fun v => UnitaryLift.iwasawaPropertiesAll_holds E n v (ψ.at v) hn (hOK v)
  obtain ⟨-, -, -, -, -, ⟨R, hR, hK⟩, -⟩ := hP
  have hKc : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) := (hB.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU).1
  refine ⟨fun v a b g => GlobalInducedSections.localHeight_equivariant_pos_invariant (hI v) a b g, fun y hy x hx => GlobalInducedSections.hH_mul_eq_mul_finprod_localHeight hI hs hy hx, fun π hc du => ?_⟩
  have G := GlobalInducedSections.generalLinearData ψ π hn hU hc du
  exact ⟨fun w => ⟨(RankinSelbergTheory.WhittakerModels.loc_spec π w).1.1, (RankinSelbergTheory.WhittakerModels.loc_spec π w).2.1, (GlobalInducedSections.flathE E n ψ π hn hc hOK).1 w⟩,
    (LocalHarmonicAnalysis.flathAll E n π).unr.mono fun w h => h _ (RankinSelbergTheory.WhittakerModels.loc_spec π w).1,
    fun FR fv hF hv => GlobalInducedSections.build G hs hI hKc hR hK hF hv,
    fun f hf => ⟨fun z => GlobalInducedSections.sec_inj G hf fun x => congrFun z x, GlobalInducedSections.split G hs hI hKc hR hK hf⟩⟩
end UnitaryWhittaker
end
end
