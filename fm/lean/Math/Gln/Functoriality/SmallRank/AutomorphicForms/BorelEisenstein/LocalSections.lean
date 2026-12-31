import Gln.Functoriality.SmallRank.AutomorphicForms.BorelEisenstein.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.ShintaniFormula
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
section
open NumberField Matrix Filter Topology MeasureTheory
open scoped TensorProduct
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BorelLocalSections
open SymplecticTransfer WhittakerFunctionals UnitaryWhittaker.B AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {v : Pl K}
abbrev BorelInducingData (χ : Fin m → Hecke K) (s : Fin m → ℂ) (v : Pl K) (i : Fin (borel m).r) : Rp (GLv ((borel m).B i) v) :=
  reidx (Fintype.equivFinOfCardEq (AutomorphicRepresentationsGL.Lc.card_borel i)) (((χ i).cusp.loc v).tw (s i))
theorem D_π (χ : Fin m → Hecke K) (s) (i : Fin (borel m).r) (l : GLv ((borel m).B i) v) :
    (BorelInducingData χ s v i).π l = (((‖l.val.det‖ : ℝ) : ℂ) ^ s i * ((χ i).loc v (Matrix.GeneralLinearGroup.det l) : ℂ)) • LinearMap.id := by
  set l' : GLv (Fin 1) v := Units.map (Matrix.reindexAlgEquiv (Fv K v) (Fv K v) (Fintype.equivFinOfCardEq (AutomorphicRepresentationsGL.Lc.card_borel i))).toMulEquiv.toMonoidHom l with hl
  have e : l'.val.det = l.val.det := Matrix.det_reindexAlgEquiv (Fv K v) (Fv K v) _ _
  have e' : Matrix.GeneralLinearGroup.det l' = Matrix.GeneralLinearGroup.det l := Units.ext e
  refine LinearMap.ext fun y => ?_
  have h2 : ((χ i).cusp.loc v).π l' y = ((χ i).loc v (Matrix.GeneralLinearGroup.det l) : ℂ) • y := by
    rw [← e']; exact (_root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.locChar K (χ i) v).1 l' y
  have h3 : (BorelInducingData χ s v i).π l y = ((‖l.val.det‖ : ℝ) : ℂ) ^ s i • ((χ i).cusp.loc v).π l' y := by rw [← e]; rfl
  exact h3.trans ((congrArg (fun w => ((‖l.val.det‖ : ℝ) : ℂ) ^ s i • w) h2).trans (smul_smul _ _ _))
theorem exists_e (χ : Fin m → Hecke K) (s) (v : Pl K) : Nonempty (∀ i, (BorelInducingData χ s v i).Y ≃ₗ[ℂ] ℂ) :=
  ⟨fun i => Classical.choice (_root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.locChar K (χ i) v).2.1⟩
def LineTensorEquiv {χ : Fin m → Hecke K} {s} (e : ∀ i, (BorelInducingData χ s v i).Y ≃ₗ[ℂ] ℂ) : (⨂[ℂ] i, (BorelInducingData χ s v i).Y) ≃ₗ[ℂ] ℂ :=
  (PiTensorProduct.congr e).trans (PiTensorProduct.constantBaseRingEquiv _ ℂ).toLinearEquiv
theorem chr {χ : Fin m → Hecke K} {s : Fin m → ℂ} {l} {p : GLv (Fin m) v} (h : (borel m).HasLeviComponent l p) {t : Fin m → (Fv K v)ˣ}
    (ht : ∀ i, p.val i i = (t i).val) :
    (∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ ((0 : Fin (borel m).r → ℂ) i + (borel m).rho i)) *
      ∏ i, (((‖(l i).val.det‖ : ℝ) : ℂ) ^ s i * ((χ i).loc v (Matrix.GeneralLinearGroup.det (l i)) : ℂ)) = cT χ s v t := by
  rw [← Finset.prod_mul_distrib, cT]
  refine Finset.prod_congr rfl fun i _ => ?_
  have d : Matrix.GeneralLinearGroup.det (l i) = t i := Units.ext (by
    show (l i).val.det = _
    rw [det_eq_elem_of_subsingleton _ (⟨i, rfl⟩ : (borel m).B i), ← h.2, ht i])
  have d' : (l i).val.det = (t i).val := congrArg Units.val d
  have n0 : ((‖(t i).val‖ : ℝ) : ℂ) ≠ 0 := by simp
  rw [d, d', Pi.zero_apply, zero_add, show (borel m).rho i = rhoB m i from AutomorphicRepresentationsGL.Lc.rho_borel i, Complex.cpow_add _ _ n0]
  ring
variable {χ : Fin m → Hecke K} {s : Fin m → ℂ} (e : ∀ i, (BorelInducingData χ s v i).Y ≃ₗ[ℂ] ℂ)
theorem Xi_map (l : ∀ i, GLv ((borel m).B i) v) (y) : LineTensorEquiv e (PiTensorProduct.map (fun i => (BorelInducingData χ s v i).π (l i)) y) =
    (∏ i, (((‖(l i).val.det‖ : ℝ) : ℂ) ^ s i * ((χ i).loc v (Matrix.GeneralLinearGroup.det (l i)) : ℂ))) * LineTensorEquiv e y := by
  rw [_root_.RankinSelbergTheory.EisensteinWhittakerGL2.map_scal _ _ fun i => D_π χ s i (l i), map_smul, smul_eq_mul]
def Th : (GLv (Fin m) v → ⨂[ℂ] i, (BorelInducingData χ s v i).Y) →ₗ[ℂ] (GLv (Fin m) v → ℂ) where
  toFun f g := LineTensorEquiv e (f g)
  map_add' f f' := by funext g; simp
  map_smul' c f := by funext g; simp
def SectionOfScalarFunction (φ : GLv (Fin m) v → ℂ) (g : GLv (Fin m) v) : ⨂[ℂ] i, (BorelInducingData χ s v i).Y := (LineTensorEquiv e).symm (φ g)
theorem scalarFunctionOfSection_sectionOfScalarFunction (φ) : Th e (SectionOfScalarFunction e φ) = φ := by funext g; simp [Th, SectionOfScalarFunction]
theorem scalarFunctionOfSection_rightTranslate (g) (f) : Th e (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (Th e f) := rfl
theorem Th_mem {f} (hf : f ∈ AutomorphicComparison.ParabolicInducedSpace (borel m) (BorelInducingData χ s v) 0) : IsLocalBorelSection χ s v (Th e f) := by
  obtain ⟨fs, fe⟩ := AutomorphicComparison.mem_parabolicInducedSpace.1 hf
  refine ⟨fs.comp (LineTensorEquiv e), fun b t g hb ht => ?_⟩
  obtain ⟨l, hl⟩ := (borel m).exists_hasLeviComponent (p := b) fun a c h => hb h
  show LineTensorEquiv e (f (b * g)) = cT χ s v t * LineTensorEquiv e (f g)
  rw [fe l b g hl, map_smul, Xi_map, smul_eq_mul, ← mul_assoc, chr hl ht]
theorem sectionOfScalarFunction_mem_induced {φ} (hφ : IsLocalBorelSection χ s v φ) : SectionOfScalarFunction e φ ∈ AutomorphicComparison.ParabolicInducedSpace (borel m) (BorelInducingData χ s v) 0 := by
  refine AutomorphicComparison.mem_parabolicInducedSpace.2 ⟨hφ.1.comp (LineTensorEquiv e).symm, fun l p g hl => ?_⟩
  have ne : ∀ i, p.val i i ≠ 0 := diag_ne (fun a c h => hl.1 a c h)
  set t : Fin m → (Fv K v)ˣ := fun i => Units.mk0 _ (ne i) with ht
  apply (LineTensorEquiv e).injective
  rw [map_smul, Xi_map, smul_eq_mul, ← mul_assoc, chr hl (t := t) fun i => rfl]
  simp only [SectionOfScalarFunction, LinearEquiv.apply_symm_apply]
  exact hφ.2 p t g (fun a c h => hl.1 a c h) fun i => rfl
end UnitaryWhittaker.BorelLocalSections
namespace UnitaryWhittaker.BorelLocalSections
open SymplecticTransfer WhittakerFunctionals UnitaryWhittaker.B AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {v : Pl K}
theorem jacquetIntegral_mem_whittakerModel {χ : Fin m → Hecke K} {s : Fin m → ℂ} {c : ℝ} (hc : (StrataVolumeExponent m : ℝ) + 2 ≤ c + 1) (c0 : 0 ≤ c + 1)
    (hU : ∀ i, UHe (χ i)) (hs : InShiftedDominantCone c s) {f : GLv (Fin m) v → ℂ} (hf : IsLocalBorelSection χ s v f) :
    UnitaryWhittaker.B.LocalJacquetIntegral v f ∈ Wh (LocalBorelInduction χ s v) (psi v)⁻¹ := by
  obtain ⟨e⟩ := exists_e χ s v
  have ii : ∀ {φ}, IsLocalBorelSection χ s v φ → Integrable (fun u : LocalUnipotentSubgroup m v => φ (Jn m _ * u.1 * 1) * (psi v (supA u.1.val) : ℂ)) (νN m v) :=
    fun {φ} h => int_psi h.1 (int_g hc c0 hU hs h 1)
  let Λ : (LocalBorelInduction χ s v).Y →ₗ[ℂ] ℂ :=
    { toFun := fun y => UnitaryWhittaker.B.LocalJacquetIntegral v (Th e y.1) 1
      map_add' := fun y y' => by
        have a := ii (Th_mem e y.2)
        have b := ii (Th_mem e y'.2)
        rw [UnitaryWhittaker.B.LocalJacquetIntegral, UnitaryWhittaker.B.LocalJacquetIntegral, UnitaryWhittaker.B.LocalJacquetIntegral, ← integral_add a b]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        show Th e (y.1 + y'.1) _ * _ = _
        rw [map_add, Pi.add_apply, add_mul]
      map_smul' := fun a y => by
        rw [UnitaryWhittaker.B.LocalJacquetIntegral, UnitaryWhittaker.B.LocalJacquetIntegral, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        show Th e (a • y.1) _ * _ = _
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  refine ⟨Λ, fun u hu y => ?_, ⟨SectionOfScalarFunction e f, sectionOfScalarFunction_mem_induced e hf⟩, funext fun g => ?_⟩
  · show UnitaryWhittaker.B.LocalJacquetIntegral v (Th e (SymplecticTransfer.rt u y.1)) 1 = _ * UnitaryWhittaker.B.LocalJacquetIntegral v (Th e y.1) 1
    rw [scalarFunctionOfSection_rightTranslate, JL_rt_apply, one_mul, ← mul_one u, JL_whittaker_equivariant _ hu, mul_one]
  · show _ = UnitaryWhittaker.B.LocalJacquetIntegral v (Th e (SymplecticTransfer.rt g (SectionOfScalarFunction e f))) 1
    rw [scalarFunctionOfSection_rightTranslate, JL_rt_apply, scalarFunctionOfSection_sectionOfScalarFunction, one_mul]
end UnitaryWhittaker.BorelLocalSections
end
end
section
open NumberField Matrix Filter Topology MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BorelLocalSections
open SymplecticTransfer WhittakerFunctionals UnitaryWhittaker.B AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory LocalHarmonicAnalysis.Sph
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {v : Pl K}
def yS (χ : Fin m → Hecke K) (s : Fin m → ℂ) (v : Pl K) (i : Fin m) : ℂ := ((χ i).loc v (unif v) : ℂ) * (qv v : ℂ) ^ (-s i)
def Unr (χ : Fin m → Hecke K) (v : Pl K) : Prop := ∀ i (x : (Fv K v)ˣ), ‖x.val‖ = 1 → (χ i).loc v x = 1
theorem satakeParameter_ne_zero (χ : Fin m → Hecke K) (s) (i) : yS χ s v i ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (by simp [Complex.cpow_eq_zero_iff, residueCard_ne_zero₄])
theorem sphericalSection_upperTriangular {χ : Fin m → Hecke K} {s} (hu : Unr χ v) {p : GLv (Fin m) v} (hp : Up p) {t : Fin m → (Fv K v)ˣ}
    (ht : ∀ i, p.val i i = (t i).val) : iwasawaSphericalFunction (yS χ s v) p = cT χ s v t := by
  obtain ⟨u, μ, s', a, b, e, d⟩ := hp.dec
  have q0 : ((qv v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v
  rw [show iwasawaSphericalFunction _ p = _ from e ▸ isPhi_iwasawaSphericalFunction _ _ _ _ b a, δnh, Complex.ofReal_prod, ← Finset.prod_mul_distrib, cT]
  refine Finset.prod_congr rfl fun i _ => ?_
  have et : t i = unif v ^ μ i * s' i := Units.ext ((ht i).symm.trans (d i))
  have n1 : ‖(s' i).val‖ = 1 := diagonal_mem_integralGL_iff.1 b i
  have nt : ‖(t i).val‖ = qv v ^ (-μ i) := by rw [et, Units.val_mul, norm_mul, n1, mul_one, norm_unif_zpow]
  have ct : ((χ i).loc v (t i) : ℂ) = ((χ i).loc v (unif v) : ℂ) ^ μ i := by
    rw [et, map_mul, hu i _ n1, mul_one, map_zpow, Units.val_zpow_eq_zpow_val]
  have e' : (((qv v : ℝ) : ℂ) ^ (s i + rhoB m i)) ^ (-μ i) =
      ↑(qv v ^ (-(((m : ℝ) - 1) / 2 - i) * ↑(μ i))) * ((qv v : ℂ) ^ (-s i)) ^ μ i := by
    rw [Complex.ofReal_cpow (residueCard_pos₃ v).le, ← Complex.cpow_int_mul, ← Complex.cpow_int_mul, ← Complex.cpow_add _ _ q0, rhoB]
    congr 1; push_cast; ring
  rw [ct, nt, LA.zpow_cpow, e', yS, mul_zpow]
  ring
theorem sph_sec {χ : Fin m → Hecke K} {s} (hu : Unr χ v) : IsLocalBorelSection χ s v (iwasawaSphericalFunction (yS χ s v)) :=
  ⟨smooth_iff_exists_open_subgroup.2 ⟨IntegralGLSubgroup v (Fin m), integralGLSubgroup_open, fun k hk => funext fun g => (isPhi_iwasawaSphericalFunction _).right k hk g⟩, fun b t g hb ht => by
    rw [iwasawaSphericalFunction_upper_mul (satakeParameter_ne_zero χ s) (fun a c h => hb h) g, sphericalSection_upperTriangular hu (fun a c h => hb h) ht]; rfl⟩
theorem Pi_sec {χ : Fin m → Hecke K} {s} (hu : Unr χ v) (e₂ : (_root_.RankinSelbergTheory.EisensteinWhittakerGL2.tF m v).Y ≃ₗ[ℂ] ℂ) {z}
    (hz : (_root_.RankinSelbergTheory.EisensteinWhittakerGL2.tF m v).y (fun _ => 1) z = yS χ s v) {ξ} (hξ : ξ ∈ (_root_.RankinSelbergTheory.EisensteinWhittakerGL2.tF m v).InducedFamilySpace z) : IsLocalBorelSection χ s v (e₂ ∘ ξ) := by
  obtain ⟨a, b⟩ := (mem_Pi' (_root_.RankinSelbergTheory.EisensteinWhittakerGL2.unr_tF m) (_root_.RankinSelbergTheory.EisensteinWhittakerGL2.trivialFamily_isSatake_one m)).1 hξ
  refine ⟨a.comp e₂, fun p t g hp ht => ?_⟩
  show e₂ (ξ (p * g)) = cT χ s v t * e₂ (ξ g)
  rw [b p (fun a c h => hp h) g, map_smul, hz, sphericalSection_upperTriangular hu (fun a c h => hp h) ht, smul_eq_mul]
theorem exists_z (χ : Fin m → Hecke K) (s) : ∃ z, (_root_.RankinSelbergTheory.EisensteinWhittakerGL2.tF m v).y (fun _ => 1) z = yS χ s v := by
  choose w hw using fun i => exists_log v (satakeParameter_ne_zero (v := v) χ s i)
  exact ⟨fun i : Fin m => -w i, (_root_.RankinSelbergTheory.EisensteinWhittakerGL2.tF_y_one_eq_cpow_neg m (fun i : Fin m => -w i)).trans (funext fun a => by
    simp only [neg_neg]; exact hw a)⟩
theorem jacquetIntegral_spherical_eq_casselmanShalika {χ : Fin m → Hecke K} {s} {c : ℝ} (hc : (StrataVolumeExponent m : ℝ) + 2 ≤ c + 1) (c0 : 0 ≤ c + 1) (hU : ∀ i, UHe (χ i))
    (hs : InShiftedDominantCone c s) (hu : Unr χ v) (hψ : Unram v (psi v)⁻¹) {W} (hW : IsCasselmanShalika (psi v)⁻¹ (yS χ s v) W) (a : GLv (Fin m) v) :
    UnitaryWhittaker.B.LocalJacquetIntegral v (iwasawaSphericalFunction (yS χ s v)) a = UnitaryWhittaker.B.LocalJacquetIntegral v (iwasawaSphericalFunction (yS χ s v)) 1 * W a := by
  obtain ⟨z, hz⟩ := exists_z (v := v) χ s
  obtain ⟨e₂⟩ := exists_equiv (𝔣 := _root_.RankinSelbergTheory.EisensteinWhittakerGL2.tF m v) Function.injective_id
  have ii : ∀ {φ}, IsLocalBorelSection χ s v φ → Integrable (fun u : LocalUnipotentSubgroup m v => φ (Jn m _ * u.1 * 1) * (psi v (supA u.1.val) : ℂ)) (νN m v) :=
    fun {φ} h => int_psi h.1 (int_g hc c0 hU hs h 1)
  let P := (_root_.RankinSelbergTheory.EisensteinWhittakerGL2.tF m v).InducedFamilySpace z
  let Λ₀ : P →ₗ[ℂ] ℂ :=
    { toFun := fun ξ => UnitaryWhittaker.B.LocalJacquetIntegral v (e₂ ∘ ξ.1) 1
      map_add' := fun y y' => by
        have a := ii (Pi_sec hu e₂ hz y.2)
        have b := ii (Pi_sec hu e₂ hz y'.2)
        rw [UnitaryWhittaker.B.LocalJacquetIntegral, UnitaryWhittaker.B.LocalJacquetIntegral, UnitaryWhittaker.B.LocalJacquetIntegral, ← integral_add a b]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        show e₂ ((y.1 + y'.1) _) * _ = _
        rw [Pi.add_apply, map_add, add_mul]; rfl
      map_smul' := fun a y => by
        rw [UnitaryWhittaker.B.LocalJacquetIntegral, UnitaryWhittaker.B.LocalJacquetIntegral, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        show e₂ ((a • y.1) _) * _ = _
        rw [Pi.smul_apply, map_smul, smul_eq_mul, mul_assoc]; rfl }
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend Λ₀
  have hE : ∀ ξ (h : ξ ∈ P), Λ ξ = UnitaryWhittaker.B.LocalJacquetIntegral v (e₂ ∘ ξ) 1 := fun ξ h => LinearMap.congr_fun hΛ ⟨ξ, h⟩
  have wh : (_root_.RankinSelbergTheory.EisensteinWhittakerGL2.tF m v).IsWhittakerFunctional₂ (psi v)⁻¹ z Λ := fun u hu ξ hξ => by
    rw [hE _ ((_root_.RankinSelbergTheory.EisensteinWhittakerGL2.tF m v).isRightInvariantSpace_inducedFamilySpace z u ξ hξ), hE _ hξ, show e₂ ∘ SymplecticTransfer.rt u ξ = SymplecticTransfer.rt u (e₂ ∘ ξ) from rfl, JL_rt_apply, one_mul,
      ← mul_one u, JL_whittaker_equivariant _ hu, mul_one]
  have hW' : IsCasselmanShalika (psi v)⁻¹ ((_root_.RankinSelbergTheory.EisensteinWhittakerGL2.tF m v).y (fun _ => 1) z) W := hz ▸ hW
  have key := cs_fam e₂ hψ (_root_.RankinSelbergTheory.EisensteinWhittakerGL2.unr_tF m) (_root_.RankinSelbergTheory.EisensteinWhittakerGL2.trivialFamily_isSatake_one m) wh hW' a
  have hU' := _root_.RankinSelbergTheory.EisensteinWhittakerGL2.unr_tF (v := v) m
  have hχ' := _root_.RankinSelbergTheory.EisensteinWhittakerGL2.trivialFamily_isSatake_one (v := v) m
  set ξ₀ := ofL e₂ _ (fE (Φy_L (y_ne hU'.1 hχ' z)) 0) with hξ₀
  have mξ : ξ₀ ∈ P := ofL_mem_Pi e₂ hU' hχ' _
  have ef : e₂ ∘ ξ₀ = iwasawaSphericalFunction (yS χ s v) := funext fun g => by
    simp only [Function.comp, hξ₀, ofL_apply₂, LinearEquiv.apply_symm_apply, auxFamily_zero, Φy, longestElement_mul_longestElement_mul]
    rw [hz]
  rw [hE _ ((_root_.RankinSelbergTheory.EisensteinWhittakerGL2.tF m v).isRightInvariantSpace_inducedFamilySpace z a ξ₀ mξ), hE _ mξ, show e₂ ∘ SymplecticTransfer.rt a ξ₀ = SymplecticTransfer.rt a (e₂ ∘ ξ₀) from rfl, JL_rt_apply, one_mul, ef] at key
  exact key
theorem one_tail {χ : Fin m → Hecke K} {s} {c : ℝ} {f : GLv (Fin m) v → ℂ} (hc : (StrataVolumeExponent m : ℝ) + 2 ≤ c + 1) (c0 : 0 ≤ c + 1)
    (hU : ∀ i, UHe (χ i)) (hs : InShiftedDominantCone c s) (hf : IsLocalBorelSection χ s v f) (f1 : ∀ k ∈ IntegralGLSubgroup v (Fin m), f k = 1) :
    ∫⁻ u in {u : LocalUnipotentSubgroup m v | u.1 ∉ IntegralGLSubgroup v (Fin m)}, ‖f (Jn m _ * u.1)‖ₑ ∂νN m v ≤ ENNReal.ofReal (2 * qv v ^ (-2 : ℝ)) := by
  have := lint_tail hc c0 hU hs hf zero_le_one (fun k hk => by rw [f1 k hk, norm_one])
  rwa [one_mul] at this
theorem tail_int {χ : Fin m → Hecke K} {s} {c : ℝ} {f : GLv (Fin m) v → ℂ} (hc : (StrataVolumeExponent m : ℝ) + 2 ≤ c + 1) (c0 : 0 ≤ c + 1)
    (hU : ∀ i, UHe (χ i)) (hs : InShiftedDominantCone c s) (hf : IsLocalBorelSection χ s v f) (f1 : ∀ k ∈ IntegralGLSubgroup v (Fin m), f k = 1) :
    ∫ u : {u : LocalUnipotentSubgroup m v | u.1 ∉ IntegralGLSubgroup v (Fin m)}, ‖f (Jn m _ * u.1.1)‖ ∂(νN m v).comap Subtype.val ≤ 2 * qv v ^ (-2 : ℝ) := by
  have mS : MeasurableSet {u : LocalUnipotentSubgroup m v | u.1 ∉ IntegralGLSubgroup v (Fin m)} := mK.compl
  have ct : Continuous fun u : LocalUnipotentSubgroup m v => f (Jn m _ * u.1) := by simpa using cont_sec hf.1 1
  rw [integral_subtype_comap mS (fun u : LocalUnipotentSubgroup m v => ‖f (Jn m _ * u.1)‖),
    integral_norm_eq_lintegral_enorm ct.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by have := residueCard_pos₃ v; positivity) (one_tail hc c0 hU hs hf f1)
theorem JL_one_ne_zero_of_unramified {χ : Fin m → Hecke K} {s} {c : ℝ} {f : GLv (Fin m) v → ℂ} (hc : (StrataVolumeExponent m : ℝ) + 2 ≤ c + 1) (c0 : 0 ≤ c + 1)
    (hU : ∀ i, UHe (χ i)) (hs : InShiftedDominantCone c s) (hf : IsLocalBorelSection χ s v f) (f1 : ∀ k ∈ IntegralGLSubgroup v (Fin m), f k = 1) (hψ : Unram v (psi v)) :
    UnitaryWhittaker.B.LocalJacquetIntegral v f 1 ≠ 0 := by
  have hi := int_psi hf.1 (int_g hc c0 hU hs hf 1)
  have e := integral_add_compl (mK (m := m) (v := v)) hi
  have e1 : ∫ u in {u : LocalUnipotentSubgroup m v | u.1 ∈ IntegralGLSubgroup v (Fin m)}, f (Jn m _ * u.1 * 1) * (psi v (supA u.1.val) : ℂ) ∂νN m v = 1 := by
    rw [setIntegral_congr_fun (g := fun _ => (1 : ℂ)) mK fun u hu => ?_]
    · rw [setIntegral_const, Measure.real, νN_K]; simp
    · have hk : Jn m (Fv K v) * u.1 * 1 ∈ IntegralGLSubgroup v (Fin m) := by simpa using mul_mem Jn_mem_integralGL hu
      rw [f1 _ hk, hψ.1 _ (LocalHarmonicAnalysis.GelfandKazhdan.norm_superdiagonalSum_le_one fun a b _ => (mem_integralGLSubgroup.1 hu).1 a b)]; simp
  set R := ∫ u in {u : LocalUnipotentSubgroup m v | u.1 ∈ IntegralGLSubgroup v (Fin m)}ᶜ, f (Jn m _ * u.1 * 1) * (psi v (supA u.1.val) : ℂ) ∂νN m v with hR
  have b1 : ‖R‖ₑ ≤ ENNReal.ofReal (2 * qv v ^ (-2 : ℝ)) := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (le_of_eq ?_) (one_tail hc c0 hU hs hf f1))
    refine lintegral_congr fun u => ?_
    rw [enorm_mul, mul_one, show ‖((psi v (supA u.1.val) : Circle) : ℂ)‖ₑ = 1 by
      rw [← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one], mul_one]
  have q2 := two_le_residueCard₈ v
  have q0 : 0 < qv v := by linarith
  have b2 : qv v ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg q0.le, Real.rpow_two, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have b3 : ‖R‖ ≤ 1 / 2 := by
    rw [← ofReal_norm] at b1
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 b1
    linarith
  intro z
  have e2 : (1 : ℂ) + R = 0 := by
    rw [e1] at e
    rw [e]; simpa [UnitaryWhittaker.B.LocalJacquetIntegral] using z
  have : R = -1 := by linear_combination e2
  rw [this, norm_neg, norm_one] at b3
  norm_num at b3
end UnitaryWhittaker.BorelLocalSections
end
end
section
open NumberField Matrix Filter Topology MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BorelLocalSections
open SymplecticTransfer WhittakerFunctionals UnitaryWhittaker.B AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory LocalHarmonicAnalysis.Sph
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem unr_ev (h : Hecke K) : ∀ᶠ v : Pl K in cofinite, ∀ x : (Fv K v)ˣ, ‖x.val‖ = 1 → h.loc v x = 1 := by
  let c : (FiniteAdeles₄ K)ˣ →* ℂˣ := h.χ.comp (MonoidHom.inr _ _)
  have hc : Continuous c := h.cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨S, hS⟩ := _root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.ker_S c hc
  have uc : ∀ v x, c (_root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.localToFiniteIdele v x) = h.loc v x := fun v x => by rw [h.loc_apply]; rfl
  filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv x hx
  rw [← uc]
  refine hS _ ⟨mem_integralFiniteAdeleUnits_iff.2 fun w => ?_, fun w hw => ?_⟩
  · by_cases e : w = v
    · subst e; rw [← _root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.unitComponent_val, _root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.unitComponent_localInclusion]; exact hx
    · rw [← _root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.unitComponent_val, _root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.unitComponent_localInclusion_of_ne e]; simp
  · have e : w ≠ v := fun e => hv (e ▸ hw)
    rw [← _root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.unitComponent_val, _root_.RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.unitComponent_localInclusion_of_ne e]; rfl
end UnitaryWhittaker.BorelLocalSections
namespace UnitaryWhittaker.B
open SymplecticTransfer WhittakerFunctionals AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory LocalHarmonicAnalysis.Sph UnitaryWhittaker.BorelLocalSections
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
theorem e2 : E2 := by
  intro K _ _ m hm
  have hc : (StrataVolumeExponent m : ℝ) + 2 ≤ (|(StrataVolumeExponent m : ℝ)| + 1) + 1 := by linarith [le_abs_self (StrataVolumeExponent m : ℝ)]
  have c0 : 0 ≤ (|(StrataVolumeExponent m : ℝ)| + 1) + 1 := by positivity
  refine ⟨|(StrataVolumeExponent m : ℝ)| + 1, fun χ s hU hs => ?_⟩
  classical
  let P : Pl K → Prop := fun v => Unr χ v ∧ Unram v (psi v)
  have ev : ∀ᶠ v in cofinite, P v :=
    Filter.Eventually.and (Filter.eventually_all.2 fun i => unr_ev (χ i)) LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram
  choose r r0 rH rψ using fun v => exists_r χ v
  let f : ∀ v : Pl K, GLv (Fin m) v → ℂ := fun v => if P v then iwasawaSphericalFunction (yS χ s v) else fS χ s v (r v)
  have fP : ∀ v, P v → f v = iwasawaSphericalFunction (yS χ s v) := fun v h => if_pos h
  have fN : ∀ v, ¬ P v → f v = fS χ s v (r v) := fun v h => if_neg h
  have sec : ∀ v, IsLocalBorelSection χ s v (f v) := fun v => by
    by_cases h : P v
    · rw [fP v h]; exact sph_sec h.1
    · rw [fN v h]; exact fS_sec (r0 v) (rH v)
  have K1 : ∀ v, P v → ∀ k ∈ IntegralGLSubgroup v (Fin m), f v k = 1 := fun v h k hk => by rw [fP v h]; exact iwasawaSphericalFunction_of_integral hk
  have ne : ∀ v, UnitaryWhittaker.B.LocalJacquetIntegral v (f v) 1 ≠ 0 := fun v => by
    by_cases h : P v
    · exact JL_one_ne_zero_of_unramified hc c0 hU hs (sec v) (K1 v h) h.2
    · rw [fN v h]; exact JL_fS_one_ne_zero (r0 v) (rH v) (rψ v)
  refine ⟨f, fun v => ⟨sec v, fun g => int_g hc c0 hU hs (sec v) g, jacquetIntegral_mem_whittakerModel hc c0 hU hs (sec v), ne v,
    (fSmooth_JL (sec v).1).isLocallyConstant.continuous⟩, 2, ev.mono fun v hv => ⟨K1 v hv, tail_int hc c0 hU hs (sec v) (K1 v hv), ?_⟩⟩
  obtain ⟨W, hW⟩ := exists_isCasselmanShalika (_root_.RankinSelbergTheory.unram_inv hv.2) (yS χ s v)
  have key := jacquetIntegral_spherical_eq_casselmanShalika hc c0 hU hs hv.1 (_root_.RankinSelbergTheory.unram_inv hv.2) hW
  rw [← fP v hv] at key
  have : (fun g => UnitaryWhittaker.B.LocalJacquetIntegral v (f v) g / UnitaryWhittaker.B.LocalJacquetIntegral v (f v) 1) = W := funext fun g => by
    rw [key g, mul_div_cancel_left₀ _ (ne v)]
  rw [this]
  exact hW
end UnitaryWhittaker.B
end
end
