import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.TwistsAndNonvanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
open NumberField Matrix Filter Topology
open scoped ContDiff Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.CuspWhittakerInjectivity
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc RankinSelbergTheory
open SymplecticTransfer (rt)
section loc
variable {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] {V : Submodule ℂ (H → ℂ)} {j : GL (Fin 1) 𝕜 →* H}
theorem gl1 (x : GL (Fin 1) 𝕜) : x = GeneralLinearGroup.scalar _ (GeneralLinearGroup.det x) := Units.ext (by
  ext a b
  obtain rfl := Subsingleton.elim a 0
  obtain rfl := Subsingleton.elim b 0
  simp [GeneralLinearGroup.scalar])
theorem exists_quasiCharacter_det_realisation (c : 𝕜 →* ℂ) (s : ContDiffOn ℝ ∞ c {x | x ≠ 0}) (C : H →* ℂ) (hj : ∀ g, C (j g) = c g.val.det)
    (hC : (C : H → ℂ) ∈ V) : ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => (c : 𝕜 → ℂ)), IsGK P ∧ Maps j P V := by
  have fs : ∀ f ∈ Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => (c : 𝕜 → ℂ)), ∀ x g, f (g * x) = c x.val.det * f g := fun f hf x g => by
    conv_lhs => rw [gl1 x]
    rw [RankinSelbergTheory.CuspFormTwists.sc1 hf]
    rfl
  let T : (GL (Fin 1) 𝕜 → ℂ) →ₗ[ℂ] (H → ℂ) := (LinearMap.proj 1).smulRight (C : H → ℂ)
  have Ta : ∀ f g, T f g = f 1 * C g := fun _ _ => rfl
  refine ⟨_, le_rfl, isGK_span_prin, T, fun f hf => ⟨Submodule.smul_mem _ _ hC, fun k hk => funext fun g => ?_, fun X g => ?_⟩,
    charCompDet c, Submodule.subset_span ⟨smoothG_cdet s, ?_, fun b g hb => ?_⟩, ?_⟩
  · show f (1 * k) * C g = f 1 * C (g * j k)
    rw [fs f hf k 1, map_mul, hj]; ring
  · have e : (fun t : ℝ => T f (g * j (matrixExpGL X t))) = fun t => f (1 * matrixExpGL X t) * C g := funext fun t => by
      rw [Ta, map_mul, hj, fs f hf _ 1]; ring
    rw [e]
    exact (hasDerivAt_lD_of_smoothG (isGK_span_prin f hf).1 X 1).mul_const (C g)
  · refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {(charCompDet c : GL (Fin 1) 𝕜 → ℂ)}) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨c k.val.det, funext fun g => ?_⟩
    show c k.val.det * charCompDet c g = charCompDet c (g * k)
    rw [map_mul, cdet_apply_eq_det c k]; ring
  · have : rhoB 1 0 = 0 := by simp [rhoB]
    simp [this, cdet_apply_eq_det, Matrix.mul_apply]
  · intro e
    have := congrFun e 1
    simp [T] at this
end loc
variable {K : Type} [Field K] [NumberField K] {χ : Hecke K} {e : RP K → ℕ} {u : RP K → ℂ} {l : CP K → ℤ} {z : CP K → ℂ}
theorem realQuasiCharacter_one (e u) : chR e u 1 = 1 := by rw [← realCharHom_apply, map_one]
theorem complexQuasiCharacter_one (k u) : chC k u 1 = 1 := (complexCharHom k u).map_one
theorem re_eq (h : HasHeckeInfinityType χ e u l z) (w) (y : ℝˣ) : (χ.re w y : ℂ) = chR (e w) (u w) y := by
  have := h (Pi.mulSingle w y, 1)
  refine this.trans ?_
  rw [Finset.prod_eq_single w (fun b _ hb => by simp [Pi.mulSingle_eq_of_ne hb, realQuasiCharacter_one]) (by simp)]
  simp [complexQuasiCharacter_one]
theorem co_eq (h : HasHeckeInfinityType χ e u l z) (w) (y : ℂˣ) : (χ.co w y : ℂ) = chC (l w) (z w) y := by
  have := h (1, Pi.mulSingle w y)
  refine this.trans ?_
  rw [Finset.prod_eq_single w (fun b _ hb => by simp [Pi.mulSingle_eq_of_ne hb, complexQuasiCharacter_one]) (by simp)]
  simp [realQuasiCharacter_one]
theorem complexQuasiCharacter_exp (k : ℤ) (v : ℂ) (t : ℝ) : chC k v (Complex.exp t) = Complex.exp (t * (2 * v)) := by
  have n : ‖Complex.exp t‖ = Real.exp t := by rw [Complex.norm_exp]; simp
  have p := Real.exp_pos t
  have c : Complex.exp t = (Real.exp t : ℝ) := by push_cast; rfl
  have c0 : ((Real.exp t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [chC, n, c, div_self c0, _root_.one_zpow, one_mul, Complex.cpow_def_of_ne_zero c0, ← Complex.ofReal_log p.le, Real.log_exp]
theorem heckeCharacter_aI_eq_exp (h : HasHeckeInfinityType χ e u l z) (t : ℝ) : (χ.χ (aI t) : ℂ) = Complex.exp ((∑ w, u w + ∑ w, 2 * z w) * t) := by
  refine (h (aI t).1).trans ?_
  simp only [aI, Units.val_mk0, AutomorphicRepresentationsGL.CM.realChar_exp, complexQuasiCharacter_exp]
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, add_mul, Finset.sum_mul, Finset.sum_mul]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem hInd : HeckeCharacterCuspInduced := fun K _ _ χ e u l z hU hI => by
  refine ⟨⟨∑ w, u w + ∑ w, 2 * z w, ?_, fun φ hφ t g => ?_⟩, fun w => ?_, fun w => ?_⟩
  · have := hU (aI 1)
    rw [heckeCharacter_aI_eq_exp hI, Complex.norm_exp] at this
    simpa using this
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hφ
    simp only [Pi.smul_apply, smul_eq_mul, AutomorphicRepresentationsGL.adelicDet_mul, adelicDet_adelicScalar_fin_one, map_mul, Units.val_mul, heckeCharacter_aI_eq_exp hI]
    ring
  · have := exists_quasiCharacter_det_realisation (j := jR w) (V := χ.cusp.1) (realCharHom (e w) (u w)) (contDiffOn_realCharHom _ _) (RankinSelbergTheory.CuspFormTwists.cH χ) (fun g => by
      rw [RankinSelbergTheory.CuspFormTwists.cH_jR, realCharHom_apply]
      exact (congrArg Units.val rfl).trans (re_eq hI w _)) (Submodule.subset_span rfl)
    simpa only [show (⇑(realCharHom (e w) (u w))) = chR (e w) (u w) from funext fun x => realCharHom_apply _ _ _] using this
  · exact exists_quasiCharacter_det_realisation (j := jC w) (V := χ.cusp.1) (complexCharHom (l w) (z w)) (contDiffOn_complexCharHom _ _) (RankinSelbergTheory.CuspFormTwists.cH χ) (fun g => by
      rw [RankinSelbergTheory.CuspFormTwists.cH_jC]
      exact co_eq hI w _) (Submodule.subset_span rfl)
end ArchimedeanWhittakerTheory.CuspWhittakerInjectivity
