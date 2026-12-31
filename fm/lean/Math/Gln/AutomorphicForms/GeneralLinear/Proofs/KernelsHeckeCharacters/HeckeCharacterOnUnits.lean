import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.LocalCharacterExtension
import Gln.AutomorphicForms.GeneralLinear.Proofs.KernelsHeckeCharacters.IdeleNormTwist

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterExtension₅
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.KernelsHeckeCharacters
open GeneralLinearForms.Proofs₂.IsobaricIdeleOrder (ord cp ord_mul)
open GeneralLinearForms.Proofs₂.CharacterExtension₂
open GeneralLinearForms.Proofs₂.IdeleNormTwist
open GeneralLinearForms.Proofs₂.CuspFormsOnGL1 (localCharacter_mul₅ cu_zpow_eq_zpow val_one)

variable {k : Type} [Field k] [NumberField k]

def lv (a : (Ad k)ˣ) : InfinitePlace k → ℝ := fun w => Real.log (mixedEmbedding.normAtPlace w (pinf (a : Ad k)))

theorem normAtPlace_pinf_ne_zero (a : (Ad k)ˣ) (w : InfinitePlace k) : mixedEmbedding.normAtPlace w (pinf (a : Ad k)) ≠ 0 := by
  intro h
  have h1 : mixedEmbedding.normAtPlace w (pinf (a : Ad k)) * mixedEmbedding.normAtPlace w (pinf ((a⁻¹ : (Ad k)ˣ) : Ad k)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

theorem logEmbedding_idele_mul (a b : (Ad k)ˣ) : lv (a * b) = lv a + lv b := by
  funext w
  show Real.log _ = Real.log _ + Real.log _
  rw [Units.val_mul, map_mul, map_mul, Real.log_mul (normAtPlace_pinf_ne_zero a w) (normAtPlace_pinf_ne_zero b w)]

theorem logEmbedding_idele_one : lv (1 : (Ad k)ˣ) = 0 := by
  funext w
  show Real.log _ = 0
  rw [Units.val_one, map_one, map_one, Real.log_one]

theorem logEmbedding_idele_eq_zero_of_infinite_eq_one (a : (Ad k)ˣ) (h : pinf (a : Ad k) = 1) : lv a = 0 := by
  funext w
  show Real.log _ = 0
  rw [h, map_one, Real.log_one]

theorem continuous_logEmbedding_idele (hb : AdeleComponentProperties k) : Continuous (lv (k := k)) := by
  refine continuous_pi fun w => ?_
  exact Continuous.log ((mixedEmbedding.continuous_normAtPlace w).comp (hb.cont.1.comp Units.continuous_val)) fun a => normAtPlace_pinf_ne_zero a w

theorem lv_algebraMap_eq_logAbsInfinitePlaces (hb : AdeleComponentProperties k) (y : kˣ) : lv (Units.map (algebraMap k (Ad k)).toMonoidHom y) = logAbsInfinitePlaces (y : k) := by
  funext w
  show Real.log (mixedEmbedding.normAtPlace w (pinf (algebraMap k (Ad k) (y : k)))) = Real.log (w (y : k))
  rw [(hb.alg _).1, mixedEmbedding.normAtPlace_apply]

def ArchimedeanCharacter₃ (L : (InfinitePlace k → ℝ) →ₗ[ℝ] ℝ) : (Ad k)ˣ →* Circle where
  toFun a := Circle.exp (L (lv a))
  map_one' := by rw [logEmbedding_idele_one, map_zero, Circle.exp_zero]
  map_mul' a b := by rw [logEmbedding_idele_mul, map_add, Circle.exp_add]

theorem coe_Ei_eq_exp (L : (InfinitePlace k → ℝ) →ₗ[ℝ] ℝ) (a : (Ad k)ˣ) : ((ArchimedeanCharacter₃ L a : Circle) : ℂ) = exp (I * L (lv a)) := by
  show ((Circle.exp (L (lv a)) : Circle) : ℂ) = _
  rw [Circle.coe_exp, mul_comm]

theorem continuous_Ei (hb : AdeleComponentProperties k) (L : (InfinitePlace k → ℝ) →ₗ[ℝ] ℝ) : Continuous (ArchimedeanCharacter₃ L) :=
  Circle.exp.continuous.comp ((LinearMap.continuous_of_finiteDimensional L).comp (continuous_logEmbedding_idele hb))

theorem step0 (hb : AdeleComponentProperties k) (hX : UnitaryCharacterExtension₂) (v : Pl k) (ξ : (v.adicCompletion k)ˣ →* ℂˣ) (N : ℕ) (t : v.adicCompletion k) (T : Finset (Pl k))
    (L : (InfinitePlace k → ℝ) →ₗ[ℝ] ℝ)
    (hN : 0 < N) (hξ : ξ ^ N = 1) (t0 : t ≠ 0) (ht : ∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ξ x = 1) (hvT : v ∉ T)
    (hT : ∀ (x : k) (y : (v.adicCompletion k)ˣ), y.val = algebraMap k (v.adicCompletion k) x → SU ∅ x → (∀ u ∈ T, u.valuation k (x - 1) < 1) →
      ((ξ y : ℂˣ) : ℂ) * exp (I * L (logAbsInfinitePlaces x)) = 1) :
    ∃ χ : (Ad k)ˣ →* ℂ, IsChar χ ∧ ∀ x : (v.adicCompletion k)ˣ, Valued.v x.val = 1 → cu χ v x = ((ξ x : ℂˣ) : ℂ) := by
  have hcp : ∀ w : Pl k, Continuous fun a : (Ad k)ˣ => cp w (a : Ad k) :=
    fun w => (hb.cont.2.2 w).1.comp Units.continuous_val
  obtain ⟨g, hg, hgV⟩ := hX (Ad k)ˣ (U ∅ T) (Units.map (algebraMap k (Ad k)).toMonoidHom).range
    ((((xc ξ N hN hξ).comp (cpu v)) * ArchimedeanCharacter₃ L).comp (U ∅ T).subtype) (by
    rintro ⟨a, ha⟩ ⟨y, rfl⟩
    obtain ⟨h1, h2⟩ := isSUnit_and_valuation_sub_one_lt_of_mem ∅ T y ha
    apply Circle.ext
    show ((xc ξ N hN hξ (cpu v (Units.map (algebraMap k (Ad k)).toMonoidHom y)) * ArchimedeanCharacter₃ L (Units.map (algebraMap k (Ad k)).toMonoidHom y) : Circle) : ℂ) = 1
    rw [Circle.coe_mul, coe_xc_apply, coe_Ei_eq_exp, lv_algebraMap_eq_logAbsInfinitePlaces hb]
    exact hT (y : k) _ rfl h1 h2)
  have hgU : ∀ a (_ : a ∈ U ∅ T), g a = xc ξ N hN hξ (cpu v a) * ArchimedeanCharacter₃ L a := fun a ha => by
    rw [hg ⟨a, ha⟩]; rfl
  let W : Set (Ad k)ˣ := ({a | ∀ w, ord w a = 0} ∩ {a | ∀ w ∈ T, Valued.v (cp w (a : Ad k) - 1) < 1}) ∩ {a | ‖cp v (a : Ad k) - 1‖ < ‖t‖}
  have hgW : ∀ a ∈ W, g a = ArchimedeanCharacter₃ L a := fun a ha => by
    rw [hgU a ⟨fun w _ => ha.1.1 w, ha.1.2⟩]
    have : xc ξ N hN hξ (cpu v a) = 1 := by
      apply Circle.ext
      rw [coe_xc_apply, ht (cpu v a) (le_of_lt ha.2), Units.val_one, Circle.coe_one]
    rw [this, one_mul]
  have hWo : IsOpen W := by
    refine (GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.ord_open.inter ?_).inter ?_
    · simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset fun w _ => (isOpen_near w).preimage (hcp w)
    · exact isOpen_lt (continuous_norm.comp ((hcp v).sub continuous_const)) continuous_const
  have h1W : (1 : (Ad k)ˣ) ∈ W := ⟨⟨fun w => ord_one w, fun w _ => by simp⟩, by
    show ‖cp v ((1 : (Ad k)ˣ) : Ad k) - 1‖ < ‖t‖
    simpa using t0⟩
  have hgc : Continuous g := by
    refine continuous_of_continuousAt_one g ?_
    refine (continuous_Ei hb L).continuousAt.congr ?_
    filter_upwards [hWo.mem_nhds h1W] with a ha
    exact (hgW a ha).symm
  let χ : (Ad k)ˣ →* ℂ := Circle.coeHom.comp g
  have hχ : ∀ a, χ a = ((g a : Circle) : ℂ) := fun a => rfl
  refine ⟨χ, ⟨continuous_subtype_val.comp hgc, fun z => Circle.norm_coe _, fun y => ?_⟩, fun x hx => ?_⟩
  · show ((g _ : Circle) : ℂ) = 1
    rw [hgV _ ⟨y, rfl⟩]; rfl
  · show χ (D v x) = _
    have hD : D v x ∈ U ∅ T := ⟨fun w _ => by
        by_cases hw : w = v
        · subst hw
          show -WithZero.log (Valued.v (cp w ((D w x : (Ad k)ˣ) : Ad k))) = 0
          rw [component_localIdele, hx]; simp
        · exact ord_eq_zero_of_component_eq_one w _ (cp_D_eq_one_of_ne v w x hw),
      fun w hw => by rw [cp_D_eq_one_of_ne v w x (fun h => hvT (h ▸ hw))]; simp⟩
    rw [hχ, hgU _ hD, Circle.coe_mul, coe_xc_apply, coe_Ei_eq_exp, logEmbedding_idele_eq_zero_of_infinite_eq_one _ (pinf_D_eq_one v x)]
    have : cpu v (D v x) = x := Units.ext (component_localIdele v x)
    rw [this]; simp

end GeneralLinearForms.Proofs₂.HeckeCharacterExtension₅
