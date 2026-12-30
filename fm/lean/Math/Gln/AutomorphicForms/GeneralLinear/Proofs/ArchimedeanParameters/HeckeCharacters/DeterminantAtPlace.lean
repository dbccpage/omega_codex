import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RealGammaFactors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.HeckeCharacterExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanDeterminantCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

open GeneralLinearForms.Proofs₂.CharacterExtension₂ (ui)

theorem ch0 (n : ℤ) (t : ℂˣ) : ch ((n, 0) : CharacterEntry) t = ((t : ℂ) / ‖(t : ℂ)‖) ^ n := by
  simp [ArchimedeanWhittaker.ch, cc]

theorem ch0_mul (n : ℤ) (s t : ℂˣ) : ch ((n, 0) : CharacterEntry) (s * t) = ch ((n, 0) : CharacterEntry) s * ch ((n, 0) : CharacterEntry) t := by
  rw [ch0, ch0, ch0, ← mul_zpow, Units.val_mul, norm_mul]
  push_cast
  rw [mul_div_mul_comm]

theorem ch0_one (n : ℤ) : ch ((n, 0) : CharacterEntry) (1 : ℂˣ) = 1 := by
  rw [ch0]; simp

theorem ch0_norm (n : ℤ) (t : ℂˣ) : ‖ch ((n, 0) : CharacterEntry) t‖ = 1 := by
  rw [ch0, norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 t.ne_zero), _root_.one_zpow]

theorem ch0_sq (n : ℤ) (t : ℂˣ) (r : ℂ) (hr : conj r = r) (ht : (t : ℂ) = r ^ 2) : ch ((n, 0) : CharacterEntry) t = 1 := by
  obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.1 hr
  have hx : x ≠ 0 := by
    rintro rfl
    exact t.ne_zero (by rw [ht]; simp)
  rw [ch0, ht, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  push_cast
  rw [div_self (pow_ne_zero 2 (by exact_mod_cast hx)), _root_.one_zpow]

section
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι]

def pr (A : UniformInfinitePlaces k ℂ ι) (i : ι) : (EE k)ˣ →* ℂˣ := Units.map ((Pi.evalRingHom (fun _ : ι => ℂ) i).comp A.E.toRingHom).toMonoidHom

theorem val_place_projection (A : UniformInfinitePlaces k ℂ ι) (i : ι) (x : (EE k)ˣ) : ((pr A i x : ℂˣ) : ℂ) = A.E (x : EE k) i := rfl

def om (A : UniformInfinitePlaces k ℂ ι) (l : ι → ℤ) : (EE k)ˣ →* ℂ where
  toFun x := ∏ i, ch ((l i, 0) : CharacterEntry) (pr A i x)
  map_one' := by simp [ch0_one]
  map_mul' x y := by simp only [map_mul, ch0_mul, Finset.prod_mul_distrib]

theorem om_eq_prod_character (A : UniformInfinitePlaces k ℂ ι) (l : ι → ℤ) (x : (EE k)ˣ) : om A l x = ∏ i, ch ((l i, 0) : CharacterEntry) (pr A i x) := rfl

theorem norm_om_eq_one (A : UniformInfinitePlaces k ℂ ι) (l : ι → ℤ) (x : (EE k)ˣ) : ‖om A l x‖ = 1 := by
  rw [om_eq_prod_character, norm_prod]
  exact Finset.prod_eq_one fun i _ => ch0_norm _ _

theorem continuous_om₃ (A : UniformInfinitePlaces k ℂ ι) (l : ι → ℤ) : Continuous (om A l) := by
  have : (om A l : (EE k)ˣ → ℂ) = fun x : (EE k)ˣ => ∏ i, (A.E (x : EE k) i / ‖A.E (x : EE k) i‖) ^ l i := by
    funext x
    rw [om_eq_prod_character]
    exact Finset.prod_congr rfl fun i _ => by rw [ch0, val_place_projection]
  rw [this]
  refine continuous_finsetProd _ fun i _ => ?_
  have h1 : Continuous fun x : (EE k)ˣ => A.E (x : EE k) i := (continuous_apply i).comp (A.cont.comp Units.continuous_val)
  have h0 : ∀ x : (EE k)ˣ, A.E (x : EE k) i ≠ 0 := fun x => (pr A i x).ne_zero
  refine Continuous.zpow₀ (h1.div (continuous_ofReal.comp h1.norm) fun x => ?_) _ fun x => Or.inl ?_
  · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))
  · exact div_ne_zero (h0 x) (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x)))

theorem det_place_embedding_complex (A : UniformInfinitePlaces k ℂ ι) (i : ι) (t : GL (Fin 1) ℂ) :
    ((GeneralLinearGroup.det (jA A i t : G k 1) : (Ad k)ˣ) : Ad k) = 1 + infiniteInclusion (A.s i ((dt t : ℂˣ).val - 1)) := by
  simp [jA, UniformInfinitePlaces.infinitePlaceEmbedding₃, jE, emb, Matrix.det_unique, dt]
end

end GeneralLinearForms.Proofs₂.ArchimedeanDeterminantCharacter
