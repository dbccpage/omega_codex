import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.PrescribedLocalBehaviour
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CharacterExtension.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Characters.LocalComponent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleNormTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.KernelsHeckeCharacters
open GeneralLinearForms.Proofs₂.IsobaricIdeleOrder (ord cp ord_mul)
open GeneralLinearForms.Proofs₂.CharacterExtension₂

variable {k : Type} [Field k] [NumberField k]

def cpu (v : Pl k) : (Ad k)ˣ →* (v.adicCompletion k)ˣ := Units.map (cp v).toMonoidHom

theorem nrm {A : Type} [Group A] (ξ : A →* ℂˣ) (N : ℕ) (hN : 0 < N) (h : ξ ^ N = 1) (x : A) : ‖((ξ x : ℂˣ) : ℂ)‖ = 1 := by
  have h1 : (ξ x) ^ N = 1 := by
    have := DFunLike.congr_fun h x
    simpa using this
  have h2 : ‖((ξ x : ℂˣ) : ℂ)‖ ^ N = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 h2

def xc {A : Type} [Group A] (ξ : A →* ℂˣ) (N : ℕ) (hN : 0 < N) (h : ξ ^ N = 1) : A →* Circle where
  toFun x := toC (ξ x) (nrm ξ N hN h x)
  map_one' := Circle.ext (by simp [coe_toCircle₂])
  map_mul' a b := Circle.ext (by simp [coe_toCircle₂])

theorem coe_xc_apply {A : Type} [Group A] (ξ : A →* ℂˣ) (N : ℕ) (hN : 0 < N) (h : ξ ^ N = 1) (x : A) :
    ((xc ξ N hN h x : Circle) : ℂ) = ((ξ x : ℂˣ) : ℂ) := rfl

theorem isSUnit_and_valuation_sub_one_lt_of_mem (S T : Finset (Pl k)) (y : kˣ) (hy : Units.map (algebraMap k (Ad k)).toMonoidHom y ∈ U S T) :
    SU S (y : k) ∧ ∀ v ∈ T, v.valuation k ((y : k) - 1) < 1 := by
  obtain ⟨h1, h2⟩ := hy
  refine ⟨⟨y.ne_zero, fun v hv => ?_⟩, fun v hv => ?_⟩
  · have h := h1 v hv
    rw [GeneralLinearForms.Proofs₂.CharacterExtension₂.ord_alg, ConverseTheoremPreliminaries.placeOrder₆, neg_eq_zero] at h
    have hne : v.valuation k (y : k) ≠ 0 := (Valuation.ne_zero_iff _).mpr y.ne_zero
    rw [← WithZero.exp_log hne, h, WithZero.exp_zero]
  · have h := h2 v hv
    have e2 : cp v (((Units.map (algebraMap k (Ad k)).toMonoidHom y : (Ad k)ˣ)) : Ad k) - 1 =
        algebraMap k (v.adicCompletion k) ((y : k) - 1) := by
      rw [map_sub, map_one]; rfl
    have hv' : Valued.v (algebraMap k (v.adicCompletion k) ((y : k) - 1)) = v.valuation k ((y : k) - 1) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
    rw [e2, hv'] at h
    exact h

end GeneralLinearForms.Proofs₂.IdeleNormTwist
