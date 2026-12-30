import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CharacterExtension.IdeleLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterExtension₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.IsobaricIdeleOrder (ord cp ord_mul)

variable {k : Type} [Field k] [NumberField k]

theorem val_one_of {v : Pl k} {z : v.adicCompletion k} (h : Valued.v (z - 1) < 1) : Valued.v z = 1 := by
  have e : z = 1 + (z - 1) := by ring
  rw [e]; exact Valuation.map_one_add_of_lt _ h

theorem ord_one (v : Pl k) : ord v (1 : (Ad k)ˣ) = 0 := ord_eq_zero_of_component_eq_one v 1 (map_one _)

theorem ord_inv (v : Pl k) (a : (Ad k)ˣ) : ord v a⁻¹ = -ord v a := by
  have := ord_mul v a⁻¹ a
  rw [inv_mul_cancel, ord_one] at this
  omega

theorem cp_inv_mul_cp_eq_one (v : Pl k) (a : (Ad k)ˣ) : cp v ((a⁻¹ : (Ad k)ˣ) : Ad k) * cp v (a : Ad k) = 1 := by
  rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]

variable (S T : Finset (Pl k))

def U : Subgroup (Ad k)ˣ where
  carrier := {a | (∀ v ∉ S, ord v a = 0) ∧ ∀ v ∈ T, Valued.v (cp v (a : Ad k) - 1) < 1}
  one_mem' := ⟨fun v _ => ord_one v, fun v _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun v hv => by rw [ord_mul, ha1 v hv, hb1 v hv, add_zero], fun v hv => ?_⟩
    have e : cp v ((a * b : (Ad k)ˣ) : Ad k) - 1 = cp v (a : Ad k) * (cp v (b : Ad k) - 1) + (cp v (a : Ad k) - 1) := by
      rw [Units.val_mul, map_mul]; ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ (ha2 v hv)
    rw [map_mul, val_one_of (ha2 v hv), one_mul]; exact hb2 v hv
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨fun v hv => by rw [ord_inv, ha1 v hv, neg_zero], fun v hv => ?_⟩
    have h1 := val_one_of (ha2 v hv)
    have h2 : Valued.v (cp v ((a⁻¹ : (Ad k)ˣ) : Ad k)) = 1 := by
      have := congrArg Valued.v (cp_inv_mul_cp_eq_one v a)
      rwa [map_mul, h1, mul_one, map_one] at this
    have e : cp v ((a⁻¹ : (Ad k)ˣ) : Ad k) - 1 = -(cp v ((a⁻¹ : (Ad k)ˣ) : Ad k) * (cp v (a : Ad k) - 1)) := by
      have := cp_inv_mul_cp_eq_one v a
      linear_combination this
    rw [e, Valuation.map_neg, map_mul, h2, one_mul]; exact ha2 v hv

variable (e : Pl k → ℂ) (m : InfinitePlace k → ℕ)

def F (a : (Ad k)ˣ) : ℂ := om m (pinf (a : Ad k)) * ∏ v ∈ S, e v ^ ord v a

theorem F_mul (hS : ∀ v ∈ S, ‖e v‖ = 1) (a b : (Ad k)ˣ) : F S e m (a * b) = F S e m a * F S e m b := by
  unfold F
  rw [Units.val_mul, map_mul, archCharacter_mul, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have hne : e v ≠ 0 := by intro h; have := hS v hv; rw [h, norm_zero] at this; exact zero_ne_one this
  rw [ord_mul, zpow_add₀ hne]

theorem F_one : F S e m 1 = 1 := by
  simp [F, ord_one, archCharacter_one]

theorem F_norm (hS : ∀ v ∈ S, ‖e v‖ = 1) (a : (Ad k)ˣ) : ‖F S e m a‖ = 1 := by
  unfold F
  rw [norm_mul, ← val_ui_eq_pinf, norm_archCharacter_unit, one_mul, norm_prod]
  exact Finset.prod_eq_one fun v hv => by rw [norm_zpow, hS v hv, _root_.one_zpow]

def toC (z : ℂ) (h : ‖z‖ = 1) : Circle := ⟨z, mem_sphere_zero_iff_norm.2 h⟩

theorem coe_toCircle₂ (z : ℂ) (h : ‖z‖ = 1) : ((toC z h : Circle) : ℂ) = z := rfl

def f (hS : ∀ v ∈ S, ‖e v‖ = 1) : U S T →* Circle where
  toFun a := toC (F S e m a.1) (F_norm S e m hS a.1)
  map_one' := Circle.ext (F_one S e m)
  map_mul' a b := Circle.ext (F_mul S e m hS a.1 b.1)

theorem f_coe (hS : ∀ v ∈ S, ‖e v‖ = 1) (a : U S T) : ((f S T e m hS a : Circle) : ℂ) = F S e m a.1 := rfl

theorem triv (H : ∀ x : k, SU S x → (∀ v ∈ T, v.valuation k (x - 1) < 1) → om m (mixedEmbedding k x) * ∏ v ∈ S, e v ^ ConverseTheoremPreliminaries.placeOrder₆ v x = 1)
    (y : kˣ) (hy : Units.map (algebraMap k (Ad k)).toMonoidHom y ∈ U S T) :
    F S e m (Units.map (algebraMap k (Ad k)).toMonoidHom y) = 1 := by
  obtain ⟨h1, h2⟩ := hy
  unfold F
  rw [Units.coe_map]
  erw [pinf_algebraMap_eq_mixedEmbedding]
  simp only [ord_alg]
  refine H (y : k) ⟨y.ne_zero, fun v hv => ?_⟩ fun v hv => ?_
  · have h := h1 v hv
    rw [ord_alg, ConverseTheoremPreliminaries.placeOrder₆, neg_eq_zero] at h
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

end GeneralLinearForms.Proofs₂.CharacterExtension₂
