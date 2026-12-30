import Gln.AutomorphicForms.GeneralLinear.Proofs.IsobaricUniqueness.LocalComponent

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricIdeleOrder
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

variable {k : Type} [Field k] [NumberField k]

def fin (x : Ad k) : FiniteAdeleRing (𝓞 k) k :=
  Prod.snd (α := InfiniteAdeleRing k) (β := FiniteAdeleRing (𝓞 k) k) x

theorem localComponent_eq_finitePart_apply (v : Pl k) (x : Ad k) : cp v x = fin x v := rfl

def ord (v : Pl k) (x : (Ad k)ˣ) : ℤ := -WithZero.log (Valued.v (cp v (x : Ad k)))

theorem localComponent_units_ne_zero (v : Pl k) (x : (Ad k)ˣ) : cp v (x : Ad k) ≠ 0 :=
  (Units.map (cp v).toMonoidHom x).ne_zero

theorem val_ne (v : Pl k) (x : (Ad k)ˣ) : Valued.v (cp v (x : Ad k)) ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr (localComponent_units_ne_zero v x)

theorem ord_mul (v : Pl k) (x y : (Ad k)ˣ) : ord v (x * y) = ord v x + ord v y := by
  simp only [ord, Units.val_mul, map_mul]
  rw [WithZero.log_mul (val_ne v x) (val_ne v y)]
  ring

theorem le_one_iff {z : WithZero (Multiplicative ℤ)} (hz : z ≠ 0) : z ≤ 1 ↔ WithZero.log z ≤ 0 := by
  conv_lhs => rw [← WithZero.exp_log hz, ← WithZero.exp_zero]
  exact WithZero.exp_le_exp

theorem log_add (v : Pl k) (x : (Ad k)ˣ) :
    WithZero.log (Valued.v (cp v (x : Ad k))) + WithZero.log (Valued.v (cp v ((x⁻¹ : (Ad k)ˣ) : Ad k))) = 0 := by
  rw [← WithZero.log_mul (val_ne v x) (val_ne v x⁻¹), ← map_mul, ← map_mul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, map_one, map_one, WithZero.log_one]

theorem ord_eq_zero_iff (v : Pl k) (x : (Ad k)ˣ) :
    ord v x = 0 ↔ (fin (x : Ad k) v ∈ v.adicCompletionIntegers k ∧
      fin ((x⁻¹ : (Ad k)ˣ) : Ad k) v ∈ v.adicCompletionIntegers k) := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.mem_adicCompletionIntegers,
    ← localComponent_eq_finitePart_apply, ← localComponent_eq_finitePart_apply, le_one_iff (val_ne v x), le_one_iff (val_ne v x⁻¹), ord]
  have := log_add v x
  omega

end GeneralLinearForms.Proofs₂.IsobaricIdeleOrder
