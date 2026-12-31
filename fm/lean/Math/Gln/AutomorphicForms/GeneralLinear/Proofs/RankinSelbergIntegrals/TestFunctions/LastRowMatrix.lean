import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.SupportTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section five
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem lastEntry_eq_apply_pred {α : Type} [AddCommMonoid α] (hm0 : 0 < m) (x : Fin m → α) : lastEntry x = x ⟨m - 1, by omega⟩ := by
  unfold lastEntry
  rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin m)
    (fun b _ hb => if_neg fun h => hb (Fin.ext (by show b.val = m - 1; omega))) (by simp),
    if_pos (by show m - 1 + 1 = m; omega)]

theorem lastRow_eq_val_last_index {R : Type} [CommRing R] (hm0 : 0 < m) (g : GL (Fin m) R) : lastRow₄ g = g.val ⟨m - 1, by omega⟩ :=
  lastEntry_eq_apply_pred hm0 _

def LastRowReplacedIdentity {R : Type} [CommRing R] (hm0 : 0 < m) (y : Fin m → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.updateRow 1 ⟨m - 1, by omega⟩ y

theorem Am_det {R : Type} [CommRing R] (hm0 : 0 < m) (y : Fin m → R) : (LastRowReplacedIdentity hm0 y).det = y ⟨m - 1, by omega⟩ := by
  rw [det_of_isLowerTriangular]
  · rw [Finset.prod_eq_single (⟨m - 1, by omega⟩ : Fin m)]
    · simp [LastRowReplacedIdentity]
    · intro b _ hb
      simp [LastRowReplacedIdentity, hb]
    · simp
  · intro i j hij
    have hij' : i < j := hij
    have hi : i ≠ ⟨m - 1, by omega⟩ := by
      intro h
      have e1 : i.val = m - 1 := congrArg Fin.val h
      have e2 : i.val < j.val := hij'
      have e3 := j.2
      omega
    simp [LastRowReplacedIdentity, hi, ne_of_lt hij']

theorem Am_row {R : Type} [CommRing R] (hm0 : 0 < m) (y : Fin m → R) : (LastRowReplacedIdentity hm0 y) ⟨m - 1, by omega⟩ = y := by
  simp [LastRowReplacedIdentity]

theorem Am_sub {R : Type} [CommRing R] (hm0 : 0 < m) (y : Fin m → R) (a b : Fin m) :
    (LastRowReplacedIdentity hm0 y - 1) a b = if a = ⟨m - 1, by omega⟩ then y b - (1 : Matrix (Fin m) (Fin m) R) a b else 0 := by
  by_cases ha : a = ⟨m - 1, by omega⟩
  · subst ha; simp [LastRowReplacedIdentity]
  · simp [LastRowReplacedIdentity, ha]

end five

end GeneralLinearForms.Proofs₂.TestFunctionSupport
