import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GammaFactors.ProductFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorMultisetShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

theorem shift (A B : Multiset ℂ) (h : A + A.map (· - 1) = B + B.map (· - 1)) : A = B := by
  have inj : Function.Injective (fun z : ℂ => z - 1) := sub_left_injective
  have cm : ∀ (T : Multiset ℂ) (t : ℂ), (T.map (· - 1)).count t = T.count (t + 1) := fun T t => by
    have := Multiset.count_map_eq_count' (fun z : ℂ => z - 1) T inj (t + 1)
    simpa using this
  have e : ∀ t, (A.count t : ℤ) - B.count t = -((A.count (t + 1) : ℤ) - B.count (t + 1)) := fun t => by
    have := congrArg (Multiset.count t) h
    rw [Multiset.count_add, Multiset.count_add, cm, cm] at this
    omega
  have e2 : ∀ (n : ℕ) t, |(A.count t : ℤ) - B.count t| = |(A.count (t + n) : ℤ) - B.count (t + n)| := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [ih t, e (t + n), abs_neg, Nat.cast_succ, add_assoc]
  ext t
  have hi : (Set.range fun n : ℕ => t + (n : ℂ)).Infinite :=
    Set.infinite_range_of_injective fun a b hab => by simpa using hab
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hi.exists_notMem_finset (A + B).toFinset
  rw [Multiset.mem_toFinset, Multiset.mem_add, not_or] at hn
  have := e2 n t
  rw [Multiset.count_eq_zero_of_notMem hn.1, Multiset.count_eq_zero_of_notMem hn.2] at this
  simp only [Nat.cast_zero, sub_self, abs_zero, abs_eq_zero] at this
  omega

end GeneralLinearForms.Proofs₂.GammaFactorMultisetShift
