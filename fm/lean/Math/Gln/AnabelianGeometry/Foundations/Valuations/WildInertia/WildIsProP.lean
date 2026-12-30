import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.FiniteOrbits

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem wildInertiaIsProP_holds : WildInertiaIsProP p ka E A := by
  intro hS W _ g hg a
  obtain ⟨hp, -, hch, -, hcl⟩ := hS
  have : Fact p.Prime := ⟨hp⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap ka E).injective p
  have : CharP A p := charP_of_injective_algebraMap (algebraMap E A).injective p
  have : IsAlgClosed A := hcl.isAlgClosed
  obtain ⟨m, hm1, hm⟩ := exists_closureAut_pow_apply_eq_of_isAlgebraic hcl.isAlgebraic g a
  obtain ⟨k, m', hm', hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p hp.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  refine ⟨k, apply_eq_of_isPrincipalUnitCondition_of_pow_apply_eq p W (isPrincipalUnitCondition_pow W hg.2 (p ^ k)) (n := m') (by omega) ?_ ?_⟩
  · rw [Ne, CharP.cast_eq_zero_iff A p]; exact hm'
  · rw [← pow_mul, ← hmeq]; exact hm

end G
end PadicSections
