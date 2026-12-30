import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Transcendence

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem t5_lin {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] {d : ℕ} {HH : Type} [Field HH]
    [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k : Type) [Field k] [Algebra K k] [Algebra k Ω] (hk : Algebra.IsAlgebraic K k)
    (hkΩ : ∀ c0 : K, algebraMap k Ω (algebraMap K k c0) = algebraMap HH Ω (extensionConstHom K d HH c0))
    (cc : Fin (d + 1) → k)
    (hcc : ∑ l, algebraMap k Ω (cc l) * algebraMap HH Ω (extensionVar K d HH l) = 0) : cc = 0 := by
  classical
  letI : Algebra K Ω := ((algebraMap k Ω).comp (algebraMap K k)).toAlgebra
  haveI : IsScalarTower K k Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hmap : (algebraMap k Ω).comp (algebraMap K k) = (algebraMap HH Ω).comp (extensionConstHom K d HH) :=
    RingHom.ext hkΩ
  have hx : AlgebraicIndependent K (fun l => algebraMap HH Ω (extensionVar K d HH l)) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply t1c_θ_indep (HH := HH) Ω p
    rw [← hmap]
    exact hp
  have hxk : AlgebraicIndependent k (fun l => algebraMap HH Ω (extensionVar K d HH l)) :=
    hx.extendScalars k
  have hp0 : (∑ l, C (cc l) * X l : MvPolynomial (Fin (d + 1)) k) = 0 := by
    apply (algebraicIndependent_iff.1 hxk)
    simp only [map_sum, map_mul, aeval_C, aeval_X]
    exact hcc
  funext l
  have := congrArg (coeff (Finsupp.single l 1)) hp0
  simp only [coeff_sum, coeff_C_mul, coeff_X', coeff_zero] at this
  rw [Finset.sum_eq_single l] at this
  · simpa using this
  · intro b _ hb
    rw [if_neg, mul_zero]
    intro he
    exact hb (Finsupp.single_left_injective one_ne_zero he)
  · intro h
    exact absurd (Finset.mem_univ l) h

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
