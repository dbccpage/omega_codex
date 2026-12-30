import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.DivisorArithmetic

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isDivOf_prod₃ {ι : Type} (s : Finset ι) (f : ι → K) (D : ι → B.HDiv ka K)
    (h : ∀ i ∈ s, B.IsDivOf ka K (f i) (D i)) :
    B.IsDivOf ka K (∏ i ∈ s, f i) (∑ i ∈ s, D i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using (isDivOf_one_zero₂ (ka := ka) (K := K))
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isDivOf_mul₉ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable (ka K) in
structure SelmerCountData (M : Finset (B.HPlace ka K)) (n : ℕ) where
  S : Finset (B.HPlace ka K)
  a : S → Kˣ
  Da : S → B.HDiv ka K
  hDa : ∀ P, B.IsDivOf ka K (a P : K) (Da P)
  hoff : ∀ P v, v ∉ M → (n : ℤ) ∣ Da P v
  hon : ∀ P Q : S, (n : ℤ) ∣ Da P Q - if P = Q then 1 else 0
  g : kaˣ
  hx : B.Pic0Tors ka K n → Kˣ
  Dx : B.Pic0Tors ka K n → B.DegreeZeroDivisors ka K
  hhx : ∀ x, B.IsDivOf ka K (hx x : K) ((n : ℤ) • (Dx x : B.HDiv ka K))
  hDx : ∀ x, (QuotientAddGroup.mk (Dx x) : B.PicardZero ka K) = x

variable {M : Finset (B.HPlace ka K)} {n : ℕ}

abbrev SelmerCountIndex (d : SelmerCountData ka K M n) : Type :=
  B.Pic0Tors ka K n × Fin n × (d.S → Fin n)

def SelmerCountElement (d : SelmerCountData ka K M n) (t : SelmerCountIndex d) : Kˣ :=
  d.hx t.1 * Units.map (algebraMap ka K).toMonoidHom d.g ^ (t.2.1 : ℕ) *
    ∏ P, d.a P ^ (t.2.2 P : ℕ)

def SelmerCountElementDivisor (d : SelmerCountData ka K M n) (t : SelmerCountIndex d) : B.HDiv ka K :=
  (n : ℤ) • (d.Dx t.1 : B.HDiv ka K) + ∑ P, ((t.2.2 P : ℕ) : ℤ) • d.Da P

theorem isDivOf_selmerCountElement (d : SelmerCountData ka K M n) (t : SelmerCountIndex d) :
    B.IsDivOf ka K (SelmerCountElement d t : K) (SelmerCountElementDivisor d t) := by
  have hg : B.IsDivOf ka K ((Units.map (algebraMap ka K).toMonoidHom d.g ^ (t.2.1 : ℕ) : Kˣ) : K) 0 := by
    have := isDivOf_pow₈ (isDivOf_algebraMap_zero₅ (K := K) d.g.ne_zero) (t.2.1 : ℕ)
    simpa using this
  have hp : B.IsDivOf ka K ((∏ P, d.a P ^ (t.2.2 P : ℕ) : Kˣ) : K)
      (∑ P, ((t.2.2 P : ℕ) : ℤ) • d.Da P) := by
    rw [Units.coe_prod]
    refine isDivOf_prod₃ _ _ _ fun P _ => ?_
    have := isDivOf_pow₈ (d.hDa P) (t.2.2 P : ℕ)
    simpa using this
  have := isDivOf_mul₉ (isDivOf_mul₉ (d.hhx t.1) hg) hp
  simpa [SelmerCountElement, SelmerCountElementDivisor] using this

theorem selmerCountElement_mem_selmerUnitSubgroup (d : SelmerCountData ka K M n) (t : SelmerCountIndex d) :
    SelmerCountElement d t ∈ FunctionFieldLFunctionRoots.SelmerUnitSubgroup ka K M n := by
  refine ⟨SelmerCountElementDivisor d t, isDivOf_selmerCountElement d t, fun v hv => ?_⟩
  simp only [SelmerCountElementDivisor, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _)
    (Finset.dvd_sum fun P _ => dvd_mul_of_dvd_right (d.hoff P v hv) _)

def SelmerCountMap (d : SelmerCountData ka K M n) (t : SelmerCountIndex d) : FunctionFieldLFunctionRoots.KummerSelmerGroup ka K M n :=
  QuotientGroup.mk ⟨SelmerCountElement d t, selmerCountElement_mem_selmerUnitSubgroup d t⟩

theorem dvd_selmerCountElementDivisor_sub (d : SelmerCountData ka K M n) (t : SelmerCountIndex d) (P : d.S) :
    (n : ℤ) ∣ SelmerCountElementDivisor d t P - ((t.2.2 P : ℕ) : ℤ) := by
  classical
  have e1 : ((t.2.2 P : ℕ) : ℤ) = ∑ Q : d.S, ((t.2.2 Q : ℕ) : ℤ) * (if Q = P then 1 else 0) := by
    simp
  have e2 : SelmerCountElementDivisor d t P - ((t.2.2 P : ℕ) : ℤ) =
      (n : ℤ) * (d.Dx t.1 : B.HDiv ka K) P +
        ∑ Q : d.S, ((t.2.2 Q : ℕ) : ℤ) * (d.Da Q P - if Q = P then 1 else 0) := by
    rw [e1]
    simp only [SelmerCountElementDivisor, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e2]
  exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun Q _ => dvd_mul_of_dvd_right (d.hon Q P) _)

end G
end PadicSections
