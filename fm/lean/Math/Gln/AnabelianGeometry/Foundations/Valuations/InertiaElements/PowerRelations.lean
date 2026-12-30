import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.InertiaNormaliserStatements
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.InertiaSubgroup
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.ComparisonOfDefinitions

noncomputable section

namespace PadicSections
namespace G

theorem isConjugateAdicPower_of_conj_eq_pow {E A : Type} [Field E] [Field A] [Algebra E A] (r : ℕ) [Fact r.Prime]
    (x y : A ≃ₐ[E] A) (m : ℕ) (h : y * x * y⁻¹ = x ^ m) :
    IsConjugateAdicPower r x y ((m : ℕ) : ℤ_[r]) := by
  intro N b hb _
  rw [h]
  set c := PadicInt.appr ((m : ℕ) : ℤ_[r]) N with hc
  have hs := PadicInt.appr_spec N ((m : ℕ) : ℤ_[r])
  rw [← hc] at hs
  have hs' : (((m : ℤ) - (c : ℤ) : ℤ) : ℤ_[r]) ∈ (Ideal.span {(r : ℤ_[r]) ^ N} : Ideal ℤ_[r]) := by
    push_cast; exact hs
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_int_le_pow_iff_dvd] at hs'
  obtain ⟨t, ht⟩ := hs'
  have hstab : x ^ (r ^ N) ∈ MulAction.stabilizer (A ≃ₐ[E] A) b := by
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact hb
  have hz : (x ^ (r ^ N)) ^ t ∈ MulAction.stabilizer (A ≃ₐ[E] A) b := zpow_mem hstab t
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hz
  have hm : (m : ℤ) = (c : ℤ) + (r : ℤ) ^ N * t := by linarith
  have e : x ^ m = x ^ c * (x ^ (r ^ N)) ^ t := by
    rw [← zpow_natCast x m, hm, zpow_add, zpow_natCast, ← zpow_natCast x (r ^ N), ← zpow_mul]
    push_cast; rfl
  rw [e, AlgEquiv.mul_apply, hz]

theorem inertAt_of_mem_closure_zpowers {E : Type} [Field E] (x g : HE.GK E) (W : ValuationSubring (HE.Cl E))
    (hx : HE.InertAt x W) (hg : g ∈ closure (Subgroup.zpowers x : Set (HE.GK E))) :
    HE.InertAt g W := by
  have key : ∀ a : HE.Cl E, ∃ h : HE.GK E, HE.InertAt h W ∧ h a = g a := by
    intro a
    have hU : IsOpen {h : HE.GK E | h a = g a} := by
      have h1 := stabilizer_isOpen_of_isIntegral (K := E) (L := HE.Cl E) a
      have h2 : {h : HE.GK E | h a = g a} = (fun h => g⁻¹ * h) ⁻¹'
          (MulAction.stabilizer (HE.GK E) a : Set (HE.GK E)) := by
        ext h
        simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe,
          MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, AlgEquiv.mul_apply]
        constructor
        · intro e; rw [e]; exact g.symm_apply_apply a
        · intro e
          have := congrArg g e
          rw [show g (g⁻¹ (h a)) = h a from g.apply_symm_apply _] at this
          exact this
      rw [h2]
      exact h1.preimage (continuous_const_mul _)
    obtain ⟨h, hhU, hhz⟩ := mem_closure_iff.mp hg _ hU rfl
    refine ⟨h, ?_, hhU⟩
    have hxI : x ∈ ClosureInertiaSubgroup (E := E) (A := HE.Cl E) W := (isInertiaElement_iff_inertAt x W).mpr hx
    have := (Subgroup.zpowers_le (H := ClosureInertiaSubgroup (E := E) (A := HE.Cl E) W)).mpr hxI hhz
    exact (isInertiaElement_iff_inertAt h W).mp this
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · obtain ⟨h, hh, e⟩ := key a
    rw [← e]; exact hh.1 a
  · obtain ⟨h, hh, e⟩ := key a
    rw [← e]; exact hh.2 a ha

end G
end PadicSections

namespace PadicSections
namespace G

theorem isUnit_padicInt_prime_pow (r p n : ℕ) [Fact r.Prime] (hr : r.Prime) (hrp : r ≠ p) [hp : Fact p.Prime] :
    IsUnit (((p ^ n : ℕ) : ℤ_[r])) := by
  rw [PadicInt.isUnit_iff]
  have hle : ‖(((p ^ n : ℕ) : ℤ) : ℤ_[r])‖ ≤ 1 := PadicInt.norm_le_one _
  by_contra hne
  have hlt : ‖(((p ^ n : ℕ) : ℤ) : ℤ_[r])‖ < 1 := lt_of_le_of_ne hle (by exact_mod_cast hne)
  rw [PadicInt.norm_int_lt_one_iff_dvd] at hlt
  have h2 : r ∣ p ^ n := by exact_mod_cast hlt
  have h3 : r ∣ p := hr.dvd_of_dvd_pow h2
  exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp.out).mp h3)

theorem padicInt_prime_pow_pow_ne_one (r p n : ℕ) [Fact r.Prime] [hp : Fact p.Prime] (hn : 1 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → (((p ^ n : ℕ) : ℤ_[r])) ^ k ≠ 1 := by
  intro k hk h
  have h' : ((p ^ n) ^ k : ℕ) = 1 := by exact_mod_cast h
  rw [← pow_mul, Nat.pow_eq_one] at h'
  rcases h' with h' | h'
  · exact hp.out.one_lt.ne' h'
  · exact Nat.mul_ne_zero (by omega) (by omega) h'

end G
end PadicSections
