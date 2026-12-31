import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.CharactersModL

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {k' : Type} [Field k']

theorem isOpen_ker_character_mod_of_root {l : ℕ} [Fact l.Prime] {n : ℕ} (a : Fin n → Option k') (c : k')
    (ζ : k') (hζ : IsPrimitiveRoot ζ (l ^ 1)) (r : MarkedLineTower l a) (hr : r ^ (l ^ 1) = tM l a - cM l a c)
    (ch : MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l])
    (hact : ∀ σ : MarkedLineGaloisGroup l a, σ r =
      cM l a (ζ ^ (PadicInt.toZModPow 1 (Multiplicative.toAdd (ch σ))).val) * r) :
    IsOpen (((padicCharModL ch).ker : Subgroup (MarkedLineGaloisGroup l a)) : Set (MarkedLineGaloisGroup l a)) := by
  have hl : l.Prime := Fact.out
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero _ hl.ne_zero), eq_comm, sub_eq_zero] at hr
    have h1 : (RatFunc.X : RatFunc k') = algebraMap k' (RatFunc k') c := by
      have := congrArg (fun z : MarkedLineTower l a => (z : AlgebraicClosure (RatFunc k'))) hr
      simp only [tM, cM] at this
      exact (algebraMap (RatFunc k') (AlgebraicClosure (RatFunc k'))).injective this
    have h2 := congrArg RatFunc.intDegree h1
    rw [RatFunc.intDegree_X, RatFunc.algebraMap_eq_C, RatFunc.intDegree_C] at h2
    exact one_ne_zero h2
  have hint : IsIntegral (RatFunc k') r := Algebra.IsIntegral.isIntegral r
  have : FiniteDimensional (RatFunc k') (IntermediateField.adjoin (RatFunc k') {r}) :=
    IntermediateField.adjoin.finiteDimensional hint
  refine Subgroup.isOpen_mono ?_
    (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin (RatFunc k') {r}))
  intro σ hσ
  have hfix : σ r = r :=
    (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ r
      (IntermediateField.mem_adjoin_simple_self _ r)
  rw [hact σ] at hfix
  have hc1 : cM l a (ζ ^ (PadicInt.toZModPow 1 (Multiplicative.toAdd (ch σ))).val) = 1 := by
    have := congrArg (· * r⁻¹) hfix
    simpa [mul_assoc, mul_inv_cancel₀ hr0] using this
  have hz1 : ζ ^ (PadicInt.toZModPow 1 (Multiplicative.toAdd (ch σ))).val = 1 := by
    have : cM l a (ζ ^ (PadicInt.toZModPow 1 (Multiplicative.toAdd (ch σ))).val) = cM l a 1 := by
      rw [hc1]; simp [cM]
    have hinj : Function.Injective (cM l a) := by
      intro x y hxy
      have := congrArg (fun z : MarkedLineTower l a => (z : AlgebraicClosure (RatFunc k'))) hxy
      simp only [cM] at this
      exact (algebraMap k' (RatFunc k')).injective
        ((algebraMap (RatFunc k') (AlgebraicClosure (RatFunc k'))).injective this)
    exact hinj this
  have hdvd := (hζ.pow_eq_one_iff_dvd _).mp hz1
  have h0 : PadicInt.toZModPow 1 (Multiplicative.toAdd (ch σ)) = 0 := by
    have hlt := ZMod.val_lt (PadicInt.toZModPow (p := l) 1 (Multiplicative.toAdd (ch σ)))
    have := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact (ZMod.val_eq_zero _).mp this
  have hmem : Multiplicative.toAdd (ch σ) ∈ IsLocalRing.maximalIdeal ℤ_[l] := by
    rw [PadicInt.maximalIdeal_eq_span_p, ← pow_one (l : ℤ_[l]), ← PadicInt.ker_toZModPow]
    exact h0
  rw [MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  rw [padicCharModL_apply, toAdd_one, ← RingHom.mem_ker, PadicInt.ker_toZMod]
  exact hmem

end HR
end G
end PadicSections
