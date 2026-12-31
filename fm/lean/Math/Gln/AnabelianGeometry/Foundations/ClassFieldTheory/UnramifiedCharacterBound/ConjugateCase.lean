import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.Statements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.PadicApproximation

namespace PadicSections
namespace G

theorem unramifiedChar_pow_eq_one_of_conjugate_power (p : ℕ) {E A : Type} [Field E] [Field A] [Algebra E A] (r : ℕ)
    [hr : Fact r.Prime] (x g : GaloisClosureAutGroup E A) (N : Subgroup (GaloisClosureAutGroup E A)) (hpr : IsProPrimeElement r x)
    (β : ℤ_[r]) (hβ : β ≠ 1) (hg : g ∈ GeometricSpanWith p N x) (hrel : IsConjugateAdicPower r x g β) :
    ∃ e : ℕ, ∀ c : ℕ, ∀ ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)),
      IsUnramifiedCharModPrimePow p r c N x ψ → ψ ⟨x, geometricSpanWith_mem p N x⟩ ^ (r ^ e) = 1 := by
  obtain ⟨v, hv⟩ := exists_pow_dvd_appr_sub_one_not_succ_dvd r β hβ
  refine ⟨v, fun c ψ hψ => ?_⟩
  obtain ⟨⟨N', ⟨_, s, hs⟩, hN'⟩, _⟩ := hψ
  choose K hK using hpr
  set M := max (s.sup (fun b => max (K b) (K (g.symm b)))) (v + 1) with hMdef
  have hagree : ∀ b ∈ s, (g * x * g⁻¹) b = (x ^ PadicInt.appr β M) b := by
    intro b hb
    have hle : max (K b) (K (g.symm b)) ≤ M :=
      le_trans (Finset.le_sup (f := fun b => max (K b) (K (g.symm b))) hb) (le_max_left _ _)
    exact hrel M b (isProPrimeElement_up (hK b) M (le_trans (le_max_left _ _) hle))
      (isProPrimeElement_up (hK (g.symm b)) M (le_trans (le_max_right _ _) hle))
  set m := PadicInt.appr β M with hmdef
  set xh : GeometricSpanWith p N x := ⟨x, geometricSpanWith_mem p N x⟩ with hxh
  set gh : GeometricSpanWith p N x := ⟨g, hg⟩ with hgh
  have hw : (((xh ^ m)⁻¹ * (gh * xh * gh⁻¹) : GeometricSpanWith p N x) : GaloisClosureAutGroup E A) ∈ N' := by
    apply hs
    intro b hb
    show ((x ^ m)⁻¹ * (g * x * g⁻¹)) b = b
    rw [AlgEquiv.mul_apply, hagree b hb]
    exact (x ^ m).symm_apply_apply b
  have h1 := hN' _ hw
  rw [map_mul, map_inv, map_pow, map_mul, map_mul, map_inv] at h1
  have h2 : ψ xh ^ m = ψ xh := by
    have e1 : ψ gh * ψ xh * (ψ gh)⁻¹ = ψ xh := by
      rw [mul_comm (ψ gh), mul_assoc, mul_inv_cancel, mul_one]
    rw [e1] at h1
    exact inv_mul_eq_one.mp h1
  have h3 : ((((m : ℕ) : ℤ) - 1 : ℤ) : ZMod (r ^ c)) * Multiplicative.toAdd (ψ xh) = 0 := by
    have e2 : m • Multiplicative.toAdd (ψ xh) = Multiplicative.toAdd (ψ xh) := by
      rw [← toAdd_pow, h2]
    push_cast
    rw [sub_mul, one_mul, ← nsmul_eq_mul, e2, sub_self]
  obtain ⟨hd1, hd2⟩ := hv M (le_max_right _ _)
  have h4 := torsion_pow_mul_eq_zero_of_intCast_mul_eq_zero r c v hr.out _ _ h3 hd1 hd2
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul]
  push_cast
  exact h4

end G
end PadicSections
