import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.CyclotomicStatements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.Normaliser

namespace PadicSections
namespace G

theorem charBoundNoPowerInSpanOverClosure_of_cyclotomic (hC : PowerActsByCyclotomicChar) (hD : NormalizerDynamicsCharBound) : CharBoundNoPowerInSpanOverClosure := by
  intro p ka E _ _ _ hS r hr hrp x y hx h1 hpr a ha hroot hrel N hN _
  obtain ⟨j, hj, hcyc⟩ := hC p ka E (HE.Cl E) hS r hr hrp x y hx h1 hpr a hrel
  have hrelj := powerRelation_pow hpr hrel j
  obtain ⟨u, hu⟩ := ha.pow j
  have hbb : a ^ j * ((u⁻¹ : (ℤ_[r])ˣ) : ℤ_[r]) = 1 := by
    rw [← hu, Units.mul_inv]
  have hbroot : ∀ n : ℕ, 1 ≤ n → (a ^ j) ^ n ≠ 1 := by
    intro n hn
    rw [← pow_mul]
    exact hroot _ (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
  have hs := mem_geometricSpanWith_iff_conj_mem hN hx (ha.pow j) hpr hrelj
  obtain ⟨e, he⟩ := hD p ka E hS r hr hrp x hx hpr N hN (y ^ j) hs (a ^ j) _ hbb hbroot hcyc
  refine ⟨e, fun c ψ hψ => ?_⟩
  obtain ⟨ψ', hψ', heq⟩ := he c ψ hψ
  have hx' := heq ⟨x, geometricSpanWith_mem p N x⟩
  obtain ⟨⟨N', hN'o, hN'⟩, _⟩ := hψ'
  obtain ⟨M0, hM0⟩ := pow_appr_inv_mul_conj_mem_inf hN'o hx hpr hrelj
  set M := max M0 c
  set m := PadicInt.appr (a ^ j) M
  set xh : GeometricSpanWith p N x := ⟨x, geometricSpanWith_mem p N x⟩ with hxh
  have key : ψ' ⟨y ^ j * x * (y ^ j)⁻¹, (hs x).mp (geometricSpanWith_mem p N x)⟩ = ψ' xh ^ m := by
    have hw : (((xh ^ m)⁻¹ * ⟨y ^ j * x * (y ^ j)⁻¹, (hs x).mp (geometricSpanWith_mem p N x)⟩ :
        GeometricSpanWith p N x) : GaloisClosureAutGroup E (HE.Cl E)) ∈ N' := (hM0 M (le_max_left _ _)).1
    have := hN' _ hw
    rw [map_mul, map_inv, map_pow] at this
    exact (inv_mul_eq_one.mp this).symm
  have hx2 : ψ xh ^ (r ^ e) * ψ' xh = ψ' xh ^ (m * PadicInt.appr ((u⁻¹ : (ℤ_[r])ˣ) : ℤ_[r]) c) := by
    rw [pow_mul, ← key]
    exact hx'
  have hone : ((m * PadicInt.appr ((u⁻¹ : (ℤ_[r])ˣ) : ℤ_[r]) c : ℕ) : ZMod (r ^ c)) = 1 := by
    push_cast
    rw [padicInt_appr_cast_zmod_of_le (a ^ j) (le_max_right M0 c), ← toZModPow_eq_natCast_appr, ← toZModPow_eq_natCast_appr, ← map_mul,
      hbb, map_one]
  have hadd := congrArg Multiplicative.toAdd hx2
  rw [toAdd_mul, toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul, hone, one_mul] at hadd
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul]
  linear_combination hadd

theorem powerRelationKilledByUnramified_of_dynamics (hL : UnramifiedCharLifting) (hT : CharBoundClosureTransport) (hC : PowerActsByCyclotomicChar)
    (hD : NormalizerDynamicsCharBound) : PowerRelationKilledByUnramified :=
  powerRelationKilledByUnramified_of_noPowerInSpan hL (hT (charBoundNoPowerInSpanOverClosure_of_cyclotomic hC hD))

end G
end PadicSections
