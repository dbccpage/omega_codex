import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TwistedConjugation.Defs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TwistedConjugation.FiniteAbelianCount
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TwistedConjugation.Statements

namespace PadicSections
namespace G

theorem multiplicative_zmod_pow_self₃ (n : ℕ) (t : Multiplicative (ZMod n)) : t ^ n = 1 := by
  rw [← ofAdd_toAdd t, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]

theorem normalizerDynamicsCharBound_of_finite_of_bounded (hF : UnramifiedCharsFinite) (hX : TwistedFixedCharsBounded) : NormalizerDynamicsCharBound := by
  intro p ka E _ _ _ hS r hr hrp x hx hpr N hN s hs b b' hbb hroot hcyc
  obtain ⟨C, hC⟩ := hX p ka E hS r hr hrp x hx hpr N hN s hs b b' hbb hroot hcyc
  refine ⟨C, fun c ψ hψ => ?_⟩
  set U := UnramifiedCharSubgroup p r c N x with hU
  have : Finite U := by
    have := (hF p ka E hS r hr hrp x hx N hN c).to_subtype
    exact this
  set k := PadicInt.appr b' c with hk
  let TU : U →* U := ((TwistedConjSubOne hs (r ^ c) k).comp U.subtype).codRestrict U
    (fun φ => twistedConjSubOne_mem hs r c k φ φ.2)
  have kill : ∀ g : U, g ^ (r ^ c) = 1 := by
    intro g
    apply Subtype.ext
    ext h
    show (g : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) h ^ (r ^ c) = 1
    exact multiplicative_zmod_pow_self₃ _ _
  let Fx := {φ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)) //
    IsUnramifiedCharModPrimePow p r c N x φ ∧ ∀ h : GeometricSpanWith p N x,
      φ h = φ ⟨s * h * s⁻¹, (hs h).mp h.2⟩ ^ (PadicInt.appr b' c)}
  have : Finite Fx := Finite.of_injective (fun y : Fx => (⟨y.1, y.2.1⟩ : U))
    (fun a b hab => by
      have := congrArg (fun u : U => (u : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)))) hab
      exact Subtype.ext this)
  have hker : ∀ g : TU.ker, ∀ h : GeometricSpanWith p N x,
      (g.1 : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) h =
        (g.1 : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) ⟨s * h * s⁻¹, (hs h).mp h.2⟩ ^ k := by
    intro g h
    have e : TwistedConjSubOne hs (r ^ c) k (g.1 : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) h = 1 := by
      have := congrArg (fun φ : U => (φ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) h)
        (MonoidHom.mem_ker.mp g.2)
      exact this
    rw [twistedConjSubOne_apply] at e
    exact (mul_inv_eq_one.mp e).symm
  let f : TU.ker → Fx := fun g => ⟨g.1.1, g.1.2, hker g⟩
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg (fun z : Fx => z.1) hab
    apply Subtype.ext; apply Subtype.ext
    exact this
  obtain ⟨y, hy⟩ := exists_map_eq_pow_of_card_ker_le TU r c C hr.out
    ((Nat.card_le_card_of_injective f hf).trans (hC c)) kill ⟨ψ, hψ⟩
  refine ⟨y.1, y.2, fun h => ?_⟩
  have e := congrArg (fun φ : U => (φ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) h) hy
  change TwistedConjSubOne hs (r ^ c) k (y : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c))) h =
    ψ h ^ (r ^ C) at e
  rw [twistedConjSubOne_apply] at e
  rw [← e, inv_mul_cancel_right]

end G
end PadicSections
