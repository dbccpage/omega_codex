import Mathlib

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

section Single

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

def af1_NoPTorsion : Prop := ∀ r : R, (p : R) * r = 0 → r = 0

def isSemiperfectModP : Prop := Function.Surjective (frobenius (ModP R p) p)

def af1_IsKerGen (ξ : WittVector p (PreTilt R p)) : Prop :=
  fontaineTheta R p ξ = 0 ∧
    ∀ x : PreTilt R p, PreTilt.coeff 0 x = 0 → ∃ y, x = ξ.coeff 0 * y

def af1_KerTheta : Prop :=
  ∀ ξ : WittVector p (PreTilt R p), af1_NoPTorsion R p → af1_IsKerGen R p ξ →
    RingHom.ker (fontaineTheta R p) = span {ξ}

def af1_QuotXi : Prop :=
  ∀ ξ : WittVector p (PreTilt R p), af1_NoPTorsion R p → isSemiperfectModP R p →
    af1_IsKerGen R p ξ →
    ∃ e : (WittVector p (PreTilt R p) ⧸ span {ξ}) ≃+* R,
      ∀ a, e (Ideal.Quotient.mk _ a) = fontaineTheta R p a

def af1_XiSquare : Prop :=
  ∀ ξ : WittVector p (PreTilt R p), af1_NoPTorsion R p → isSemiperfectModP R p →
    af1_IsKerGen R p ξ → ξ.coeff 0 ∈ nonZeroDivisors (PreTilt R p) →
    ξ ∈ nonZeroDivisors (WittVector p (PreTilt R p)) ∧
    ∃ θ₂ : (WittVector p (PreTilt R p) ⧸ span {ξ ^ 2}) →+* R,
      (∀ a, θ₂ (Ideal.Quotient.mk _ a) = fontaineTheta R p a) ∧
      RingHom.ker θ₂ = (span {ξ}).map (Ideal.Quotient.mk (span {ξ ^ 2})) ∧
      ∃ e : R ≃+ RingHom.ker θ₂,
        ∀ a, ((e (fontaineTheta R p a) : RingHom.ker θ₂) :
          WittVector p (PreTilt R p) ⧸ span {ξ ^ 2}) = Ideal.Quotient.mk _ (ξ * a)

def af1_KerGenExists : Prop :=
  ∀ (ϖ : PreTilt R p) (u : Rˣ), isSemiperfectModP R p →
    ϖ.untilt = (p : R) * u →
    (∀ x : PreTilt R p, PreTilt.coeff 0 x = 0 → ∃ y, x = ϖ * y) →
    ∃ v : WittVector p (PreTilt R p), fontaineTheta R p v = ((u⁻¹ : Rˣ) : R) ∧
      IsUnit (v.coeff 0) ∧
      af1_IsKerGen R p ((p : WittVector p (PreTilt R p)) - teichmuller p ϖ * v)

def af1_Teich : Prop :=
  (∀ ε : PreTilt R p, ε ≠ 1 → teichmuller p ε - 1 ≠ 0) ∧
  (∀ ε : PreTilt R p, ε.untilt = 1 → fontaineTheta R p (teichmuller p ε - 1) = 0) ∧
  (∀ x : PreTilt R p, fontaineTheta R p (teichmuller p x) = x.untilt)

def periodGeneratesKernelModSq : Prop :=
  ∀ (ξ : WittVector p (PreTilt R p)) (ε : PreTilt R p), af1_NoPTorsion R p →
    af1_IsKerGen R p ξ → ε.untilt = 1 →
    ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε).untilt - 1 ∈ nonZeroDivisors R →
    (∑ i ∈ Finset.range p,
      teichmuller p ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε) ^ i).coeff 0
        ∈ nonZeroDivisors (PreTilt R p) →
    (∀ x : PreTilt R p, PreTilt.coeff 0 x = 0 → ∃ y, x = (∑ i ∈ Finset.range p,
      teichmuller p ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε) ^ i).coeff 0 * y) →
    fontaineTheta R p (teichmuller p ε - 1) = 0 ∧
    ∃ a : WittVector p (PreTilt R p), teichmuller p ε - 1 = ξ * a ∧
      ∃ u : Rˣ, fontaineTheta R p a =
        u * (((_root_.frobeniusEquiv (PreTilt R p) p).symm ε).untilt - 1)

end Single

section Natural

variable (p : ℕ) [Fact p.Prime]

def af1_modPMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ModP R p →+* ModP S p :=
  Ideal.quotientMap (span {(p : S)}) f (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _)

def af1_tiltMap {R S : Type*} [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)]
    [Fact ¬IsUnit (p : S)] (f : R →+* S) : PreTilt R p →+* PreTilt S p :=
  Perfection.map p (af1_modPMap p f)

def af1_ThetaNatural : Prop :=
  ∀ (R S : Type*) [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S] (f : R →+* S),
    (fontaineTheta S p).comp (WittVector.map (af1_tiltMap p f)) = f.comp (fontaineTheta R p)

end Natural

end

end AbsoluteGrothendieck.GaussFields.H1
