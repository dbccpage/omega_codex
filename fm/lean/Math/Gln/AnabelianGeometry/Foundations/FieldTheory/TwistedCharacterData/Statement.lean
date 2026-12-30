import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationFromCharacter.Statement

namespace PadicSections.G

structure FreeP2Datum where
  Om : Type
  A : Type
  [fOm : Field Om]
  [fA : Field A]
  k0 : Subfield Om
  k : Subfield A
  k0_closed : ∀ x : Om, IsIntegral k0 x → x ∈ k0
  k0_infinite : Infinite k0
  k_closed : ∀ y : A, IsIntegral k y → y ∈ k
  io : k0 →+* k
  DD : Type
  [gDD : AddCommGroup DD]
  AddGroupTorsionFree : ∀ (n : ℕ) (d : DD), n ≠ 0 → n • d = 0 → d = 0
  ka : Omˣ →* Multiplicative DD
  br : Aˣ →* Multiplicative DD
  kernelCondition : ∀ y : Aˣ, br y = 1 ↔ (y : A) ∈ k

attribute [instance] FreeP2Datum.fOm FreeP2Datum.fA FreeP2Datum.gDD

namespace FreeP2Datum

variable (D : FreeP2Datum)

def HasTwistedCharacterValue (u : D.Om) (y : D.A) (si : D.k ≃+* D.k) : Prop :=
  y ∉ D.k ∧ ∀ (h : RatFunc D.k0) (x : D.Omˣ) (y' : D.Aˣ),
    (x : D.Om) = RatFunc.eval D.k0.subtype u h →
    (y' : D.A) = RatFunc.eval ((D.k.subtype).comp ((si : D.k →+* D.k).comp D.io)) y h →
    D.ka x = D.br y'

def GG : Set D.Om := {u | u ∉ D.k0 ∧ ∃ y si, D.HasTwistedCharacterValue u y si}

structure Hyp : Prop where
  nonempty : D.GG.Nonempty
  p0 : ∀ z w : D.Omˣ, (z : D.Om) ∉ D.GG → D.ka z ≠ 1 → (w : D.Om) = z - 1 →
    D.ka w = 1 ∨ D.ka w = D.ka z

end FreeP2Datum

def FreeP2 : Prop :=
  ∀ D : FreeP2Datum, D.Hyp →
    ∃ (si₀ : D.k ≃+* D.k) (g : D.Om → D.A),
      (∀ u ∈ D.GG, D.HasTwistedCharacterValue u (g u) si₀) ∧
      (∀ u ∈ D.GG, ∀ y si, D.HasTwistedCharacterValue u y si → y = g u ∧
        ∀ c : D.k0, si (D.io c) = si₀ (D.io c)) ∧
      ∃ hGG : D.GG.Nonempty, ∃ hoff : ∀ u ∈ D.GG, u ∉ D.k0, ∃ goff : ∀ u ∈ D.GG, g u ∉ D.k,
        let P : FreeP3Datum :=
          { Om := D.Om, A := D.A, k0 := D.k0, k := D.k, k0_closed := D.k0_closed,
            k0_infinite := D.k0_infinite, k_closed := D.k_closed,
            io := (si₀ : D.k →+* D.k).comp D.io, DD := D.DD,
            AddGroupTorsionFree := D.AddGroupTorsionFree, ka := D.ka, br := D.br, kernelCondition := D.kernelCondition,
            GG := D.GG, ElementSetNonempty := hGG, off_set_aux := hoff, g := g, g_off := goff }
        P.Hyp

end PadicSections.G
