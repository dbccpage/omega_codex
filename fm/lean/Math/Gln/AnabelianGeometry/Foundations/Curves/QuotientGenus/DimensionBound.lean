import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.NilpotentKernelBound
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.RiemannRochSpaceStable
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.RiemannRochSpaceRestriction

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem finrank_riemannRoch_le_mul_finrank [IsAlgClosed k] (hF : IsFunField k F) (s : ConstantPreservingAut₃ k F) (hs : e2OverK s)
    (r : ℕ) (hr : r.Prime) (hrk : (r : k) = 0) (hsr : ∀ y : F, (e2PowK s r).σ y = y)
    (hE : IsFunField k (autFixedField₂ s hs)) {x0 : autFixedField₂ s hs} {D0 : HDiv k (autFixedField₂ s hs)}
    (hD0 : IsDivOf k (autFixedField₂ s hs) x0 D0) {D : HDiv k F} (hD : IsDivOf k F (x0 : F) D) (m : ℕ)
    [FiniteDimensional k (LSp (m • PadicSections.O.DivisorPolePart₂ D))] :
    Module.finrank k (LSp (m • PadicSections.O.DivisorPolePart₂ D)) ≤
      r * Module.finrank k (LSp (m • PadicSections.O.DivisorPolePart₂ D0)) := by
  set W := LSp (m • PadicSections.O.DivisorPolePart₂ D) with hWdef
  set L0 := LSp (m • PadicSections.O.DivisorPolePart₂ D0) with hyp198
  set N : Module.End k F := AutLinearMap s hs - 1 with hNdef
  have hx : s.σ (x0 : F) = x0 := x0.2
  have hNap : ∀ y : F, N y = s.σ y - y := fun y => rfl
  have hW : ∀ f ∈ W, N f ∈ W := fun f hf => by
    rw [hNap]
    exact W.sub_mem (aut_mem_riemannRoch_poleDivisor hF s hx hD m hf) hf
  set NW : Module.End k W := N.restrict hW with hNW
  have hpow : ∀ (n : ℕ) (v : W), ((NW ^ n) v : F) = (N ^ n) v := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      rfl
  have hNr : NW ^ r = 0 := by
    ext v
    rw [hpow, hNdef, autLinearMap_sub_one_pow_eq_zero s hs r hr hrk hsr]
    rfl
  have hB := finrank_le_mul_finrank_ker_of_pow_eq_zero NW r hNr
  have hker : ∀ v : W, v ∈ LinearMap.ker NW ↔ s.σ (v : F) = v := by
    intro v
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      have h2 : ((NW v : W) : F) = 0 := by rw [h]; rfl
      have h3 : ((NW v : W) : F) = s.σ v - v := rfl
      rw [h3] at h2
      exact sub_eq_zero.1 h2
    · intro h
      apply Subtype.ext
      change s.σ (v : F) - v = 0
      rw [h, sub_self]
  have hinj : Function.Injective ((autFixedField₂ s hs).val.toLinearMap) := fun a b h => Subtype.ext h
  have heq : (LinearMap.ker NW).map W.subtype = L0.map (autFixedField₂ s hs).val.toLinearMap := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hfix := (hker v).1 hv
      refine ⟨⟨(v : F), hfix⟩, ?_, rfl⟩
      exact (coe_mem_riemannRoch_poleDivisor_iff hF (autFixedField₂ s hs) hE hD0 hD m ⟨(v : F), hfix⟩).1 v.2
    · rintro ⟨f0, hf0, rfl⟩
      have hfW : (f0 : F) ∈ W := (coe_mem_riemannRoch_poleDivisor_iff hF (autFixedField₂ s hs) hE hD0 hD m f0).2 hf0
      refine ⟨⟨(f0 : F), hfW⟩, (hker _).2 f0.2, rfl⟩
  have h1 : Module.finrank k ((LinearMap.ker NW).map W.subtype) =
      Module.finrank k (LinearMap.ker NW) := Submodule.finrank_map_subtype_eq _ _
  have h2 : Module.finrank k (L0.map (autFixedField₂ s hs).val.toLinearMap) = Module.finrank k L0 :=
    (Submodule.equivMapOfInjective _ hinj L0).finrank_eq.symm
  rw [heq, h2] at h1
  rw [← h1] at hB
  exact hB

end G
end PadicSections
