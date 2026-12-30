import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.GaussRingValueGroup

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K] {w : ValuationSubring K} {Y : Type} [Field Y] [Algebra K Y]
  {Y₀ : Type} [Field Y₀] [Algebra (IsLocalRing.ResidueField w) Y₀]
  {p : ℕ} {Φ : Polynomial (Polynomial w)} {z y : Y} {z₀ y₀ : Y₀}

def ValuationSubringRestrictEnd (θ : K →+* K) (hθ : ∀ c ∈ w, θ c ∈ w) : w →+* w where
  toFun c := ⟨θ c, hθ c c.2⟩
  map_one' := Subtype.ext (map_one θ)
  map_mul' a b := Subtype.ext (map_mul θ (a : K) b)
  map_zero' := Subtype.ext (map_zero θ)
  map_add' a b := Subtype.ext (map_add θ (a : K) b)

def BivariateSubstitution (θ : K →+* K) (hθ : ∀ c ∈ w, θ c ∈ w) (Pz Py : Polynomial (Polynomial w)) :
    Polynomial (Polynomial w) →+* Polynomial (Polynomial w) :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (C.comp (C.comp (ValuationSubringRestrictEnd θ hθ))) Pz) Py

theorem comp_bivariateEval_eq_comp_bivariateSubstitution {L : Type} [Field L] (ι : w →+* L) (a b : L) (θ : K →+* K)
    (hθ : ∀ c ∈ w, θ c ∈ w) (Pz Py : Polynomial (Polynomial w)) (φ : L →+* L)
    (hc : ∀ c : w, φ (ι c) = ι (ValuationSubringRestrictEnd θ hθ c))
    (ha : φ a = BivariateEval ι a b Pz) (hb : φ b = BivariateEval ι a b Py) :
    φ.comp (BivariateEval ι a b) = (BivariateEval ι a b).comp (BivariateSubstitution θ hθ Pz Py) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext c
      simp only [RingHom.comp_apply, bivariateEval_CC, BivariateSubstitution,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [hc]
      try exact (bivariateEval_CC ι a b _).symm
    · simp only [RingHom.comp_apply, bivariateEval_C_X, BivariateSubstitution,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
      exact ha
  · simp only [RingHom.comp_apply, bivariateEval_X, BivariateSubstitution,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact hb

theorem gaussRing_residue_equivariant (H : IsGaussReductionData w p Φ z y z₀ y₀) (φ : Y →+* Y) (θ : K →+* K)
    (hθ : ∀ c ∈ w, θ c ∈ w) (hφc : ∀ c : K, φ (algebraMap K Y c) = algebraMap K Y (θ c))
    (ψ : Y₀ →+* Y₀)
    (hψc : ∀ (c : K) (hc : c ∈ w), ψ (algebraMap (IsLocalRing.ResidueField w) Y₀
      (IsLocalRing.residue w ⟨c, hc⟩)) = algebraMap (IsLocalRing.ResidueField w) Y₀
        (IsLocalRing.residue w ⟨θ c, hθ c hc⟩))
    (Pz Py : Polynomial (Polynomial w)) (hz : φ z = GaussGenericEval w z y Pz)
    (hy : φ y = GaussGenericEval w z y Py) (hz₀ : ψ z₀ = GaussSpecialEval w z₀ y₀ Pz)
    (hy₀ : ψ y₀ = GaussSpecialEval w z₀ y₀ Py) (a : Y) (ha : a ∈ CurveGaussRing H) :
    ∃ h : φ a ∈ CurveGaussRing H,
      GaussRingResidueHom H ⟨φ a, h⟩ = ψ (GaussRingResidueHom H ⟨a, ha⟩) := by
  have c1 := comp_bivariateEval_eq_comp_bivariateSubstitution ((algebraMap K Y).comp w.subtype) z y θ hθ Pz Py φ
    (fun c => hφc c) hz hy
  have c2 := comp_bivariateEval_eq_comp_bivariateSubstitution ((algebraMap (IsLocalRing.ResidueField w) Y₀).comp
    (IsLocalRing.residue w)) z₀ y₀ θ hθ Pz Py ψ (fun c => hψc c c.2) hz₀ hy₀
  have e1 : ∀ P, φ (GaussGenericEval w z y P) =
      GaussGenericEval w z y (BivariateSubstitution θ hθ Pz Py P) := fun P => by
    have := congrArg (fun g => g P) c1; simpa using this
  have e2 : ∀ P, ψ (GaussSpecialEval w z₀ y₀ P) =
      GaussSpecialEval w z₀ y₀ (BivariateSubstitution θ hθ Pz Py P) := fun P => by
    have := congrArg (fun g => g P) c2; simpa using this
  obtain ⟨P, Q, hQ, rfl⟩ := (mem_curveGaussRing_iff H).1 ha
  have hQ' : GaussSpecialEval w z₀ y₀ (BivariateSubstitution θ hθ Pz Py Q) ≠ 0 := by
    rw [← e2]; exact (map_ne_zero ψ).2 hQ
  have hφa : φ (GaussGenericEval w z y P / GaussGenericEval w z y Q) =
      GaussGenericEval w z y (BivariateSubstitution θ hθ Pz Py P) /
        GaussGenericEval w z y (BivariateSubstitution θ hθ Pz Py Q) := by
    rw [map_div₀, e1, e1]
  refine ⟨⟨_, _, hQ', hφa⟩, ?_⟩
  rw [gaussRingResidueHom_eq H _ hQ' hφa, gaussRingResidueHom_eq H _ hQ rfl, map_div₀, e2, e2]

end G
end PadicSections
