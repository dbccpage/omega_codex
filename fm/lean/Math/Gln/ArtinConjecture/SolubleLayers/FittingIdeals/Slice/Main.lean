import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.FixedPrimes
namespace ArtinSoluble.R
open Polynomial Iwasawa

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

variable (D) in
theorem Setting.mem_closure_frob {S : Set (Place p)} (hS : IsLevel D.K S) {g : D.GK} (hg : eps p g = 1) :
    g ∈ closure {φ : D.GK | ∃ w ∉ S, D.Good w ∧ w.IsDeep D.K ∧ w.IsFrob D.K φ} := Nine.mem_closure_frob D hS hg

variable (D) in
theorem Setting.exists_gram_V₀ : ∃ g : ZMod p × ZMod p → D.GK, (∀ i, eps p (g i) = 1) ∧
    (Matrix.of fun i k => (D.V₀ (g i * g k)).trace).det ≠ 0 := Nine.exists_gram_V₀ D

namespace MainRep
variable {X : Slice D} (M : MainRep X) (hX : X.Laws)
include hX

theorem charpolyRev_frob {w : Place p} (hw : w ∉ D.R) (hg : D.Good w) (hd : w.IsDeep D.K) {φ : D.GK}
    (hφ : w.IsFrob D.K φ) : (M.ρ φ).charpolyRev = (X.H w).map (algebraMap X.Λ M.A) :=
  Nine.charpolyRev_frob M hX (fun h => h.elim hg.1 hw) hg hd hφ

theorem main_good (t b : Bool) {S : Set (Place p)} (hS : D.IsGoodModulus S) :
    Associated (mapCoeff _ (algebraMap X.Λ M.A) (X.Θ t b S))
      ((D.univ (M.ρ.twist (D.halfEps M.A)) b S).SelmerDeterminant (Iwasawa M.A (Cl D.K.toSubgroup S)) (D.side t) S) :=
  Nine.main_good M hX t b hS

theorem exists_trace {g : D.GK} (hg : eps p g = 1) :
    ∃ l : X.Λ, algebraMap X.Λ M.A l = (M.ρ g).trace ∧ Ideal.Quotient.mk X.𝔓 l = (X.V g).trace := Nine.exists_trace M hX hg

theorem gram_ne_zero {g : ZMod p × ZMod p → D.GK} (hg : ∀ i, eps p (g i) = 1)
    (h : (Matrix.of fun i k => (D.V₀ (g i * g k)).trace).det ≠ 0) :
    (Matrix.of fun i k => (M.ρ (g i * g k)).trace).det ≠ 0 := Nine.gram_ne_zero M hX hg h

theorem trace_conjugate_eq_trace_inv (g : D.GK) : (M.ρ (D.cK g)).trace = (M.ρ g⁻¹).trace := Nine.trace_conjugate_eq_trace_inv M hX g

theorem patching {w : Place p} (hw : w ∈ D.R) {τ φ : D.GK} (hq : Marked.IsOver ⟨w, τ, φ⟩ D.K) :
    (M.ρ φ).charpolyRev = (X.Hplus ⟨w, τ, φ⟩ * X.Hminus ⟨w, τ, φ⟩).map (algebraMap X.Λ M.A) ∧
    ∀ e : X.Λ[X], (X.Hplus ⟨w, τ, φ⟩).reverse ∣ e → (X.Hminus ⟨w, τ, φ⟩).reverse ∣ 1 - e →
      M.ρ τ = 1 + (algebraMap X.Λ M.A (X.δ ⟨w, τ, φ⟩) - 1) • aeval (M.ρ φ) (e.map (algebraMap X.Λ M.A)) :=
  Nine.patching M hX hw hq

end MainRep
end ArtinSoluble.R
