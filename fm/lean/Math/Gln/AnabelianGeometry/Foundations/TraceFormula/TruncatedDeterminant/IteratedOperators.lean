import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TruncatedDeterminant.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {k V R : Type} [Field k] [AddCommGroup V] [Module k V] [CommRing R] [Module R V]

def smulLinearMap (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (r : R) :
    V →ₗ[k] V where
  toFun v := r • v
  map_add' := smul_add r
  map_smul' c v := by simp only [RingHom.id_apply]; exact (hc c r v).symm

def smulPowLinearMap (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) (Φ : V →ₗ[k] V)
    (r : ℕ → R) (n : ℕ) : V →ₗ[k] V :=
  (smulLinearMap hc (r n)).comp (Φ ^ n)

theorem smulPowLinearMap_apply (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v))
    (Φ : V →ₗ[k] V) (r : ℕ → R) (n : ℕ) (v : V) :
    smulPowLinearMap hc Φ r n v = r n • (⇑Φ)^[n] v := by
  simp [smulPowLinearMap, smulLinearMap, Module.End.pow_apply]

open Classical in
def smulPowQuotientMap (U : ℕ → Submodule k V) (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v))
    (Φ : V →ₗ[k] V) (r : ℕ → R) (j n : ℕ) : Module.End k (V ⧸ U j) :=
  if h : U j ≤ (U j).comap (smulPowLinearMap hc Φ r n) then (U j).mapQ (U j) (smulPowLinearMap hc Φ r n) h
  else 0

theorem smulPowQuotientMap_mk₂ (U : ℕ → Submodule k V)
    (hc : ∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v))
    (Φ : V →ₗ[k] V) (r : ℕ → R) (j n : ℕ) (h : U j ≤ (U j).comap (smulPowLinearMap hc Φ r n)) (v : V) :
    smulPowQuotientMap U hc Φ r j n (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (r n • (⇑Φ)^[n] v) := by
  rw [smulPowQuotientMap, dif_pos h, Submodule.mapQ_apply, smulPowLinearMap_apply]

theorem iterate_smul_of_semilinear₂ (Φ : V →ₗ[k] V) (σ : R →+* R) (hσ : ∀ (r : R) (v : V), Φ (r • v) = σ r • Φ v)
    (n : ℕ) (r : R) (v : V) : (⇑Φ)^[n] (r • v) = (⇑σ)^[n] r • (⇑Φ)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, hσ]

theorem iterate_mem_of_level_raising (U : ℕ → Submodule k V) (hU : Antitone U) (Q : ℕ) (Φ : V →ₗ[k] V)
    (hΦ : ∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) (hQ : 2 ≤ Q) (n j : ℕ) (v : V) (hv : v ∈ U j) :
    (⇑Φ)^[n] v ∈ U j := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hU (by nlinarith) (hΦ j _ ih)

theorem iter_mem2 (U : ℕ → Submodule k V) (hU : Antitone U) (Q : ℕ) (Φ : V →ₗ[k] V)
    (hΦ : ∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) (hQ : 2 ≤ Q) (n j : ℕ) (hn : 1 ≤ n) (v : V)
    (hv : v ∈ U j) : (⇑Φ)^[n] v ∈ U (2 * j) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  exact iterate_mem_of_level_raising U hU Q Φ hΦ hQ n _ _ (hU (by nlinarith) (hΦ j v hv))

end G
end PadicSections
