import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.CompositePreimage
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

def cyclotomicTowerUnion₂ (l : ℕ) [Fact l.Prime] (N : ℕ) : Set ℂ_[l] := {x | ∃ j, x ∈ PadicCyclotomicLayer l (N + j)}

def cyclotomicLevel (N : ℕ) (x : ℂ_[l]) : ℕ := if h : ∃ j, x ∈ PadicCyclotomicLayer l (N + j) then Nat.find h else 0

def normalizedTraceOnUnion (N : ℕ) (x : ℂ_[l]) : ℂ_[l] := normalizedTraceComposite N (cyclotomicLevel N x) x

def subOneInverseOnUnion (γ : Au l) (N : ℕ) (x : ℂ_[l]) : ℂ_[l] := subOneInverseComposite γ N (cyclotomicLevel N x) x

theorem cyclotomicLevel_spec {N : ℕ} {x : ℂ_[l]} {j : ℕ} (hx : x ∈ PadicCyclotomicLayer l (N + j)) :
    cyclotomicLevel N x ≤ j ∧ x ∈ PadicCyclotomicLayer l (N + cyclotomicLevel N x) := by
  have h : ∃ j, x ∈ PadicCyclotomicLayer l (N + j) := ⟨j, hx⟩
  unfold cyclotomicLevel; rw [dif_pos h]
  exact ⟨Nat.find_min' h hx, Nat.find_spec h⟩

section
variable (hG1 : G1) (ν : ℕ) (hν : 2 ≤ ν) (γ : Au l) (hγ : Iso γ) (hc : ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹)
include hG1 hν hγ hc

theorem normalizedTraceComposite_le (N : ℕ) (hN : ν ≤ N) (j : ℕ) (x : ℂ_[l]) (hx : x ∈ PadicCyclotomicLayer l (N + j)) :
    ∀ d, normalizedTraceComposite N (j + d) x = normalizedTraceComposite N j x ∧ subOneInverseComposite γ N (j + d) x = subOneInverseComposite γ N j x := by
  intro d
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    have hx' : x ∈ PadicCyclotomicLayer l (N + (j + d)) := cyclotomicLayer_mono (by omega) hx
    rw [← add_assoc, normalizedTraceComposite_succ_eq hG1 ν hν γ hγ hc (j + d) N hN x hx',
      subOneInverseComposite_succ_eq hG1 ν hν γ hγ hc (j + d) N hN x hx']
    exact ih

theorem normalizedTraceOnUnion_eq (N : ℕ) (hN : ν ≤ N) {j : ℕ} {x : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l (N + j)) :
    normalizedTraceOnUnion N x = normalizedTraceComposite N j x ∧ subOneInverseOnUnion γ N x = subOneInverseComposite γ N j x := by
  obtain ⟨h1, h2⟩ := cyclotomicLevel_spec hx
  obtain ⟨d, hd⟩ : ∃ d, j = cyclotomicLevel N x + d := ⟨j - cyclotomicLevel N x, by omega⟩
  have := normalizedTraceComposite_le hG1 ν hν γ hγ hc N hN _ x h2 d
  rw [← hd] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem cyclotomicTowerUnion₂_props (N : ℕ) (hN : ν ≤ N) :
    (∀ u ∈ cyclotomicTowerUnion₂ l N, normalizedTraceOnUnion N u ∈ PadicCyclotomicLayer l N) ∧
    (∀ u ∈ cyclotomicTowerUnion₂ l N, ∀ v ∈ cyclotomicTowerUnion₂ l N, ∀ c ∈ PadicCyclotomicLayer l N,
      normalizedTraceOnUnion N (c * u + v) = c * normalizedTraceOnUnion N u + normalizedTraceOnUnion N v) ∧
    (∀ u ∈ cyclotomicTowerUnion₂ l N, normalizedTraceOnUnion N (γ u) = γ (normalizedTraceOnUnion N u)) ∧
    (∀ u ∈ cyclotomicTowerUnion₂ l N, ‖chosenPrimitiveRoot l N - 1‖ ^ l * ‖normalizedTraceOnUnion N u‖ ≤ ‖u‖) ∧
    (∀ u ∈ cyclotomicTowerUnion₂ l N, ‖chosenPrimitiveRoot l N - 1‖ ^ (l + l ^ ν) * ‖u - normalizedTraceOnUnion N u‖ ≤ ‖γ u - u‖) ∧
    (∀ u ∈ cyclotomicTowerUnion₂ l N, subOneInverseOnUnion γ N u ∈ cyclotomicTowerUnion₂ l N) ∧
    (∀ u ∈ cyclotomicTowerUnion₂ l N, γ (subOneInverseOnUnion γ N u) - subOneInverseOnUnion γ N u = u - normalizedTraceOnUnion N u) ∧
    (∀ u ∈ cyclotomicTowerUnion₂ l N, normalizedTraceOnUnion N (subOneInverseOnUnion γ N u) = 0) ∧
    (∀ u ∈ cyclotomicTowerUnion₂ l N, ‖chosenPrimitiveRoot l N - 1‖ ^ (l + l ^ ν) * ‖subOneInverseOnUnion γ N u‖ ≤ ‖u‖) ∧
    (∀ u ∈ cyclotomicTowerUnion₂ l N, ∀ v ∈ cyclotomicTowerUnion₂ l N,
      subOneInverseOnUnion γ N (u + v) = subOneInverseOnUnion γ N u + subOneInverseOnUnion γ N v) := by
  have RI := fun j => normalizedTraceProps_all hG1 ν hν γ hγ hc j N hN
  have WI := fun j => subOneInverseProps_all hG1 ν hν γ hγ hc j N hN
  have RE := fun {j : ℕ} {x : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l (N + j)) => normalizedTraceOnUnion_eq hG1 ν hν γ hγ hc N hN hx
  have two : ∀ {u v : ℂ_[l]}, u ∈ cyclotomicTowerUnion₂ l N → v ∈ cyclotomicTowerUnion₂ l N →
      ∃ j, u ∈ PadicCyclotomicLayer l (N + j) ∧ v ∈ PadicCyclotomicLayer l (N + j) := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨max a b, cyclotomicLayer_mono (by omega) ha, cyclotomicLayer_mono (by omega) hb⟩
  have hN0 : PadicCyclotomicLayer l N ≤ PadicCyclotomicLayer l (N + 0) := le_of_eq (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro u ⟨j, hj⟩; rw [(RE hj).1]; exact (RI j).1 u hj
  · intro u hu v hv c hc'
    obtain ⟨j, hu', hv'⟩ := two hu hv
    have hcj : c ∈ PadicCyclotomicLayer l (N + j) := cyclotomicLayer_mono (by omega) hc'
    rw [(RE (add_mem (mul_mem hcj hu') hv')).1, (RE hu').1, (RE hv').1]
    exact (RI j).2.2.1 u v c hu' hv' hc'
  · rintro u ⟨j, hj⟩
    rw [(RE (T3a_stab γ hγ _ u hj)).1, (RE hj).1]; exact (RI j).2.2.2.1 u hj
  · rintro u ⟨j, hj⟩; rw [(RE hj).1]; exact (RI j).2.2.2.2.1 u hj
  · rintro u ⟨j, hj⟩; rw [(RE hj).1]; exact (RI j).2.2.2.2.2 u hj
  · rintro u ⟨j, hj⟩; rw [(RE hj).2]; exact ⟨j, (WI j).1 u hj⟩
  · rintro u ⟨j, hj⟩; rw [(RE hj).2, (RE hj).1]; exact (WI j).2.1 u hj
  · rintro u ⟨j, hj⟩
    rw [(RE hj).2, (RE ((WI j).1 u hj)).1]; exact (WI j).2.2.1 u hj
  · rintro u ⟨j, hj⟩; rw [(RE hj).2]; exact (WI j).2.2.2.1 u hj
  · intro u hu v hv
    obtain ⟨j, hu', hv'⟩ := two hu hv
    rw [(RE (add_mem hu' hv')).2, (RE hu').2, (RE hv').2]
    exact (WI j).2.2.2.2 u hu' v hv'

end

end PadicSections.G.SectionDatumSenTheory
