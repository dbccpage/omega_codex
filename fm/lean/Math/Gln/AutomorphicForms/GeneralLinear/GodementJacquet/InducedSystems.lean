import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IsobaricUniqueness
import Gln.AutomorphicForms.GeneralLinear.Group01.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis

section
variable {k : Type} [Field k] [NumberField k] (m : Multiset (ℝ × Form k × Sys k))
def shiftedSatakeUnion (v : Pl k) : Multiset ℂ := m.bind fun x => (x.2.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ))
def MembersHaveParameters (S : Finset (Pl k)) : Prop := ∀ x ∈ m, Par x.2.1 S x.2.2
def lsm (P : Form k → (k →+* ℂ) → Multiset (ℤ × ℂ)) (τ : k →+* ℂ) : Multiset (ℤ × ℂ) := m.bind fun x => shR (P x.2.1 τ) x.1
def ag (m : ℕ) (t : InfinitePlace k → ℝ) (x : EE k) : ℂ := om (fun _ => 2 * m) x * exp (I * (∑ w, t w * w.mult * Real.log ‖cz w x‖ : ℝ))
def Gen (t : InfinitePlace k → ℝ) : Prop := ∀ w w' w'', t w' + t w'' = 2 * t w → w' = w
variable (k) in
def ind {K : Type} [Field K] [NumberField K] [Algebra k K] (c : Sys K) : Sys k := fun v =>
  ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 k) = v}, (c w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)))
end

def St_fib : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (v : Pl k), ∃ T : Finset (Pl K),
  (∀ w, w ∈ T ↔ w.under (𝓞 k) = v) ∧ ∑ w ∈ T, w.asIdeal.ramificationIdx (𝓞 k) * w.asIdeal.inertiaDeg (𝓞 k) = Module.finrank k K ∧
  (∀ w ∈ T, 0 < w.asIdeal.ramificationIdx (𝓞 k)) ∧
  ∀ c : Sys K, ind k c v = ∑ w ∈ T, (c w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)))
def ExistsGenericCharacterTrivialOnUnits : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ (m : ℕ) (t : InfinitePlace k → ℝ), 0 < m ∧ Gen t ∧
  ∀ u : (𝓞 k)ˣ, ag m t (mixedEmbedding k ((u : 𝓞 k) : k)) = 1
def WeakInductionHasNoShift : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (f : Form K) S a (m : Multiset (ℝ × Form k × Sys k)) T,
  Par f S a → MembersHaveParameters m T → (∀ᶠ v in cofinite, shiftedSatakeUnion m v = ind k a v) → ∀ x ∈ m, x.1 = 0

end GeneralLinearForms.GodementJacquet
