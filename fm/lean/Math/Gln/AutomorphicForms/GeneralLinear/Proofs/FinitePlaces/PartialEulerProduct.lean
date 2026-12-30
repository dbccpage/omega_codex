import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement
import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.EulerFactorNonvanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.PolesUnderSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Topology
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialEulerProductLargerSet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem euler_more {S S' : Finset (Pl k)} {E : Pl k → ℂ → ℂ} {L : ℂ → ℂ} (hSS : S ⊆ S')
    (hE : IsEuler S E L) (hne : ∀ v ∈ S' \ S, ∀ s : ℂ, 2 < s.re → E v (qs v s) ≠ 0) :
    IsEuler S' E (fun s => L s * ∏ v ∈ S' \ S, E v (qs v s)) := by
  intro s hs
  let F : Pl k → ℂ := fun v => (E v (qs v s))⁻¹
  have h1 : HasProd ({v | v ∉ S}.mulIndicator F) (L s) :=
    (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S}) (f := F)).mp (hE s hs)
  let G : Pl k → ℂ := fun v => if v ∈ S' \ S then E v (qs v s) else 1
  have h2 : HasProd G (∏ v ∈ S' \ S, E v (qs v s)) := by
    have : HasProd G (∏ b ∈ S' \ S, G b) := hasProd_prod_of_ne_finset_one (fun b hb => by simp only [G, if_neg hb])
    convert this using 1
    refine Finset.prod_congr rfl fun v hv => ?_
    simp only [G, if_pos hv]
  have h3 := h1.mul h2
  have e : (fun v => {v | v ∉ S}.mulIndicator F v * G v) = {v | v ∉ S'}.mulIndicator F := by
    funext v
    by_cases hv' : v ∈ S'
    · rw [Set.mulIndicator_of_notMem (s := {v | v ∉ S'}) (by simpa using hv')]
      by_cases hv : v ∈ S
      · rw [Set.mulIndicator_of_notMem (s := {v | v ∉ S}) (by simpa using hv), one_mul]
        have : v ∉ S' \ S := fun h => (Finset.mem_sdiff.1 h).2 hv
        simp only [G, if_neg this]
      · rw [Set.mulIndicator_of_mem (s := {v | v ∉ S}) (by simpa using hv)]
        have hm : v ∈ S' \ S := Finset.mem_sdiff.2 ⟨hv', hv⟩
        simp only [G, F, if_pos hm]
        exact inv_mul_cancel₀ (hne v hm s hs)
    · have hv : v ∉ S := fun h => hv' (hSS h)
      rw [Set.mulIndicator_of_mem (s := {v | v ∉ S}) (by simpa using hv),
        Set.mulIndicator_of_mem (s := {v | v ∉ S'}) (by simpa using hv')]
      have : v ∉ S' \ S := fun h => hv' (Finset.mem_sdiff.1 h).1
      simp only [G, if_neg this, mul_one]
  rw [e] at h3
  exact (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S'}) (f := F)).mpr h3

end GeneralLinearForms.Proofs₂.PartialEulerProductLargerSet
