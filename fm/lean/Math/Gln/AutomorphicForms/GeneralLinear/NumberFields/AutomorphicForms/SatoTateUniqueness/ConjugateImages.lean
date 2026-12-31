import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CharacterStabiliserLemmas

open Subgroup
namespace GeneralLinearForms.Unique.Image
open CosetP CharacterStabilisers

theorem s_conj (h1 : St_char) : St_conj := by
  intro G G' Γ _ γ γ' S hS Φ Q A d ρ ρ' ⟨h, _⟩ up le tw
  obtain ⟨-, cA, AZ, ΦQ, AQ, onto, sg⟩ := id up
  have t (p) (m : p ∈ Q) : tr ρ p.1 = tr ρ' p.2 := by
    obtain ⟨a, ha, s⟩ := sg p m
    simpa [tr, mem_continuousHomKer_iff.1 (le ha)] using tw _ _ (s.2 _ (mem_sup_left (mem_zpowers _)))
  obtain ⟨B, hB⟩ := (h1 ((G.prod G').sub Q.topologicalClosure isClosed_closure)).2.2.2 d (ρ.comp ((ContinuousMonoidHom.fst G G').comp (incl _)))
    (ρ'.comp ((ContinuousMonoidHom.snd G G').comp (incl _))) (funext fun p => closure_minimal (t := {p : G × G' | tr ρ p.1 = tr ρ' p.2}) t
      (isClosed_eq ((isCh_tr_rep ρ).continuous.comp continuous_fst) ((isCh_tr_rep ρ').continuous.comp continuous_snd)) p.2)
  have k (g g') (m : (g, g') ∈ Q) : (γ g, B * ρ g * B⁻¹) = (γ' g', ρ' g') := Prod.ext (P.same (upto_le hS h up m)) (hB ⟨_, Q.le_topologicalClosure m⟩).symm
  refine ⟨B, Set.Subset.antisymm ?_ ?_, fun g => ?_⟩
  · rintro _ ⟨g, rfl⟩
    exact (onto g).imp fun _ m => (k _ _ m).symm
  · rintro _ ⟨g', rfl⟩
    obtain ⟨g, e⟩ := hS.1.1 (γ' g')
    obtain ⟨y, m⟩ := onto g
    obtain ⟨x, n⟩ := ex2 h (show y⁻¹ * g' ∈ componentMapKernel γ' by rw [mem_continuousHomKer_iff, map_mul, map_inv, ← e, ← P.same (upto_le hS h up m), inv_mul_cancel])
    exact ⟨g * x, k _ _ (by simpa using mul_mem m (ΦQ n))⟩
  obtain ⟨g', m⟩ := onto g
  obtain ⟨a, ha, s⟩ := sg _ m
  obtain ⟨a', n⟩ := Φ_G0 hS h (AZ ha).1
  have q : (a, a')⁻¹ * ((a, 1) * (g, g')) = (g, a'⁻¹ * g') := by simp
  exact ⟨_, s.2 _ (q ▸ mul_mem (mem_sup_right (inv_mem n)) (mem_sup_left (mem_zpowers _))),
    congrArg Prod.snd (k _ _ (q ▸ mul_mem (inv_mem (ΦQ n)) (mul_mem (AQ a ha) m)))⟩

end GeneralLinearForms.Unique.Image
