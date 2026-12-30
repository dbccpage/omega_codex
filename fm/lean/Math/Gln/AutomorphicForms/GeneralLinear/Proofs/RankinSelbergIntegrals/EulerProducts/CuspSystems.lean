import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerProducts.StrictParameterBound

open NumberField IsDedekindDomain RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergPartialProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergIntegrals

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.St_one → TwistsAndConjugates.ConjugateFormExists → TwistsAndConjugates.St_det → TwistsAndConjugates.St_tw → St_herm → St_log → St_self → SatakeTheoryBasicProperties := by
  intro hq1 hone hcj hdet htw hherm hlog hself k _ _
  have cusp_iff : ∀ (S : Finset (Pl k)) (a : Sys k),
      satakeSystemTheory.Cusp S a ↔ ∃ f : Form k, ∀ v ∉ S, Sat v f.φ (a v) := fun _ _ => Iff.rfl
  have hinf : Infinite (Pl k) := (hq1 k).2.1
  obtain ⟨f1, hf1⟩ := hone k
  have htw' : ∀ (S : Finset (Pl k)) (a : Sys k) (e : Pl k → ℂ),
      satakeSystemTheory.Cusp S a → satakeSystemTheory.Cusp S (ch e) → satakeSystemTheory.Cusp S (tw a e) := by
    intro S a e ha he
    obtain ⟨f, hf⟩ := (cusp_iff _ _).1 ha
    obtain ⟨χ, hχ⟩ := (cusp_iff _ _).1 he
    obtain ⟨v0, hv0⟩ := Infinite.exists_notMem_finset S
    have hn : χ.n = 1 := by
      have := (hχ v0 hv0).1
      simpa [ch] using this.symm
    obtain ⟨g, hg⟩ := htw k f χ hn
    exact (cusp_iff _ _).2 ⟨g, fun v hv => hg v (a v) (e v) (hf v hv) (hχ v hv)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, htw', ?_, ?_, ?_, ?_⟩
  · intro S S' a hSS ha
    obtain ⟨f, hf⟩ := (cusp_iff _ _).1 ha
    exact (cusp_iff _ _).2 ⟨f, fun v hv => hf v (fun h => hv (hSS h))⟩
  · intro S a b hab ha
    obtain ⟨f, hf⟩ := (cusp_iff _ _).1 ha
    exact (cusp_iff _ _).2 ⟨f, fun v hv => hab v hv ▸ hf v hv⟩
  · intro S
    exact (cusp_iff _ _).2 ⟨f1, fun v _ => hf1 v⟩
  · intro S a ha
    obtain ⟨f, hf⟩ := (cusp_iff _ _).1 ha
    obtain ⟨g, hg⟩ := hcj k f
    exact (cusp_iff _ _).2 ⟨g, fun v hv => hg v _ (hf v hv)⟩
  · intro S a ha
    obtain ⟨f, hf⟩ := (cusp_iff _ _).1 ha
    obtain ⟨ω, hω⟩ := hdet k f
    exact (cusp_iff _ _).2 ⟨ω, fun v hv => (hω v _ (hf v hv)).1⟩
  · intro S e i he
    induction i with
    | zero => exact (cusp_iff _ _).2 ⟨f1, fun v _ => by simpa [ch] using hf1 v⟩
    | succ i ih =>
      obtain ⟨g, hg⟩ := (cusp_iff _ _).1 (htw' S _ e ih he)
      exact (cusp_iff _ _).2 ⟨g, fun v hv => by simpa [ch, tw, pow_succ] using hg v hv⟩
  · intro S a ha
    obtain ⟨f, hf⟩ := (cusp_iff _ _).1 ha
    exact ⟨f.n, f.pos, fun v hv => (hf v hv).1⟩
  · intro S a ha v hv
    obtain ⟨f, hf⟩ := (cusp_iff _ _).1 ha
    obtain ⟨ω, hω⟩ := hdet k f
    have h1 := (hω v _ (hf v hv)).2
    refine ⟨h1, fun z hz h0 => ?_⟩
    rw [Multiset.prod_eq_zero (h0 ▸ hz)] at h1
    simp at h1
  · intro S a ha v hv
    obtain ⟨f, hf⟩ := (cusp_iff _ _).1 ha
    have h1 := hherm k f v (a v) (hf v hv)
    refine ⟨?_, strict hq1 hlog hself S a ha v hv⟩
    calc (a v).map (·⁻¹) = ((a v).map (fun z => (conj z)⁻¹)).map conj := by
          rw [Multiset.map_map]
          refine Multiset.map_congr rfl fun z _ => ?_
          simp [map_inv₀]
      _ = (a v).map conj := by rw [h1]

end GeneralLinearForms.Proofs₂.RankinSelbergPartialProducts
