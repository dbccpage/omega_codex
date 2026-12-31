import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.Reduction
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.FrobeniusLiftFixingFiniteSet
open Classical PadicSections.G.SectionDatumSenTheory PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction

variable {l : ℕ} [Fact l.Prime]

theorem iso_pow {σ : Au l} (h : Iso σ) (n : ℕ) (z : ℂ_[l]) : ‖(σ ^ n) z‖ = ‖z‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', show (σ * σ ^ n) z = σ ((σ ^ n) z) from rfl, h, ih]

theorem frob_pow {σ : Au l} {f : ℕ} (h : Iso σ) (hσ : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ f‖ < 1)
    (n : ℕ) (x : ℂ_[l]) (hx : ‖x‖ ≤ 1) : ‖(σ ^ (n + 1)) x - x ^ l ^ ((n + 1) * f)‖ < 1 := by
  induction n with
  | zero => simpa using hσ x hx
  | succ n ih =>
    have hy : ‖(σ ^ (n + 1)) x‖ ≤ 1 := by rw [iso_pow h]; exact hx
    have hz : ‖x ^ l ^ ((n + 1) * f)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    have e : (σ ^ (n + 1 + 1)) x - x ^ l ^ ((n + 1 + 1) * f) =
        (σ ((σ ^ (n + 1)) x) - ((σ ^ (n + 1)) x) ^ l ^ f) +
        (((σ ^ (n + 1)) x) ^ l ^ f - (x ^ l ^ ((n + 1) * f)) ^ l ^ f) := by
      rw [← pow_mul, ← pow_add, show (n + 1 + 1) * f = (n + 1) * f + f by ring,
        pow_succ' σ (n + 1)]
      show σ ((σ ^ (n + 1)) x) - _ = _
      ring
    rw [e]
    exact lt_add (hσ _ hy) (pw hy hz ih _)

theorem exists_frobenius_lift_fixing_finite_set (hFB : FrobeniusLiftExists₂) {k : Type} [Field k] (ι : k →+* ℂ_[l]) (hSt : IsStableAlgClosedEmbedding ι) (S : Finset k) :
    ∃ (g : k ≃+* k) (f : ℕ), 0 < f ∧ (∀ c ∈ S, g c = c) ∧
      ∀ c, (‖ι c‖ ≤ 1 ↔ ‖ι (g c)‖ ≤ 1) ∧ (‖ι c‖ ≤ 1 → ‖ι (g c - c ^ l ^ (4 * f))‖ < 1) := by
  have hint : ∀ x ∈ ((S.image ι : Finset ℂ_[l]) : Set ℂ_[l]), IsIntegral ℚ_[l] x := by
    intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨c, -, rfl⟩ := hx
    exact (hSt.2.1 c).isIntegral
  haveI := IntermediateField.finiteDimensional_adjoin hint
  let kk : FinitePadicSubfield l := ⟨IntermediateField.adjoin ℚ_[l] ((S.image ι : Finset ℂ_[l]) : Set ℂ_[l]), inferInstance⟩
  obtain ⟨σ, f, hf, hGk, hfr⟩ := (hFB l).1 kk
  obtain ⟨g, hg⟩ := hSt.2.2 σ hGk.1
  have hgn : ∀ (n : ℕ) c, ι ((g ^ n) c) = (σ ^ n) (ι c) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      rw [pow_succ, show (g ^ n * g) c = (g ^ n) (g c) from rfl, ih, hg]
      rfl
  refine ⟨g ^ 4, f, hf, fun c hc => ?_, fun c => ⟨?_, fun hc => ?_⟩⟩
  · have hm : ι c ∈ kk.1 := IntermediateField.subset_adjoin _ _ (by
      rw [Finset.coe_image]; exact ⟨c, hc, rfl⟩)
    apply ι.injective
    rw [hgn, show (4 : ℕ) = 3 + 1 from rfl]
    have h1 : ∀ n : ℕ, (σ ^ n) (ι c) = ι c := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', show (σ * σ ^ n) (ι c) = σ ((σ ^ n) (ι c)) from rfl, ih, hGk.2 _ hm]
    exact h1 _
  · rw [hgn, iso_pow hGk.1]
  · rw [map_sub, map_pow, hgn]
    have := frob_pow hGk.1 hfr 3 (ι c) hc
    simpa using this

end PadicSections.G.ArtinSchreierPicard.FrobeniusLiftFixingFiniteSet
