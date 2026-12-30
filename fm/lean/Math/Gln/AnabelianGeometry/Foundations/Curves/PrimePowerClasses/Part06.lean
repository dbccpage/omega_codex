import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.ReductionMultiplicative
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem scaledResidueOrderFibres_of (hO : ScaledResidueOrderFlow) : ScaledResidueOrderFibres := by
  intro l _ Ω κ F _ _ _ _ b M p hp hfin R hRk hRfr
  obtain ⟨h1, h2, h3⟩ := hO l Ω κ F b M p hp
  let sf : F → (M.SpecialFibrePlace → ℤ) := fun f => if h : HasDivisibleDivisor₂ Ω p f then Classical.choose (h1 f h) else 0
  have hsf : ∀ f, HasDivisibleDivisor₂ Ω p f → M.IsResidueOrder f (sf f) ∧ M.IsFlow₂ (fun w => (sf f w : ZMod p)) := fun f h => by
    simp only [sf, dif_pos h]; exact Classical.choose_spec (h1 f h)
  let σ : F → (M.SpecialFibrePlace → ZMod p) := fun f w => (sf f w : ZMod p)
  let A : Set (M.SpecialFibrePlace → ZMod p) := {s | M.IsFlow₂ s ∧ ∃ f s', HasDivisibleDivisor₂ Ω p f ∧ M.IsResidueOrder f s' ∧ ∀ w, s w = s' w}
  have hAfin : A.Finite := by
    have : Finite ↥{s : M.SpecialFibrePlace → ZMod p | M.IsFlow₂ s} := hfin
    exact Set.Finite.subset (Set.toFinite {s : M.SpecialFibrePlace → ZMod p | M.IsFlow₂ s}) (fun s hs => hs.1)
  have hN : (R.image σ).card ≤ Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s ∧ ∃ f s', HasDivisibleDivisor₂ Ω p f ∧ M.IsResidueOrder f s' ∧ ∀ w, s w = s' w} := by
    show (R.image σ).card ≤ Nat.card ↥A
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun s hs => ?_) hAfin
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
    exact ⟨(hsf f (hRk f hf)).2, f, sf f, hRk f hf, (hsf f (hRk f hf)).1, fun w => rfl⟩
  obtain ⟨T, hTR, hTσ, hcard⟩ := exists_fibre_card_le_mul R σ _ hN
  rcases T.eq_empty_or_nonempty with hT0 | ⟨f0, hf0⟩
  · refine ⟨∅, by simp, fun f hf => by simp at hf, ?_⟩
    simpa [hT0] using hcard
  have hk0 := hRk f0 (hTR hf0)
  have hne0 : f0 ≠ 0 := by obtain ⟨E, hE⟩ := hk0; exact hE.1
  obtain ⟨hfr, hc⟩ := powerInequivalent_image_div p R T hRfr hTR f0 hne0
  refine ⟨T.image (· / f0), ?_, hfr, by rw [hc]; exact hcard⟩
  intro g hg
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
  have hk := hRk f (hTR hf)
  refine ⟨h3 f f0 hk hk0, sf f - sf f0, h2 _ _ _ _ (hsf f hk).1 (hsf f0 hk0).1, fun w => ?_⟩
  have := congrFun (hTσ f hf f0 hf0) w
  rw [Pi.sub_apply]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 this.symm
end PadicSections.G.LocalCurveModels
