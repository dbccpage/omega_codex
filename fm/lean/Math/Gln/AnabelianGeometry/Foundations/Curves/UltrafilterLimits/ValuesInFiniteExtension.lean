import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltrafilterLimits.ValuesUnderAction
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.UltrafilterValuesFiniteExtension
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.UltrafilterValuesUnderAction
open PadicSections.G.ArtinSchreierPicard (Val Ac)

variable {l : ℕ} [Fact l.Prime]

def sup (k₁ k₂ : FinitePadicSubfield l) : FinitePadicSubfield l := ⟨k₁.1 ⊔ k₂.1, by have := k₁.2; have := k₂.2; infer_instance⟩

section S
variable {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (d : ℕ) (Q : ℕ → HPlace Ω F)

theorem orbit_fin (hAc : Ac b.j k τ)
    (hd : ∀ n, {P | ∃ σ, IsIsometryFixingField k σ ∧ P = HPlace.push (τ σ) (Q n)}.encard ≤ d) (kx : FinitePadicSubfield l) (hk : k.1 ≤ kx.1)
    {x : F} (hfix : ∀ σ, IsIsometryFixingField kx σ → (τ σ).σ x = x) (n : ℕ) {c : Ω} (hc : Val (Q n) x c) :
    ∃ T : Finset ℂ_[l], T.card ≤ d ∧ ∀ σ, IsIsometryFixingField kx σ → σ (b.j c) ∈ T := by
  have hfin : {P | ∃ σ, IsIsometryFixingField k σ ∧ P = HPlace.push (τ σ) (Q n)}.Finite := Set.finite_of_encard_le_coe (hd n)
  let g : HPlace Ω F → ℂ_[l] := fun P => if h : ∃ e, Val P x e then b.j (Classical.choose h) else 0
  refine ⟨hfin.toFinset.image g, ?_, ?_⟩
  · refine (Finset.card_image_le).trans ?_
    have := hd n
    rw [hfin.encard_eq_coe_toFinset_card] at this
    exact_mod_cast this
  · intro σ hσ
    have hσk : IsIsometryFixingField k σ := PadicSections.G.NearRootFiniteExtension.fixingBase_of_le hk hσ
    obtain ⟨c', hc1, hc2⟩ := hAc.cst σ hσk c
    have hv := val_push (τ σ) (Q n) (hfix σ hσ) hc1 hc
    rw [Finset.mem_image]
    refine ⟨HPlace.push (τ σ) (Q n), hfin.mem_toFinset.2 ⟨σ, hσk, rfl⟩, ?_⟩
    have hex : ∃ e, Val (HPlace.push (τ σ) (Q n)) x e := ⟨c', hv⟩
    simp only [g, dif_pos hex]
    rw [PadicSections.G.LocalCurveModels.Q.DeL.place_value_unique₃ _ (Classical.choose_spec hex) hv, hc2]

theorem vals_in (hAc : Ac b.j k τ)
    (hd : ∀ n, {P | ∃ σ, IsIsometryFixingField k σ ∧ P = HPlace.push (τ σ) (Q n)}.encard ≤ d) (x : F) :
    ∃ k' : FinitePadicSubfield l, ∀ n c, Val (Q n) x c → b.j c ∈ k'.1 := by
  obtain ⟨k1, hk1⟩ := hAc.smooth₅ x
  have hfix : ∀ σ, IsIsometryFixingField (sup k k1) σ → (τ σ).σ x = x :=
    fun σ hσ => hk1 σ (PadicSections.G.NearRootFiniteExtension.fixingBase_of_le (le_sup_right : k1.1 ≤ k.1 ⊔ k1.1) hσ)
  obtain ⟨k', -, hk'⟩ := PadicSections.G.FiniteGaloisOrbit.orb_fin (PadicSections.G.SectionDatumSenTheory.axLemma_of_G0 PadicSections.G.SectionDatumSenTheory.G0_holds)
    PadicSections.G.LocalFieldUniformizerData.U0_of l d (sup k k1)
  refine ⟨k', fun n c hc => ?_⟩
  obtain ⟨T, hT, hTσ⟩ := orbit_fin b k τ d Q hAc hd (sup k k1) (le_sup_left : k.1 ≤ k.1 ⊔ k1.1) hfix n hc
  exact hk' _ T hT hTσ

end S
end PadicSections.G.UltrafilterValuesFiniteExtension
