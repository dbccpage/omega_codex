import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import Gln.Functoriality.SmallRank.Parts.Part01
set_option autoImplicit false
open scoped Classical
open SymmetricPowerDeduction SymmetricPowerDeduction.GlobalParameters₂ MulAction
noncomputable section
namespace ArtinGaloisProofs.e_brauer

theorem ind_eq {Γ : Type} [Group Γ] [Finite Γ] (H : Subgroup Γ) (χ : H →* ℂˣ) (g : Γ) :
    (∑ᶠ y : Γ, if h : y⁻¹ * g * y ∈ H then (χ ⟨_, h⟩ : ℂ) else 0) / (Nat.card H : ℂ) = SymmetricPowerDeduction.indChar H χ g := by
  rw [indChar_eq H χ g, div_eq_iff (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  refine Eq.trans ?_ (WeilDeligneTheory.Br.cs_mul H (extendCharacterByZero H χ) (fun h hh y => extendCharacterByZero_conj χ hh y) g).symm
  exact finsum_congr fun y => by unfold extendCharacterByZero; split_ifs <;> rfl

theorem mem {Γ : Type} [Group Γ] [Finite Γ] {d : ℕ} (σ : Γ → Matrix (Fin d) (Fin d) ℂ)
    (hσ : ∀ a b, σ (a * b) = σ a * σ b) : (fun g => (σ g).trace) ∈ CMBaseChange.BrauerQuasiElementary.NilpotentMonomialSpan Γ :=
  CMBaseChange.BrauerQuasiElementary.mon_le (fun K => CMBaseChange.BrauerQuasiElementary.one_mem _ K rfl) (WeilDeligneTheory.Br.tr_mem _ Γ rfl σ hσ)

end ArtinGaloisProofs.e_brauer

namespace ArtinGalois.LocalGlobalCompatibilityInputs
open ArtinGaloisProofs.e_brauer

theorem brauer_holds : Brauer := fun Γ _ _ d ρ => by
  obtain ⟨I, hI, m, H, χ, h, e⟩ := WeilDeligneTheory.Br.unpack (mem (fun g => (ρ g).val) fun a b => by rw [map_mul]; rfl)
  let q : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => m (q i), fun i => H (q i), fun i => χ (q i), fun i => h (q i), fun g => ?_⟩
  simp only [ind_eq]
  exact (q.sum_comp fun i => (m i : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) g).trans (e g)

end ArtinGalois.LocalGlobalCompatibilityInputs
