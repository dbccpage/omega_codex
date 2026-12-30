import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.GrunwaldWang.KernelField
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.GrunwaldWang.WangCharacter
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem exists_further_unramified_character {D : Setting p} {X X' : Finset ℕ} (g : Guards D X X') (M : ℕ) :
    ∃ (D₁ : Setting p) (χ : 𝔾 p → ZMod (p ^ M)), Further D X X' D₁ ∧ Unr D₁ D₁.F M χ ∧ ∃ φ ∈ D₁.Γ, χ φ = 1 := by
  obtain ⟨ψ, fx, tr, x, one, zero⟩ := GrunwaldWang₂.exists_psi (K := D.k) D.B.odd (fun g h => D.L₀_le_k (D.fixed g h)) D.complex_k (Finset.mem_insert_self p X) D.c_notMem M
  obtain ⟨χ, P, x, hx, h⟩ := GrunwaldWang₂.onto_pre_of_char (D := D) (X := X) ψ (fun w hw g hg => tr w ⟨p, by simp, hw⟩ ⟨g, hg⟩)
    (fun w ⟨l, a, b⟩ g hg i => tr w ⟨l, by simp [a], b⟩ ⟨g, hg⟩ (w.I_le_D i)) (fun g hg => fx ⟨g, hg⟩) x.2 (D.galois_k.conj_mem _ D.c_mem _ x.2) one (zero _)
  obtain ⟨x, hx, h⟩ := P.exists_L₀ hx h
  obtain ⟨x, hx, h⟩ := P.exists_Γ hx h
  exact (GrunwaldWang₂.absorb g P hx h).imp fun _ h => ⟨χ, h⟩

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
