import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SmallExtensionLift.AdjustedLift
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements ArtinGalois.Data
open scoped Matrix Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.QuadraticCharacterAdjoint

lemma aux_family {p : ℕ} [Fact p.Prime] (hC : Chebotarev) {F K : Fld} (fF : FiniteDimensional ℚ F)
    (fK : FiniteDimensional ℚ K) (hFK : F ≤ K) (hμ : cyc p ≤ K) (B₀ : Finset ℕ) (hB₀ : ∀ l ∈ B₀, l.Prime)
    (hpB : p ∈ B₀) {X : Type} [Zero X] (S : Finset X) :
    ∃ (Zq : Finset (Ideal Zb)) (Bq : Finset ℕ) (xq : Ideal Zb → X) (ψ : Ideal Zb → G → ZMod p),
      (∀ l ∈ Bq, l.Prime ∧ l ∉ B₀) ∧
      (∀ Q ∈ Zq, Q.IsMaximal ∧ (∃ l ∈ Bq, (l : Zb) ∈ Q) ∧ (∀ l ∈ B₀, (l : Zb) ∉ Q) ∧ AutomorphyLiftingStatement.loc F Q ≤ Gal K ∧
        (∀ a ∈ AutomorphyLiftingStatement.loc F Q, ∀ b ∈ AutomorphyLiftingStatement.loc F Q, ψ Q (a * b) = ψ Q a + ψ Q b) ∧ IsLocallyConstantOnSubgroup (AutomorphyLiftingStatement.loc F Q) (ψ Q) ∧
        ∃ τ ∈ Ine Q ⊓ Gal F, ψ Q τ = 1) ∧
      (∀ Q ∈ Zq, ∀ Q' ∈ Zq, Same F Q Q' → Q = Q') ∧
      ∀ x ∈ S, ∃ Q ∈ Zq, xq Q = x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, ∅, fun _ => 0, fun _ _ => 0, by simp, by simp, by simp, by simp⟩
  | insert x S hx ih =>
    obtain ⟨Zq, Bq, xq, ψ, hB, hZ, hd, hS⟩ := ih
    obtain ⟨Q, hQ, hQB, hQK, ψQ, hψ, hsm, τ, hτ, hτ1⟩ := aux_place hC fF fK hFK hμ (B₀ ∪ Bq)
      (fun l hl => by rcases Finset.mem_union.1 hl with h | h; exacts [hB₀ l h, (hB l h).1])
      (Finset.mem_union_left _ hpB)
    have := hQ
    obtain ⟨q, hq, hqQ⟩ := exists_prime_under Q
    have hqB : q ∉ B₀ ∪ Bq := fun h => hQB q h hqQ
    have hQZ : ∀ Q' ∈ Zq, ¬ Same F Q' Q := fun Q' hQ' hs => by
      obtain ⟨l, hl, hlQ⟩ := (hZ Q' hQ').2.1
      exact hQB l (Finset.mem_union_right _ hl) (hs.nat hlQ)
    have hQn : Q ∉ Zq := fun h => hQZ Q h (Same.refl F Q)
    refine ⟨insert Q Zq, insert q Bq, Function.update xq Q x, Function.update ψ Q ψQ, fun l hl => ?_,
      fun Q'' hQ'' => ?_, fun Q₁ h₁ Q₂ h₂ hs => ?_, fun y hy => ?_⟩
    · rcases Finset.mem_insert.1 hl with rfl | h
      · exact ⟨hq, fun h => hqB (Finset.mem_union_left _ h)⟩
      · exact hB l h
    · rcases Finset.mem_insert.1 hQ'' with rfl | h
      · simp only [Function.update_self]
        exact ⟨hQ, ⟨q, Finset.mem_insert_self _ _, hqQ⟩, fun l hl => hQB l (Finset.mem_union_left _ hl), hQK, hψ, hsm,
          τ, hτ, hτ1⟩
      · have hne : Q'' ≠ Q := fun e => hQn (e ▸ h)
        simp only [Function.update_of_ne hne]
        obtain ⟨a1, ⟨l, hl, hlQ⟩, a3⟩ := hZ Q'' h
        exact ⟨a1, ⟨l, Finset.mem_insert_of_mem hl, hlQ⟩, a3⟩
    · rcases Finset.mem_insert.1 h₁ with e1 | h₁' <;> rcases Finset.mem_insert.1 h₂ with e2 | h₂'
      · rw [e1, e2]
      · subst e1; exact absurd hs.symm (hQZ _ h₂')
      · subst e2; exact absurd hs (hQZ _ h₁')
      · exact hd _ h₁' _ h₂' hs
    · rcases Finset.mem_insert.1 hy with rfl | h
      · exact ⟨Q, Finset.mem_insert_self _ _, Function.update_self _ _ _⟩
      · obtain ⟨Q', hQ', e⟩ := hS y h
        have hne : Q' ≠ Q := fun e' => hQn (by rw [← e']; exact hQ')
        exact ⟨Q', Finset.mem_insert_of_mem hQ', by rw [Function.update_of_ne hne, e]⟩
end ArtinGaloisProofs.QuadraticCharacterAdjoint
