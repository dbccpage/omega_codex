import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

theorem le_mem {D : Setting p} {A : D.Cls} {S T : A.Level} (h : S ≤ T) {w : Place p} (hw : w ∈ S.1.set) :
    w ∈ T.1.set := h hw

theorem exists_level_mem {D : Setting p} {A : D.Cls} (S : A.Level) (W : Set (Place p)) (hW : W.Finite)
    (hWA : W ⊆ A.set) : ∃ T : A.Level, S ≤ T ∧ ∀ w ∈ W, w ∈ T.1.set := by
  induction W, hW using Set.Finite.induction_on with
  | empty => exact ⟨S, le_rfl, by simp⟩
  | @insert a s ha hs ih =>
    obtain ⟨T, hST, hT⟩ := ih (fun x hx => hWA (Set.mem_insert_of_mem _ hx))
    refine ⟨T.add (hWA (Set.mem_insert a s)), hST.trans (T.le_add _), ?_⟩
    rintro w (rfl | hw)
    · exact (Fld.Lev.mem_set _).2 (T.mem_add _)
    · exact le_mem (T.le_add _) (hT w hw)

theorem exists_level {D : Setting p} {A : D.Cls} (S : A.Level) (W : Set (Place p)) (hW : W.Finite)
    (hWA : W ⊆ A.set \ S.1.set) :
    ∃ T : A.Level, S ≤ T ∧ (∀ w ∈ T.1.primes \ S.1.primes, Fresh w S.1) ∧
      ∀ w ∈ W, ∃ v ∈ T.1.primes \ S.1.primes, ∃ h : D.K.G, v.place = (h : 𝔾 p) • w := by
  obtain ⟨T, hST, hT⟩ := exists_level_mem S W hW (fun x hx => (hWA hx).1)
  refine ⟨T, hST, ?_, ?_⟩
  · intro v hv
    obtain ⟨hvT, hvS⟩ := Finset.mem_sdiff.1 hv
    have hvS' : v.place ∉ S.1.set := fun h => hvS ((Fld.Lev.mem_primes _).2 ((Fld.Lev.mem_set _).1 h))
    have hvT' : v.place ∈ T.1 := (Fld.Lev.mem_primes _).1 hvT
    have hvA : v.place ∈ A.set := by
      rcases T.2.mem _ hvT' with hp | hA
      · exact absurd (S.1.isLevel.pPlaces_subset hp) hvS'
      · exact hA
    exact ⟨hvS, A.isDeep hvA _, (A.split _ hvA).trans D.Γ_le_K⟩
  · intro w hw
    have hwT := hT w hw
    obtain ⟨g, hg, hgw⟩ := (Fld.prime_eq_iff D.K).1 (Fld.prime_place D.K (D.K.prime w))
    refine ⟨D.K.prime w, Finset.mem_sdiff.2 ⟨?_, ?_⟩, ⟨g, hg⟩, hgw.symm⟩
    · rw [Fld.Lev.mem_primes, ← hgw]
      exact (Fld.Lev.mem_set _).1 (T.1.isLevel.stable g hg w hwT)
    · rw [Fld.Lev.mem_primes, ← hgw]
      intro h
      have h' := S.1.isLevel.stable g⁻¹ (inv_mem hg) _ ((Fld.Lev.mem_set _).2 h)
      rw [inv_smul_smul] at h'
      exact (hWA hw).2 h'

end ArtinAllFieldsProofs.UniformLevel
